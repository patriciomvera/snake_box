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
private def s505409 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 195720318328868) (lf 139654889193596) (lf 141841429446662)) (node (lf 2885984291) (lf 991335) (lf 2885984291) (lf 2885984291)) (node (lf 101167352037526) (lf 3424633) (lf 101167352037526) (lf 101167352037526)) (node (lf 1925325) (lf 136351656640566) (lf 1925325) (lf 1925325))) (node (node (lf 1188972292932182022) (lf 136905372803303) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 127005875314855) (lf 2089087) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211743) (lf 12482723847) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709085556881) (lf 125357211287616) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 14027202705) (lf 62129722662957) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486540) (lf 3211535) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 106115691421881) (lf 16107372656) (lf 106115691421881) (lf 106115691421881)) (node (lf 66526963769417) (lf 16644694136) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 6107389979) (lf 1657386792661942320) (lf 6107389979) (lf 6107389979)) (node (lf 132504104607919) (lf 3195211) (lf 132504104607919) (lf 132504104607919)) (node (lf 8486430125394151096454) (lf 139649252048936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890978005) (lf 139652339056726) (lf 123709890978005) (lf 123709890978005)))) (node (node (node (lf 1335443) (lf 1892455) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1040471) (lf 55528357437477) (lf 55528357437477)) (node (lf 101717107875993) (lf 3539321) (lf 101717107875993) (lf 101717107875993)) (node (lf 7315628109) (lf 109963645616186) (lf 7315628109) (lf 7315628109))) (node (node (lf 110512261177481) (lf 136904835915945) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 140203706269886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691372703) (lf 11275534376) (lf 106115691372703) (lf 106115691372703)) (node (lf 132506252353681) (lf 16643981379) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 118209782161559) (lf 68726792429613) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 3457321) (lf 16040468655) (lf 16040468655)) (node (lf 869299194036617376) (lf 100066832859176) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709622509721) (lf 15302557796) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 12819095703) (lf 1085498367919587504) (lf 12819095703) (lf 12819095703)) (node (lf 132503030833297) (lf 3514795) (lf 132503030833297) (lf 132503030833297)) (node (lf 12101460469257547055112) (lf 102266795671606) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1826911) (lf 138553498501216) (lf 1826911) (lf 1826911)))) (node (node (node (lf 882795696314450053) (lf 130857454854342) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 125905424130211) (lf 712759) (lf 125905424130211) (lf 125905424130211)) (node (lf 136902151184537) (lf 3416479) (lf 136902151184537) (lf 136902151184537)) (node (lf 647239) (lf 123157785346106) (lf 647239) (lf 647239))) (node (node (lf 1433745) (lf 136904835670185) (lf 1433745) (lf 1433745)) (node (lf 128104984289447) (lf 3227907) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551866551) (lf 1245251) (lf 140200551866551) (lf 140200551866551)) (node (lf 119311441649815) (lf 123158724870216) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 119307280507017) (lf 9298226494919463764140) (lf 119307280507017) (lf 119307280507017)) (node (lf 62126769446959) (lf 3473717) (lf 62126769446959) (lf 62126769446959)) (node (lf 1613893) (lf 11274936360) (lf 1613893) (lf 1613893)) (node (lf 119311307448473) (lf 16913170556) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 53330676293663) (lf 1085497268139327664) (lf 53330676293663) (lf 53330676293663)) (node (lf 8855234388183685070992) (lf 3408241) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119310502125705) (lf 109963377180726) (lf 119310502125705) (lf 119310502125705)) (node (lf 140202699612375) (lf 139653278580836) (lf 140202699612375) (lf 140202699612375)))) (node (node (node (lf 1368199) (lf 130857387475110) (lf 1368199) (lf 1368199)) (node (lf 1026915284114751620) (lf 16712016057) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139101174472877) (lf 3383707) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827023) (lf 139650460008506) (lf 1827023) (lf 1827023))) (node (node (lf 14026940557) (lf 1941613) (lf 14026940557) (lf 14026940557)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356162593) (lf 14362542166) (lf 35738356162593) (lf 35738356162593)) (node (lf 118761685827734) (lf 138551887888456) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 972878684850667656) (lf 140203773485287) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106114751783085) (lf 3440961) (lf 106114751783085) (lf 106114751783085)) (node (lf 1630279) (lf 125355600674856) (lf 1630279) (lf 1630279)) (node (lf 1810525) (lf 126458199326806) (lf 1810525) (lf 1810525))) (node (node (lf 123705863954585) (lf 2072805) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015777091751) (lf 3228023) (lf 105015777091751) (lf 105015777091751)) (node (lf 8560262142083443769480) (lf 123157516910646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1013431976714764448) (lf 136355548954736) (lf 1013431976714764448) (lf 1013431976714764448))))) (node (node (node (node (lf 1204357) (lf 195719848296484) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 991319) (lf 1351717) (lf 1351717)) (node (lf 855785096552431766) (lf 3449251) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794243) (lf 138550679928886) (lf 1794243) (lf 1794243))) (node (node (lf 92918464454789) (lf 132506789404873) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875298467) (lf 17114710238) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691405495) (lf 14362001415) (lf 106115691405495) (lf 106115691405495)) (node (lf 132505178579089) (lf 136352327729216) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 100615582834835) (lf 68727060930637) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719403) (lf 3244303) (lf 3288719403) (lf 3288719403)) (node (lf 106115691389105) (lf 16644243576) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509781) (lf 17047347326) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 270363) (lf 1657386792527724592) (lf 270363) (lf 270363)) (node (lf 97318390276241) (lf 3244363) (lf 97318390276241) (lf 97318390276241)) (node (lf 8486466157489704943750) (lf 14228488236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139103322218715) (lf 125359358771296) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 1597587) (lf 131407277777095) (lf 1597587) (lf 1597587)) (node (lf 6778331173) (lf 1040439) (lf 6778331173) (lf 6778331173)) (node (lf 136901614297257) (lf 3219847) (lf 136901614297257) (lf 136901614297257)) (node (lf 14027432133) (lf 12482895930) (lf 14027432133) (lf 14027432133))) (node (node (lf 110512261243017) (lf 128108608430249) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 140203706269886) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 12215058486) (lf 140200686117047) (lf 140200686117047)) (node (lf 8855378520966094717072) (lf 16644595832) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 7895918115861830975622) (lf 132507057873069) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 3375413) (lf 16040452263) (lf 16040452263)) (node (lf 581699) (lf 105564391079976) (lf 581699) (lf 581699)) (node (lf 119311441666201) (lf 15436775526) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 14966579351) (lf 8892402629997261095088) (lf 14966579351) (lf 14966579351)) (node (lf 106114751733905) (lf 3424613) (lf 106114751733905) (lf 106114751733905)) (node (lf 12101460473106039095304) (lf 105565330604086) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140202833862875) (lf 126459138850916) (lf 140202833862875) (lf 140202833862875)))) (node (node (node (lf 73735) (lf 130857454854310) (lf 73735) (lf 73735)) (node (lf 95119098552453) (lf 13798732086665336766518) (lf 95119098552453) (lf 95119098552453)) (node (lf 136901614182553) (lf 3441021) (lf 136901614182553) (lf 136901614182553)) (node (lf 909391) (lf 126456320278586) (lf 909391) (lf 909391))) (node (node (lf 927837191354318982) (lf 8855486620552901755048) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200551833775) (lf 13423018056) (lf 140200551833775) (lf 140200551833775)) (node (lf 122609976533143) (lf 125357748158536) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 828750302635278472) (lf 1957999) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35737416572945) (lf 3522869) (lf 35737416572945) (lf 35737416572945)) (node (lf 55530505183301) (lf 14228455464) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904298930377) (lf 17047388286) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 6510092321) (lf 2072825) (lf 6510092321) (lf 6510092321)) (node (lf 2523172) (lf 3441009) (lf 2523172) (lf 2523172)) (node (lf 128106595147913) (lf 13893025846) (lf 128106595147913) (lf 128106595147913)) (node (lf 140202699579551) (lf 136354877866086) (lf 140202699579551) (lf 140202699579551)))) (node (node (node (lf 1630343) (lf 132506789404901) (lf 1630343) (lf 1630343)) (node (lf 1026915284316102788) (lf 136904768684216) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 138551150198956) (lf 1245191) (lf 138551150198956) (lf 138551150198956)) (node (lf 1958095) (lf 14228652096) (lf 1958095) (lf 1958095))) (node (node (lf 11879456905) (lf 68727060930667) (lf 11879456905) (lf 11879456905)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (node (lf 175926223028272) (lf 15033630816) (lf 175926223028272) (lf 175926223028272)) (node (lf 1777753) (lf 1736911) (lf 1777753) (lf 1777753))) (node (node (lf 7969822190145161576584) (lf 140203773452463) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030849709) (lf 3522881) (lf 132503030849709) (lf 132503030849709)) (node (lf 98531217821735768159698950) (lf 126455112319016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68725987057755) (lf 131955757547606) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 106113677861009) (lf 2072789) (lf 106113677861009) (lf 106113677861009)) (node (lf 855785096552431766) (lf 3252619) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8560262142083443753096) (lf 125356540198966) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1013431976446263456) (lf 139654083887216) (lf 1013431976446263456) (lf 1013431976446263456))))) (node (node (node (node (lf 1335429) (lf 1603340847750348836) (lf 1335429) (lf 1335429)) (node (lf 6778298403) (lf 991287) (lf 6778298403) (lf 6778298403)) (node (lf 106115288719513) (lf 3473785) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925339) (lf 139650191573046) (lf 1925339) (lf 1925339))) (node (node (lf 92919001391241) (lf 132506789404841) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875364007) (lf 17114710206) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200686117051) (lf 16643981319) (lf 140200686117051) (lf 140200686117051)) (node (lf 132506252353737) (lf 138551351017536) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 100615985504407) (lf 68727060930605) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243495) (lf 3326223) (lf 4228243495) (lf 4228243495)) (node (lf 869299194305118384) (lf 16912679036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 119311441764505) (lf 14363033686) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 4228128799) (lf 132507192074417) (lf 4228128799) (lf 4228128799)) (node (lf 132503030833321) (lf 3318163) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933703852101) (lf 117659287601196) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709890928845) (lf 126458870415456) (lf 123709890928845) (lf 123709890928845)))) (node (node (node (lf 1597603) (lf 131407277777063) (lf 1597603) (lf 1597603)) (node (lf 6778363941) (lf 843863) (lf 6778363941) (lf 6778363941)) (node (lf 136901614297241) (lf 3375485) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832771277) (lf 14228602938) (lf 14832771277) (lf 14832771277))) (node (node (lf 9961593105864873607174) (lf 136905372803273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1333091880732508196) (lf 3195139) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 140200686117039) (lf 12483493946) (lf 140200686117039) (lf 140200686117039)) (node (lf 120960776315076) (lf 14228717640) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 119307817394327) (lf 132507057823917) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 3391797) (lf 1450033) (lf 1450033)) (node (lf 1614019) (lf 11274838056) (lf 1614019) (lf 1614019)) (node (lf 136903762043033) (lf 16107864176) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 14966841503) (lf 1085498367919390896) (lf 14966841503) (lf 14966841503)) (node (lf 132503030800529) (lf 3457381) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311039013063) (lf 12214362166) (lf 119311039013063) (lf 119311039013063)) (node (lf 140202833862871) (lf 136354743648356) (lf 140202833862871) (lf 140202833862871)))) (node (node (node (lf 581639) (lf 1071984270166769830) (lf 581639) (lf 581639)) (node (lf 125905424130181) (lf 2039929) (lf 125905424130181) (lf 125905424130181)) (node (lf 172627486793770) (lf 3473789) (lf 172627486793770) (lf 172627486793770)) (node (lf 1712335) (lf 136351925076026) (lf 1712335) (lf 1712335))) (node (node (lf 5435957257) (lf 1925227) (lf 5435957257) (lf 5435957257)) (node (lf 8560118009301034123428) (lf 3293443) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200551833759) (lf 1245263) (lf 140200551833759) (lf 140200551833759)) (node (lf 122060287959238) (lf 131954818023496) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 972865490711134344) (lf 110621361574202983892762670) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 62126769446953) (lf 3359035) (lf 62126769446953) (lf 62126769446953)) (node (lf 8412670172896167502018) (lf 117659019165736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904298930329) (lf 123159664394326) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 53330676293649) (lf 2040037) (lf 53330676293649) (lf 53330676293649)) (node (lf 1499191) (lf 3457393) (lf 1499191) (lf 1499191)) (node (lf 7969930299079227113608) (lf 14228570166) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8265145767599913156766) (lf 138553901154406) (lf 8265145767599913156766) (lf 8265145767599913156766)))) (node (node (node (lf 1122313) (lf 136904835916005) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 25502392428) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 12214255623) (lf 1564735) (lf 1564735)) (node (lf 1712209) (lf 117660629778496) (lf 1712209) (lf 1712209))) (node (node (lf 14026940553) (lf 68726792478821) (lf 14026940553) (lf 14026940553)) (node (lf 58827831894059) (lf 3547567) (lf 58827831894059) (lf 58827831894059)) (node (lf 175926223028256) (lf 15302066276) (lf 175926223028256) (lf 175926223028256)) (node (lf 66526963769431) (lf 14362001487) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 972878685320454280) (lf 8855513644349823500462) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 106114751783081) (lf 3342663) (lf 106114751783081) (lf 106114751783081)) (node (lf 127008023060679) (lf 136350717116456) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389369947) (lf 136353804124246) (lf 8389369947) (lf 8389369947))) (node (node (lf 123705863905425) (lf 1876181) (lf 123705863905425) (lf 123705863905425)) (node (lf 104465954168998) (lf 3375481) (lf 104465954168998) (lf 104465954168998)) (node (lf 12175328519692063703106) (lf 126456051843126) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 59930162274341) (lf 138555109113976) (lf 59930162274341) (lf 59930162274341))))) (node (node (node (node (lf 1597573) (lf 1062977070777794724) (lf 1597573) (lf 1597573)) (node (lf 3020234789) (lf 1040487) (lf 3020234789) (lf 3020234789)) (node (lf 136902151184567) (lf 3506553) (lf 136902151184567) (lf 136902151184567)) (node (lf 1053962173398220994) (lf 12482797626) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 110511187435657) (lf 136904835915977) (lf 110511187435657) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 17114579134) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691372719) (lf 16644104312) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709085524113) (lf 14362001475) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 118208171548823) (lf 68726792429645) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449600047) (lf 3408169) (lf 7449600047) (lf 7449600047)) (node (lf 869299194305118368) (lf 17046896766) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904298930391) (lf 15034122336) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 10805829783) (lf 1085498367919587536) (lf 10805829783) (lf 10805829783)) (node (lf 106114751766673) (lf 3408225) (lf 106114751766673) (lf 106114751766673)) (node (lf 12101460473106039095364) (lf 136350985551916) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 139103322218701) (lf 136354475212896) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 873787397950718084) (lf 128108608413863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 843831) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115288604825) (lf 3391869) (lf 106115288604825) (lf 106115288604825)) (node (lf 663631) (lf 117660227125306) (lf 663631) (lf 663631))) (node (node (lf 1302673) (lf 132506789159081) (lf 1302673) (lf 1302673)) (node (lf 1333091880732491784) (lf 3219847) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 140200686117023) (lf 12886147136) (lf 140200686117023) (lf 140200686117023)) (node (lf 1761367) (lf 117661166649416) (lf 1761367) (lf 1761367))) (node (node (lf 101715094462601) (lf 132507057627309) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737416622121) (lf 3424565) (lf 35737416622121) (lf 35737416622121)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 123709622493337) (lf 16644735096) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1318945) (lf 1085498367650955440) (lf 1318945) (lf 1318945)) (node (lf 132504104607889) (lf 3309935) (lf 132504104607889) (lf 132504104607889)) (node (lf 128107132035271) (lf 13087719478) (lf 128107132035271) (lf 128107132035271)) (node (lf 140202833862815) (lf 138553766936676) (lf 140202833862815) (lf 140202833862815)))) (node (node (node (lf 1237127) (lf 127558852591782) (lf 1237127) (lf 1237127)) (node (lf 1026915284316102818) (lf 25233924184) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 172627486793754) (lf 3539325) (lf 172627486793754) (lf 172627486793754)) (node (lf 1695943) (lf 138550948364346) (lf 1695943) (lf 1695943))) (node (node (lf 11879456909) (lf 130857723322538) (lf 11879456909) (lf 11879456909)) (node (lf 8560118005452542083208) (lf 3350935) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1581121) (lf 1736856) (lf 1581121) (lf 1581121)) (node (lf 122060287959190) (lf 136352864600136) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 972878685320454294) (lf 140203907735783) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 62126769446929) (lf 3408193) (lf 62126769446929) (lf 62126769446929)) (node (lf 8412670172895966150788) (lf 123156577386536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136903761928345) (lf 125358687682646) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 106113677910169) (lf 2040021) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228309031) (lf 3482023) (lf 4228309031) (lf 4228309031)) (node (lf 8560262138234951729288) (lf 117659958689846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 12986944728738600517664) (lf 139653412798566) (lf 12986944728738600517664) (lf 12986944728738600517664)))) (node (node (node (lf 40134926016521) (lf 128108608659625) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005338443943) (lf 25502392412) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356211759) (lf 12214919222) (lf 35738356211759) (lf 35738356211759)) (node (lf 62128917192777) (lf 123158187999296) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 11879587985) (lf 68727060930661) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 3227913) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 175926222913568) (lf 15436284006) (lf 175926222913568) (lf 175926222913568)) (node (lf 66526426882121) (lf 16643981391) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 3959676955) (lf 1657386792662171728) (lf 3959676955) (lf 3959676955)) (node (lf 132503030849705) (lf 3490121) (lf 132503030849705) (lf 132503030849705)) (node (lf 7896134315035445444742) (lf 138549740404776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389402717) (lf 138552827412566) (lf 8389402717) (lf 8389402717))) (node (node (lf 123708011454617) (lf 1040505) (lf 123708011454617) (lf 123708011454617)) (node (lf 104465954168982) (lf 3408249) (lf 104465954168982) (lf 104465954168982)) (node (lf 1794253) (lf 131953610063926) (lf 1794253) (lf 1794253)) (node (lf 195720318328900) (lf 139654620758136) (lf 195720318328900) (lf 195720318328900))))))
set_option maxRecDepth 524288 in
private def p505409 : Prog := (q (q (ReplayFast.packedGroup 6 0x2e2091c2cf01e502261208088815f048c057413f85d604fa138c07501ae04fa12ec0490409076e0ed825c84df03542124199833209dc1dd420b8602109a0ccc3c104fe06620cdc2bd081106660cd819905460f0a0b0c08b07d5055e0ab81608127041c04940c1821a0b3205fc0c1017e08e4041820082eb0fb41fc823f07f905860bd8175044e05820ebc1cd03ae04e20a6c13b05ae102204bc11103aa0a6a008c097029a0042034c1db00d1081608280fe83f307b40e481f88407022c15d82ed04de080c11c815104e205ec066842083ef09dc1e841b1838e0be20c8c019003608520a5c1cb061d024610f80908047038c0114015802a052a0c4c3c1032102d600c80b482c7006c0b14161803605820adc01b02b50486090839482470b1c15780f2801b07840f2800c8127048c07e40238126008a0bec0a102e708ac173415f843e085a09cc01b02bd03ae07581888207082c151406b806604cc207806b054d030e00b80190201000e0508002817b0c4c1608204810301d409c81150102030c15640b782fa02f401640b5841e056a04cc27706a5012e0b98058801302d401d80b68007006c08081b10206012c05b80b900060024071809882e309dc19b409583be07da048c0950122053c10b410382e2057a075c23d0539037608780eb01ba049c01980450205099602481c503710776024805280cf0994190838707160c2417f82bd0602019c1cb80f3010a0ac414e8247047a05f40ee829e8733080c0a881ac8727096c09682a487230424206438d81da0ab21c4c04906d307b40db432d8142042407e42fb82420e541418285071e0da40a3c0a1028b0424166406784f60e3201fc12b028e0514033803e84d3086c216426582420e54140839302420e5413f8399050a0da4141838f052e06ec132839103da0bec0db4265837604841ca841f065a0c3c1c4413583da0a8a036c257054601b415240ef81de0384132813481cb0394134425d81ae090c12e4189853e0a740c481db02f90eae095830b041a03f21b9c23f04dd0dbe132830a80cf019c07f43158452106a11dc23b053907de0fb829e80b705cc03d805a85f70124196426f811608020f5c19f04c1048613b838c81db0484038813c81bf03b406f41a383c207ac0fc40e981d2068c13742f983da06d217bc2ed062a0a72169c29d05a6097a17ac23f01160a7420380f285e3041c07f421184920222053c2170422032c053419381aa04ea0c7c18f03260982175c2d701e50ba608e825305490b9616b813a856f0b5c09e4089811208020c3c373001a001c00581868323001c006800b001d052e0c882b702950b7e12c821084bb034411d8068846f096411b419786760704199400f864e003a0c3c31f05bd058e0cb825c829f006c0a74161832e058a0afc19702bd056e0cb8160829706440a5815a801b00340c34007800e061a005c00b030d003e1d5800e85bf0dbc00741838306003a0a7c14f001d0006172800085270bec14942c385d20b7a15ac2f705e90a4e17c8292805b0b0c0164001856a000204ec109013908be17882ea805308bc014425d829e106212ac19304a90086009802082b700540ad41ab82620aaa01fc19b007d06560ca81aa81530064054415583360972053c019014d05360a6815483eb06640fa4163829e058a0afc14f02bd05860a78160863304ac0a4417783da07e2059c15d02ed008e01180b285ab0c6416a40db81d2036c0194433802e006407d424d8652022c19e4207849a081a0d4c1a904d90b8e13f82e2858b0a0c142837684df093c1364157829a055a0f7c22304ae09ba04ec0ff01fa011404e412984fe0b12093c129024e00ca09ac12f03de0aa2099c133026a00ca181c09f04b6084a167c2cf06060a7a014c0ed005202e2218c277073510be13e839a857f0bec15f442d84ae08421c2c3f7051e0e12215c27707a510a60d683d2884f077c14f43af847e0ebc14b4177805605da116c22d04c7074c14d40e7853a0b4c13140d981ce036401942c9847e0a7204dc09b052d0aee15d82c8884b01cc159c2b3052d0b8e142838482fb0b8c0be4423809206e2210c01d015d0b1614083f680f301e4162441f83820a5a0b5c19f02d50b36024810081370b340794097812e001404d441d80f603ac0878148875f0ebc14e40df81be00ca20dc0a1042d038607780e1006500fe01f80c900650c3e024830e8833058c115815e882f101c14e430386060c4a01ac169006a059a201c203080603ca20ac08b07d9023e04780b2825f04b40978032813b0274019441383ae0a6a208c28105060d6c0ae8354881f04d407f440d814202da188c25705490c3e0ae81b885670acc09f430b82560a92178c14d029e05da175c17902ee062c0ab42e782ba085a16bc2af05ad0b860eb81d1079d0b76089810f07450b0618182ea80d300b40be82c106160b82025c0fd020201a402541f783ee0c3c18882e685a70c0417842bd857a0b4a162c07d00650ade16e802d056e0b12043c08701e5102e04680f28813022c079440785720c4a180c311061d0ace180830305b10ac600082b305611016100840385a20bb617b82ec85b70af416d43b180e604f215cc2b9059d0ebe187831105fd0b3617f82af86220b32156c02d05820abc1568000837f089405080b8837b06fc0de81c1075d06fe1ea81bf0761) (q (ReplayFast.packedGroup 6 0xd0c193804b00260f9c0f682a3036e096412d8047008200cc0fd81a10312068c1e740138012000c1c0828f07e6012c01683fd003e0fe412b82a5023a0f041f6801300120e8c1f6803d0096000c1c0828f07e6095c19283a9077e013c1ae84150812053406782b901a6101416c8313048e08f40768069053d013e11280e4807b012c004800307020a441ee828f07e6095c0148239053a0c5c15e840b06ce093c1258188805307c4151401f80120e8c01683fd00060e0419283a9077e00a400f80090781007e1f682c9010a0c5c16d8271003e0e32016c009072d004e0a783668013000c01e80130452000c004817102260982012c05700ba011c0128032803f047c068813a8027000c01e84310096000c00980990012007c016825704ee04d41e3402d84ee0f3200fc27304ea07dc2138317057a007c079401380260262014c0f3009e0ae416c831301da0a740ed829e802709cc10482750026007e04582770791004e014800307b203540258009035e0a8407980af05a2004c00f82bb015a03cc15c82d905a20ad409f818f0276019407b80c50059013e079813f057201c403a82d9062604ec14e829f0476047c12180688003095400082ee8053000c014803d84ee0ab2014c003001205c413a815d044e073414d8277014e06e4002804f045d002613b82e68007012c001806d068600240848049007a00a4011403d868603040044029804a0162007c117022a018402f82b1016d002600483e70686003c1a181090046009403e805c801f073c1e740098686003400480a102120c9c04e8397008a010c1fe8023004a003c1b380df07f2023c1708109014200940078367045600a41c8803d07f202440bd824507da054405e829c80130284084810101060284084804300460094007800906ce087c04683ec81bf037c0df409d87320032047c00d076e04e40cf815f07da090407f402382120272007c02301c6023c00740ff801a080416082f304be094c0b1406d80060d0c025806d009203fc1cb83fd07860d7207fc3e701eb07b40e481b680db000c1ae804b001a0f041f68415072e0ff417a83f903be0f9c07982d105da0d74193821104020d9c11c825700da0a9406d81a9025d02d611b81888007012c05a810b0462000c07a409d818604bc04e4003800603e611481228007042c11482750606000a05ac04b016a03e407f8103838e0e2207fc0ff04ea09cc194833d049a0e5407982d1020606c4116815a8207071c17c815b0532064207fc1ed04ea09cc0b68395038e07b408680ff02060a6a0b6c257054503e607a804b016a0fbc11080f9027210b207cc22104ae0ba413140b5809602d407a817101fe03e40ad40ff839a108a07cc049039a043406180ff06ee04ba07ac277059d02d607c80f5043a08841138273072a073405a40f581ea012c150820901f206bc149827504e605b40868261839a0a6a0b6c33506620cec1a2833d049a03cc20380ea81f310c407c8227044208740258277078e0d4c19080f3079a03541d6819f04c103e6025827307de095c13a821301f205b21f7c27304ea09dc1f7408180e202021f7c3cd07a20d4c17a83c887b30d3c1d982f507710e5619483950689012e02583d907fe0a2c1c043d987b210aa1f5c27b07a50f66145827706e90eee13d8374870b0e14143828b06f90e2e06a828c859b0d1c145832a8097012c1c583ff06860a1c144810907e60f7405082cc8733042405081008717042c1c5823182e2073402481b9053608a4118815a87170b5c114838b0247048c0eb841a824708a4085829a8097012c1ff834306ba0a241ee83bb03920e5c1fe83d907da105409180f303b20b441768399079d0f6602583c08777012c1ae83e707760ff41e1c3c1082a077a1e0c27d079d0eee025839784f60f3a060c1c5079d02d606080b50845083e060820f08450bde17b837287170d1c1448338862b09ec19b404b871605c418a82d7039a012414d81b90096056a18ac277062a073402480c10536083c0dc4395867a0bd41a0438b821a05c21c3c277062b0c541e94377804e0162190c08b07910c5614483c485af0b5c143828907b10c3e1a38287067d077e0ef8122851b01cc09f424982560a9a0b1c21902c6084a10ac3af07b6089412b8214829f102c1248416801b0034140828307b100361ee828d07e5002e09580fc800f001c12c82a2800f07940e1800d000e002c0a781b483a7074c1eb42eb85060b141ed826984ae0c2a133c15d0349094612b81348337066c184422382720f6413483da8407047418841ef87de074e045809a834b088c216401b802e006c0dc4191834a080a001c2290536030c0358003062900fe01f830a82db088412b842d00da0a6c151813902da074c0fa81ef04ce05fc0c282510322036a174c21301f303e415242e7878a0a441ba4133869e04cc1d942d787ee0a341f0402d852600b2167c3cb051a0f12156c375051e0f2a0ccc19905590b1e0ec81ac84c30b4415c82b505b20984174813a83330a3c0cc42ad86fa0a441ec4199851a0dda099c0d5011604fa006c199001903760cc80dc80d7066403540ef833203ba06fc19901bd001e0cc80068017066400540d983320362093c199024d04be0cc813281c30664097409d8332027206dc19901b501e60cc80e08083066403c4033833200ca01ec03d0082) (ReplayFast.packedGroup 6 0x3ca003c01d002a001400b8003050a0b1419581ed039201fc0bb83750346001a00bc01700060014142801d058a0de41c1837504fa0dec04582f501e60dfc15782670051007600e8015000a04ac12e800305060f140018283002e0f7c00a800505d60bd413e83d6803b000c0028015050a0cac00b834504d20d0417a80130679005e0018285002e0c541dd8005002a0e4c0958049020a10cc004801f00a500660958105086600fa00bc005002a000c14182c505d60ce40958105086600fc08c8365010e0b44176808904f20f5a00ac015002e00640e481c3066d006600b8015003a00b400c81c50396009a00ec01d002e005400981c50396000c1e383d1075a107c01bc20b05fd00b619d81c5078d007613c8017002a06ec0018019038a0a5c18482bd064203ca00cc0150376000c055824d0135005e00a800305060ce400b81cf0789005e0018283002a06ec0e98005002a06ec0018283073a0f5419c8281078a07441378222802b005400c8003000a0a1400b801d006e00b41c1837b05ea09441bf403780060a1400c8017002a00b4019c27d06e900b60028389003b000c14183df078a000c141827d006e0f5a00bc015003200140018285003607b4151825904b60da400b8049008207e40f181e7030d006e001828304f60f1200ac01b002a0e7c1d0808b003a077c1d2401d802a09ec1cd4015803a006c00c8003050a0054016837b06f200cc1c1402d805a0fa41f183c7006f022c07984030572054418982c7053d003e033811d001d00b60248003005a06dc0f48073006e070404a81ee806f0ecc1dc80338116077a013c0030792009c1d6402d800a057413283c907a20bd40d283cc802b007400d801900060014142801506f60de404580f3051a0ae403980d505b204f4101837e802b005413d83c6802b0124001814b00e60054016841f06120af4079827b064100b600283b3076a022c18880f3023a0ada00ac00301560a0c14080150265009e0cd841e803b006c001828307ae000c14183d50116000c002828301e60ae416c8073051a04f406a811d06220f6a00dc42f0032000c002828505060a04013827d06ea0f1c024827907a2006c0a58423036e0eb40ac81f3083e070400a830905fe0c1c1e682bd06020b0c12b821b01e6021c14e808306c608e410380db02a209ac0ce8166802b070406a841f06120c1c18282b305b60b0c15a806f00e201d40c981eb00aa031c00e801502d500a61b882ff083d009e001828304fa0f1200cc0030156001414183390026006419b827b04a20e5200cc003067602ac009824d05060ce400280190682099c0cb809a80330cbc055824d0715004e13e8336800b000c13f828307c20d1c171814706c2004c001827f000a0fc404580190802100c079815105720c4c14f81d908510066001827f07d5004e0e283d28023042405080fa800b000c13f827d07a5000e00180050686004400683f3050e0a3c1ff838102560972008c00506860c9c001801107fe004c1c98008802700141a180330182009c019802d000a00441ff8343064e000c00c83f904ae00a401b811d024a04b40708121002600941ae4013800a00441ff825707da004c1fe841508120b2c16882d505da0454108820101760d9c11c80e9016900de01b81488033001400983fd00220ffc0138033005a00641e7403780f207cc1544033805a001400883ff00260ff41a1832700060f74148838102560524017835d04d20fe4013817505ee0fb2017c0a101b900b60028003068604dc16e835d00220ffc00983fd064e00b408e812501c205040a18121004e0fb420a840905960b4416a82ed022a0dcc108820101760fe41b38239017e095c01c826c805b00140018343026e0b741ae801307fa009c1f6802d05ea0fe2016c00500220c441ff4027800a0f02008c00500220d0a00fc149054e00ec0f98032802700141cb401185120f740608003000a0d0c1458381020a0a241ee804900ae0414193807b024e004c0084019800a000c1a183ed05ea0d740e2832700ae009412d812d013e08640d982aa802701ec03b804d0066029407d4011820a0c9c07d80a500ae002603d8077006500160018011001205c400981d5012e01fc002819903da06c40fd816f02b5001608881d504ea01fc04b82770256040c18c80c3040a0c2c07e80b101de0324022823302aa02a401981a70302001401381568027000c0b8801104ee004c0e682ce802705c40888011001209dc14d82ad0256030c102830b01fa0a9c0248045019607d4019818500f605541b781488013002418782d7070a0734024829b01860814211812700b6056a008c019002605c40888011039a0a6c110822904ee0f3417a8352803309dc13a83c8802709cc0fb4011802605c413b827300220064173811102560c2c106809301f6005c0268045007e052406c811a8033004c13b801f05cd00460b8801304ee09d417381110536075c10b80190726104c04b8277025603e403580a3054e0bc4017807b008601440fa814902fe060c06c80370021007e08383ab0535004e1c382770026073419b4013870e002413a829b04e608a41108395041e004c1bf828b07f5004e139801304ee0f4c145837b05ea0d22009c40105160e0a004c111020e0b32001c00300120d0c1c0829107ba0304004800307020a441ee828f07e6))) (q (q (ReplayFast.packedGroup 4 0x6c1ef82c9061a0c5c16a82db022e018c09e400b8012001c002800305060ca41aa804901e900260018285001600241bc8005058a0cac0038349002a0dc40e08383006e0a5a005c0110142002c0a280110142002c004800500060d14009833d00320ebc1a08257044a084a00cc17d032d00460058009000e0014194835f06ae0124008834b02560812008c0070652000c008811d02960d3c0e0829706120b6c1d840118006001c1a68351065200441a781c1003e0d641a9829704ca0c2417f830702b20af418082c301e60a7407581fd057e05a401a80208017001c002800305060ce41aa81090142002c0018283000e0d54050800907be0ce4002839d002e047400e81bd0272057c10a83d6802f000c1418017067100260048003050a0eea00ac1cb02ba00ac11580b305be05e40c5818703e206d2004c005000e000c1418315002a04ac134810500320e4c21981190012052401780f1007607741aa4015862a00540248399000e009a00fc007003d009e13d8352802301240088007000610441328352803f09f41a94015862a001c002800305060e7419183bd074e0f541aa8017023a04c41c7801d037a005200ec0a1021200ac11583910172020c06682e501e5005e0018283000e0cb41aa4015852e0bf418482d505b60af409d813d0102) (ReplayFast.packedGroup 3 0x2c0018285001e0dec1b58005058a0cac0038349002a0dc400481c906da0c74140827f04f60e0c11f82c9075e0c5c18982bd058203cc0ff808502a205940d680e705a607940f080d1030e08d4000400f80060a14019800b801602840088145000a002400881ed049209441a08003065e002c0508009002200140f6817306660c6c198833500260cf418a8345047e0b241d7830d062e0c4c16a82bd058203cc0ff808502a6059407382d301ae094c15581ab001d0046005800500060a0c19c801707b60044095841d0045005e050825702c50046002800305060e7419c800b0142005c08e813105f6007409c815f07ae)) (q (ReplayFast.packedGroup 2 0x34140828506fa0cfc00283cb021201240e2826502b600ac02c400580060a0400083cb0002000c140835b000a058413d81df07e900160008003050209f41e5400180060a1400280070012002c162832b06920c7c0f681c9002a09441bf8001021e01fc0bb81fb031a065401880248003000c142800b06ea) (ReplayFast.packedGroup 1 0x2000c140800507ca04a419f8295001a0724142838906f9001600182950002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok505409 : (runProg 5 (evenMask 217) (s505409,get4 s505409 0) p505409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s505409 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R Z2563 u49 49) u52 52) u58 58),Z4167,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,⟨(R u1 Z817 1),(R u59 (R u57 Z3001 57) 59),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1391 u89 89) u123 123),Z3860,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R u101 Z1892 101),Z4047,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z2678,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨Z952,Z3211,Z952,Z952⟩,⟨Z1559,Z3907,Z1559,Z1559⟩,⟨Z2052,Z4073,Z2052,Z2052⟩⟩,⟨⟨(R u71 Z370 71),Z2766,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1126,Z3384,Z1126,Z1126⟩,⟨Z1633,(R Z3956 u12 12),Z1633,Z1633⟩,⟨Z2240,Z4127,Z2240,Z2240⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z2884 u52 52) u64 64),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1217,Z3663,Z1217,Z1217⟩,⟨Z1814,Z3998,Z1814,Z1814⟩,⟨Z2356,Z4146,Z2356,Z2356⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R u59 (R u57 Z3011 57) 59),Z877,Z877⟩,⟨Z1428,Z3864,Z1428,Z1428⟩,⟨(R u37 Z1913 37),Z4053,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z186,Z2682,Z186,Z186⟩,⟨Z966,(R (R Z3262 u123 123) u128 128),Z966,Z966⟩,⟨Z1585,(R Z3940 u12 12),Z1585,Z1585⟩,⟨Z2057,Z4097,Z2057,Z2057⟩⟩,⟨⟨Z529,Z2771,Z529,Z529⟩,⟨(R u71 Z1165 71),Z3512,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1657 u128 128),Z3982,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2256,(R Z4134 u42 42),Z2256,Z2256⟩⟩,⟨⟨(R u71 Z748 71),(R Z2907 u128 128),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1224,Z3763,Z1224,Z1224⟩,⟨(R Z1842 u52 52),Z4034,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2382,Z4151,Z2382,Z2382⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z2641 u113 113) u123 123),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z894,(R u59 (R u57 Z3015 57) 59),Z894,Z894⟩,⟨Z1439,Z3875,Z1439,Z1439⟩,⟨(R u37 (R u7 Z1971 7) 37),Z4058,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R u71 Z321 71),Z2693,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1003,Z3321,Z1003,Z1003⟩,⟨Z1592,(R Z3946 u12 12),Z1592,Z1592⟩,⟨Z2205,Z4107,Z2205,Z2205⟩⟩,⟨⟨Z581,Z2804,Z581,Z581⟩,⟨Z1191,Z3568,Z1191,Z1191⟩,⟨Z1712,Z3988,Z1712,Z1712⟩,⟨Z2264,(R Z4138 u42 42),Z2264,Z2264⟩⟩,⟨⟨Z768,(R Z2911 u128 128),Z768,Z768⟩,⟨Z1231,Z3827,Z1231,Z1231⟩,⟨Z1853,Z4038,Z1853,Z1853⟩,⟨Z2420,Z4157,Z2420,Z2420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2646 u113 113) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z915 u90 90),(R u122 Z3093 122),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1541,Z3881,Z1541,Z1541⟩,⟨(R u101 (R u71 Z1999 71) 101),Z4064,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R u71 Z364 71),Z2753,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1021,Z3333,Z1021,Z1021⟩,⟨Z1614,(R Z3952 u12 12),Z1614,Z1614⟩,⟨(R (R Z2220 u105 105) u123 123),Z4112,(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨(R Z596 u74 74),Z2843,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨Z1210,Z3616,Z1210,Z1210⟩,⟨Z1765,Z3993,Z1765,Z1765⟩,⟨Z2329,Z4142,Z2329,Z2329⟩⟩,⟨⟨Z791,(R u122 (R u121 Z2977 121) 122),Z791,Z791⟩,⟨Z1372,Z3853,Z1372,Z1372⟩,⟨Z1869,Z4043,Z1869,Z1869⟩,⟨(R Z2484 u128 128),Z4162,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2565 u49 49) u52 52) u58 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R u59 (R u57 Z3002 57) 59),Z864,Z864⟩,⟨(R Z1392 u123 123),Z3861,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u101 Z1898 101),Z4048,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z179,Z2679,Z179,Z179⟩,⟨Z958,(R (R (R Z3258 u123 123) u125 125) u128 128),Z958,Z958⟩,⟨Z1580,Z3923,Z1580,Z1580⟩,⟨Z2053,Z4076,Z2053,Z2053⟩⟩,⟨⟨Z522,Z2767,Z522,Z522⟩,⟨(R u7 Z1132 7),Z3385,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1637,(R Z3957 u12 12),Z1637,Z1637⟩,⟨Z2250,Z4131,Z2250,Z2250⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R (R Z2885 u52 52) u64 64),(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨Z1220,Z3665,Z1220,Z1220⟩,⟨Z1817,(R Z4008 u42 42),Z1817,Z1817⟩,⟨Z2358,Z4147,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2626,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z879 26),(R u59 (R u57 Z3012 57) 59),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1429,Z3868,Z1429,Z1429⟩,⟨(R u101 Z1932 101),Z4054,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z187,Z2683,Z187,Z187⟩,⟨Z970,(R (R Z3263 u123 123) u125 125),Z970,Z970⟩,⟨Z1586,(R Z3943 u12 12),Z1586,Z1586⟩,⟨Z2060,Z4098,Z2060,Z2060⟩⟩,⟨⟨Z541,Z2783,Z541,Z541⟩,⟨(R u71 Z1174 71),Z3563,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3984,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2258,(R Z4135 u42 42),Z2258,Z2258⟩⟩,⟨⟨(R u71 Z749 71),Z2908,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1225,Z3778,Z1225,Z1225⟩,⟨(R Z1843 u52 52),Z4035,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2411,Z4153,Z2411,Z2411⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2642 u113 113) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,(R u59 Z3024 59),Z902,Z902⟩,⟨Z1440,Z3876,Z1440,Z1440⟩,⟨(R u37 (R u7 Z1974 7) 37),Z4060,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2696,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1017,Z3322,Z1017,Z1017⟩,⟨Z1597,(R Z3948 u12 12),Z1597,Z1597⟩,⟨Z2214,Z4108,Z2214,Z2214⟩⟩,⟨⟨(R Z593 u74 74),Z2806,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1199,Z3570,Z1199,Z1199⟩,⟨Z1724,(R Z3990 u42 42),Z1724,Z1724⟩,⟨Z2266,(R Z4139 u42 42),Z2266,Z2266⟩⟩,⟨⟨(R u14 Z774 14),(R u122 (R u121 Z2973 121) 122),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z3828,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1854,Z4040,Z1854,Z1854⟩,⟨Z2427,Z4159,Z2427,Z2427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2674,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z916 u90 90),(R (R Z3103 u123 123) u128 128),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z3895 u12 12),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4070 u42 42),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R u71 Z366 71),Z2755,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1023,Z3335,Z1023,Z1023⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3953 u12 12),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2223,(R Z4115 u42 42),Z2223,Z2223⟩⟩,⟨⟨Z597,Z2850,Z597,Z597⟩,⟨Z1212,Z3619,Z1212,Z1212⟩,⟨Z1791,Z3994,Z1791,Z1791⟩,⟨Z2332,Z4143,Z2332,Z2332⟩⟩,⟨⟨Z801,(R u122 (R u121 Z2978 121) 122),Z801,Z801⟩,⟨(R Z1388 u89 89),Z3854,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z1870,Z4044,Z1870,Z1870⟩,⟨(R Z2486 u128 128),Z4164,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2566 u49 49) u58 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z873 26),(R u59 (R u57 Z3003 57) 59),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1426,Z3862,Z1426,Z1426⟩,⟨(R u101 Z1901 101),Z4049,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z184,Z2680,Z184,Z184⟩,⟨Z961,(R (R (R Z3259 u123 123) u125 125) u128 128),Z961,Z961⟩,⟨Z1583,Z3933,Z1583,Z1583⟩,⟨Z2054,Z4077,Z2054,Z2054⟩⟩,⟨⟨Z525,Z2768,Z525,Z525⟩,⟨(R u7 Z1146 7),Z3390,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1654 u128 128),(R Z3958 u12 12),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2253,(R Z4132 u42 42),Z2253,Z2253⟩⟩,⟨⟨(R u7 Z713 7),Z2892,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1221,Z3756,Z1221,Z1221⟩,⟨Z1829,Z4009,Z1829,Z1829⟩,⟨Z2366,Z4148,Z2366,Z2366⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2627,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z882 26),(R u59 (R u57 Z3013 57) 59),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1430,Z3873,Z1430,Z1430⟩,⟨(R u101 Z1933 101),(R Z4056 u42 42),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2690,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z3319,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1588,(R Z3944 u12 12),Z1588,Z1588⟩,⟨(R (R Z2165 u74 74) u105 105),(R Z4105 u42 42),(R (R Z2165 u74 74) u105 105),(R (R Z2165 u74 74) u105 105)⟩⟩,⟨⟨Z579,Z2792,Z579,Z579⟩,⟨Z1182,Z3564,Z1182,Z1182⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3985,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2259,(R Z4136 u42 42),Z2259,Z2259⟩⟩,⟨⟨(R u71 Z751 71),(R Z2909 u128 128),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1227,Z3780,Z1227,Z1227⟩,⟨Z1849,Z4036,Z1849,Z1849⟩,⟨Z2414,Z4155,Z2414,Z2414⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2643 u113 113),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z906,Z3052,Z906,Z906⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3877,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z4062,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R u7 Z341 7),Z2700,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1018,Z3325,Z1018,Z1018⟩,⟨Z1598,(R Z3949 u12 12),Z1598,Z1598⟩,⟨(R (R Z2217 u105 105) u123 123),Z4110,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨(R Z594 u74 74),Z2832,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1200,Z3589,Z1200,Z1200⟩,⟨Z1759,Z3991,Z1759,Z1759⟩,⟨Z2268,Z4140,Z2268,Z2268⟩⟩,⟨⟨Z778,(R u122 (R u121 Z2974 121) 122),Z778,Z778⟩,⟨Z1341,Z3829,Z1341,Z1341⟩,⟨Z1866,(R Z4041 u42 42),Z1866,Z1866⟩,⟨Z2430,Z4160,Z2430,Z2430⟩⟩⟩,⟨⟨⟨Z141,Z2675,Z141,Z141⟩,⟨Z948,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z948,Z948⟩,⟨Z1553,Z3905,Z1553,Z1553⟩,⟨Z2011,Z4071,Z2011,Z2011⟩⟩,⟨⟨(R u71 Z367 71),Z2758,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1038,Z3339,Z1038,Z1038⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3954 u12 12),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2229,Z4116,Z2229,Z2229⟩⟩,⟨⟨(R Z598 u74 74),Z2855,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨Z1213,Z3651,Z1213,Z1213⟩,⟨Z1799,Z3996,Z1799,Z1799⟩,⟨(R u14 Z2339 14),Z4144,(R u14 Z2339 14),(R u14 Z2339 14)⟩⟩,⟨⟨Z802,(R u122 (R u121 Z2980 121) 122),Z802,Z802⟩,⟨(R (R Z1389 u89 89) u123 123),Z3858,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4045,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2560,Z4165,Z2560,Z2560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2590 u113 113),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z875 26),(R u59 (R u57 Z3010 57) 59),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1427,Z3863,Z1427,Z1427⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4051,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z185,Z2681,Z185,Z185⟩,⟨Z964,(R (R (R Z3260 u123 123) u125 125) u128 128),Z964,Z964⟩,⟨Z1584,Z3934,Z1584,Z1584⟩,⟨Z2055,Z4087,Z2055,Z2055⟩⟩,⟨⟨Z526,Z2770,Z526,Z526⟩,⟨(R u7 Z1149 7),Z3509,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1655 u128 128),(R Z3959 u12 12),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2255,(R Z4133 u42 42),Z2255,Z2255⟩⟩,⟨⟨(R u71 Z736 71),(R Z2906 u128 128),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1222,Z3759,Z1222,Z1222⟩,⟨(R Z1839 u52 52),Z4014,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2369,Z4150,Z2369,Z2369⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2630,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z891,(R u59 (R u57 Z3014 57) 59),Z891,Z891⟩,⟨Z1437,Z3874,Z1437,Z1437⟩,⟨(R u37 (R u7 Z1962 7) 37),Z4057,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R u71 Z320 71),Z2692,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z3320,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1589,(R Z3945 u12 12),Z1589,Z1589⟩,⟨Z2170,Z4106,Z2170,Z2170⟩⟩,⟨⟨Z580,Z2795,Z580,Z580⟩,⟨Z1187,Z3566,Z1187,Z1187⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3987,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2262,(R Z4137 u42 42),Z2262,Z2262⟩⟩,⟨⟨Z758,(R Z2910 u128 128),Z758,Z758⟩,⟨Z1228,Z3824,Z1228,Z1228⟩,⟨Z1850,Z4037,Z1850,Z1850⟩,⟨Z2418,Z4156,Z2418,Z2418⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2644 u113 113) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z912 u90 90),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3879,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z4063,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z2748 u113 113) u125 125),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1020,Z3328,Z1020,Z1020⟩,⟨Z1606,(R (R Z3951 u12 12) u42 42),Z1606,Z1606⟩,⟨(R (R Z2219 u105 105) u123 123),Z4111,(R (R Z2219 u105 105) u123 123),(R (R Z2219 u105 105) u123 123)⟩⟩,⟨⟨(R Z595 u74 74),Z2837,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1202,Z3615,Z1202,Z1202⟩,⟨Z1763,Z3992,Z1763,Z1763⟩,⟨Z2269,Z4141,Z2269,Z2269⟩⟩,⟨⟨Z790,(R u122 (R u121 Z2975 121) 122),Z790,Z790⟩,⟨(R u59 Z1359 59),Z3830,(R u59 Z1359 59),(R u59 Z1359 59)⟩,⟨Z1868,Z4042,Z1868,Z1868⟩,⟨(R Z2458 u64 64),Z4161,(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z2677,Z160,Z160⟩,⟨Z950,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z950,Z950⟩,⟨Z1558,Z3906,Z1558,Z1558⟩,⟨Z2028,Z4072,Z2028,Z2028⟩⟩,⟨⟨(R u71 Z368 71),Z2764,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,Z3353,Z1123,Z1123⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3955 u12 12),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2231,Z4126,Z2231,Z2231⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z2880 u52 52) u64 64),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1215,Z3658,Z1215,Z1215⟩,⟨Z1813,Z3997,Z1813,Z1813⟩,⟨(R u14 Z2345 14),Z4145,(R u14 Z2345 14),(R u14 Z2345 14)⟩⟩,⟨⟨Z803,(R u59 (R u57 Z3000 57) 59),Z803,Z803⟩,⟨(R (R Z1390 u89 89) u123 123),Z3859,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R u101 Z1891 101),Z4046,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R (R Z2562 u49 49) u52 52) u58 58),Z4166,(R (R (R Z2562 u49 49) u52 52) u58 58),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p505409 ok505409)
