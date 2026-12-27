import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458081 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11275395112) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 1695949) (lf 8855504637150434525356)) (node (node (lf 10805715085) (lf 100066832859176) (lf 10805715085) (lf 10805715085)) (lf 97318390276241) (lf 119311441649815) (lf 8523800679)) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 140202699612375) (lf 141304358904033)) (node (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (lf 96114251522628260181950494) (lf 9076870068535266164902) (lf 3522881))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430763) (lf 13758931085) (lf 9372026984762365821102)) (node (node (lf 12013723795) (lf 12215222326) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 6510288969) (lf 852056)) (node (node (lf 6936696433977169445004) (lf 589891) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227824150620029082) (lf 123710025179297) (lf 3416479)) (node (lf 99517413531813) (lf 140200551833759) (lf 7584161865) (lf 3277149))) (node (node (node (lf 40133315338245) (lf 12885426200) (lf 40133315338245) (lf 40133315338245)) (lf 3288719399) (lf 62128917192777) (lf 141303419314353)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 68725987057755) (lf 9372081034554964132026)) (node (node (lf 10671579287) (lf 16913031292) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 15772475619) (lf 3326235)) (node (lf 30239724216359) (lf 7121298999747529801888) (lf 16846266603) (lf 3211631))) (node (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (lf 16040583343) (lf 14832836819) (lf 2056439)) (node (node (lf 10330573015638421438472) (lf 12214460470) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512780695877238806) (lf 139103322218653) (lf 14093884496544365527102)) (node (node (lf 106113677910173) (lf 15302516836) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 1892455) (lf 3522869)) (node (lf 26940786663461) (lf 13758931077) (lf 132507057873069) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 12214919222) (lf 1597573) (lf 1597573)) (lf 1342130966160039970) (lf 1794255) (lf 69826572574823)) (node (node (lf 14026940553) (lf 13087604776) (lf 14026940553) (lf 14026940553)) (lf 132503030833297) (lf 9076798002144061571270) (lf 7986798647)) (node (node (lf 88521223397517) (lf 139650460008506) (lf 88521223397517) (lf 88521223397517)) (lf 105565532881064) (lf 9371950412022486253726) (lf 141304224686273)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 7047274597) (lf 3490121))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 13221666949) (lf 13221666949)) (lf 103915460059301) (lf 8707854109071898083468) (lf 62129856913457)) (node (node (lf 29139004465171) (lf 1409096) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 15101272279) (lf 8389615707)) (node (node (lf 8117414155484147122316) (lf 1695939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1548349) (lf 9445746397716005191888) (lf 3162383)) (node (lf 125906229469349) (lf 9371806279240076607646) (lf 132506789404901) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 647192) (lf 92918464454789) (lf 92918464454789)) (lf 7449468971) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447589) (lf 68725718491165) (lf 14020088513050138345532)) (node (node (lf 14966579351) (lf 14362001480) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 1876069) (lf 3326247)) (node (lf 127004935774371) (lf 9445602264933327044768) (lf 16040943787) (lf 3375473))) (node (node (node (lf 1302673) (lf 10469572636) (lf 1302673) (lf 1302673)) (lf 35737416572945) (lf 14832836805) (lf 2056419)) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 139103053652125) (lf 140204578824383)) (node (node (lf 123705863938193) (lf 16107823216) (lf 123705863938193) (lf 123705863938193)) (lf 1564735) (lf 108203214782563847118569510) (lf 3473719)) (node (lf 57727649128457) (lf 56630687899719) (lf 139104396091621) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 589831) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 1925339) (lf 140203907735787)) (node (node (lf 7674638256168252833928) (lf 117659019165736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607889) (lf 9076798002144061472918) (lf 17114783927)) (node (node (lf 121506572230805) (lf 13893107776) (lf 121506572230805) (lf 121506572230805)) (lf 94905178115550791936065562) (lf 12986944728738600517712) (lf 1157564759124345024)) (node (node (lf 55528894308389) (lf 131956831289446) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117039) (lf 7047274569) (lf 3260747))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (lf 130303739076749) (lf 778319) (lf 13577312605488510992432)) (node (node (lf 99516339626131) (lf 15033794656) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 16846135515) (lf 16980599019)) (node (node (lf 4228128799) (lf 15033983072) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 9445746397715736690848) (lf 3293455)) (node (lf 125905692565637) (lf 1441187619047702560) (lf 128108541542568) (lf 3539297))) (node (node (node (lf 95117487743109) (lf 15301640216) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 1008921229322190992) (lf 974947)) (node (node (lf 963870386419851398) (lf 131953475846196) (lf 963870386419851398) (lf 963870386419851398)) (lf 846777897163571348) (lf 16980353243) (lf 1153060609606910140)) (node (node (lf 53330676293663) (lf 16107044936) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 13134550210374361710628) (lf 3522857)) (node (lf 100617059360931) (lf 1614019) (lf 1941613) (lf 3506545))) (node (node (node (lf 1433735) (lf 123155772080156) (lf 1433735) (lf 1433735)) (lf 11216124835161333678096) (lf 120960776290452) (lf 1859763)) (node (node (lf 102814874558611) (lf 139650191573046) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651925158) (lf 53332690001951) (lf 9445881521099734106302)) (node (node (lf 1008911880453079184) (lf 17047347326) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 35738356211759) (lf 131407143526599) (lf 3440955)) (node (lf 97318121824421) (lf 57729796874249) (lf 139104396091565) (lf 3441023)))) (node (node (node (node (lf 2483200005) (lf 1695879) (lf 2483200005) (lf 2483200005)) (lf 129205167055019) (lf 14832771277) (lf 140203907735727)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 53332287348761) (lf 7919698008)) (node (node (lf 88521223348365) (lf 126456722931776) (lf 88521223348365) (lf 88521223348365)) (lf 138001528610971) (lf 141302345490653) (lf 3227907)) (node (node (lf 125905424130211) (lf 139654083887216) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 62129454227497) (lf 3211601))) (node (node (node (lf 1368199) (lf 1409048) (lf 1368199) (lf 1368199)) (lf 8707709976289488486540) (lf 1827023) (lf 132507192074417)) (node (node (lf 10537312389) (lf 16912842876) (lf 10537312389) (lf 10537312389)) (lf 1387141674136125476) (lf 14698569883) (lf 17114816731)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 7181475939) (lf 3424537)) (node (lf 8412526037914533249156) (lf 106115691421873) (lf 7315742763) (lf 3359079))) (node (node (node (lf 95118293049477) (lf 17046683672) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 1728659) (lf 811091)) (node (node (lf 10330320810210796666888) (lf 105565330604086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499191) (lf 16980386013) (lf 2089087)) (node (node (lf 53330676293661) (lf 14362992726) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 1062977070778040484) (lf 3391797)) (node (lf 6715398561535624495238) (lf 1613893) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 1761367) (lf 1040503)) (node (node (lf 120409073868947) (lf 12482895930) (lf 120409073868947) (lf 120409073868947)) (lf 9076653868811560468630) (lf 123710025195679) (lf 9408965512754617893054)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 9076870068535266394310) (lf 3375425)) (node (lf 6789194545579406164104) (lf 745549) (lf 130307497500845) (lf 1105944))))) (node (node (node (node (node (lf 1106053) (lf 1409159) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 1679555) (lf 9298240007367613317292)) (node (node (lf 14026940557) (lf 102265856147496) (lf 14026940557) (lf 14026940557)) (lf 132503030833321) (lf 122609976631447) (lf 8523800663)) (node (node (lf 51129505521691) (lf 126456320278586) (lf 51129505521691) (lf 51129505521691)) (lf 105565532897460) (lf 140202699612319) (lf 141304358904001)) (node (node (lf 15235080355) (lf 131956428636256) (lf 15235080355) (lf 15235080355)) (lf 106115691405495) (lf 9076870067985174806694) (lf 3547567))) (node (node (node (lf 11074117765) (lf 15301640199) (lf 11074117765) (lf 11074117765)) (lf 1053944579064422562) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 12013756563) (lf 12483657786) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 53332287234073) (lf 2056315)) (node (node (lf 8117288054694580748428) (lf 1597512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227824150619963546) (lf 123710025113761) (lf 3449251)) (node (lf 95119098552453) (lf 7084410014100092207262) (lf 7584161833) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 548888) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 62128917192721) (lf 9445818464107210014928)) (node (node (lf 47832447000599) (lf 12080185396) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447603) (lf 68725718605853) (lf 2072701)) (node (node (lf 12819095707) (lf 17047249022) (lf 12819095707) (lf 12819095707)) (lf 106115557187741) (lf 15504007331) (lf 3277089)) (node (lf 56628540153895) (lf 9445602264933595545776) (lf 15906726059) (lf 3285391))) (node (node (node (lf 647215) (lf 105563585773596) (lf 647215) (lf 647215)) (lf 1450033) (lf 14832787653) (lf 2023651)) (node (node (lf 1269787) (lf 13893025846) (lf 1269787) (lf 1269787)) (lf 11437512784544503480342) (lf 16980353229) (lf 14093884494345342271550)) (node (node (lf 123705863954589) (lf 15435874383) (lf 123705863954589) (lf 123705863954589)) (lf 139100905906333) (lf 61029942616103) (lf 3359031)) (node (lf 57727112241189) (lf 15369543813) (lf 139104127639781) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (lf 96218878664867) (lf 1925327) (lf 69826572574767)) (node (node (lf 11879587985) (lf 11274879016) (lf 11879587985) (lf 11879587985)) (lf 106114751733905) (lf 8191327264458147414166) (lf 7986667575)) (node (node (lf 103914654638235) (lf 13087801408) (lf 103914654638235) (lf 103914654638235)) (lf 1531963) (lf 1843297) (lf 141304224555201)) (node (node (lf 29139809902627) (lf 131956697071716) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372719) (lf 57731273498665) (lf 3539273))) (node (node (node (lf 13221798021) (lf 16107044871) (lf 13221798021) (lf 13221798021)) (lf 130303739125925) (lf 1695823) (lf 62129722695729)) (node (node (lf 29139004497941) (lf 1409103) (lf 29139004497941) (lf 29139004497941)) (lf 12282388643) (lf 15034163414) (lf 8389615675)) (node (node (lf 8117414157133615890572) (lf 14362001475) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026805) (lf 8302034753247350751392) (lf 3211535)) (node (lf 125905424130181) (lf 1581121) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 79174032212100) (lf 1695768) (lf 79174032212100) (lf 79174032212100)) (lf 4228243495) (lf 123709085556881) (lf 9445818464106941382832)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447573) (lf 12839366271999406604316) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 15033172040) (lf 14966841503) (lf 14966841503)) (lf 103916399599773) (lf 59930430971941) (lf 3375401)) (node (lf 100617059377319) (lf 9445602263833815416992) (lf 15772442795) (lf 3408241))) (node (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 62126769446953) (lf 14564237461) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 126456051843126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841239) (lf 1826911) (lf 140204578693311)) (node (node (lf 123708011454621) (lf 16912449615) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 128108608643271) (lf 3522871)) (node (lf 10920940892388331929636) (lf 963883583311200390) (lf 132507057823949) (lf 3359103)))) (node (node (node (node (lf 1597603) (lf 1105992) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 1053962173398220994) (lf 132507192090799)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497287824) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 103914386186381) (lf 117660629778496) (lf 103914386186381) (lf 103914386186381)) (lf 105016045559987) (lf 12986944728738600517664) (lf 1157564758318907584)) (node (node (lf 55528894275589) (lf 138553901154406) (lf 55528894275589) (lf 55528894275589)) (lf 140200686117023) (lf 7047274537) (lf 3293515))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 6936768500368374268044) (lf 909391) (lf 13577312605488242360368)) (node (node (lf 10537312403) (lf 15302230116) (lf 10537312403) (lf 10537312403)) (lf 6863008549520194945170) (lf 14832853147) (lf 16980599003)) (node (node (lf 2080595991) (lf 15301640259) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 9445746396616225063072) (lf 3490065)) (node (lf 125906229436549) (lf 1441187619047604256) (lf 131957033582760) (lf 3391845))) (node (node (node (lf 95118293082253) (lf 15435874328) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 1080978823360118928) (lf 974899)) (node (node (lf 48929945346069) (lf 138550545711156) (lf 48929945346069) (lf 48929945346069)) (lf 828761849185206420) (lf 14832853149) (lf 1153060609606779068)) (node (node (lf 35736342732825) (lf 16912449608) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 13134568226422339960868) (lf 3309867)) (node (lf 127005338427555) (lf 1630403) (lf 68727060930667) (lf 3359091))) (node (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 118761350267028) (lf 1728691)) (node (node (lf 120407060603027) (lf 105565599039546) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651925142) (lf 105785658223678075989245982) (lf 9445881521099733975230)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 35738356211743) (lf 131407143526567) (lf 3522875)) (node (lf 92919941079177) (lf 99135754527527676485877828) (lf 132507057627309) (lf 3506559)))) (node (node (node (node (lf 10000343173) (lf 14362001415) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 15906513101) (lf 140203773485287)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 5973401673) (lf 966760)) (node (node (lf 103914654638229) (lf 131954281152576) (lf 103914654638229) (lf 103914654638229)) (lf 102816351084699) (lf 123710025212065) (lf 3252619)) (node (node (lf 99517413499043) (lf 139654889193596) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 7047258185) (lf 3473751))) (node (node (node (lf 1630343) (lf 12080021528) (lf 1630343) (lf 1630343)) (lf 8707709974640019669132) (lf 1958095) (lf 132507191877809)) (node (node (lf 12147990677) (lf 17047060606) (lf 12147990677) (lf 12147990677)) (lf 1387141674136125460) (lf 16846119067) (lf 17114816699)) (node (node (lf 10805829783) (lf 16107044931) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 15504023779) (lf 3490073)) (node (lf 8412526040113556504708) (lf 141300197744825) (lf 7449960491) (lf 3424615))) (node (node (node (lf 112711552966797) (lf 92369446043676) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 14698602707) (lf 811059)) (node (node (lf 10330573015638421454868) (lf 12214362166) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437260579116744491030) (lf 15101304989) (lf 14093884496544902529118)) (node (node (lf 53330676293657) (lf 15033172047) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 1044961022799544484) (lf 3424565)) (node (lf 8486285992611741450374) (lf 55530505183301) (lf 13429734148749317144652) (lf 3219847))) (node (node (node (lf 3288604689) (lf 139648446742556) (lf 3288604689) (lf 3288604689)) (lf 132503030849705) (lf 103367511405016791359471638) (lf 974951)) (node (node (lf 837756402579759250) (lf 13893058618) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 140202833862871) (lf 141304359002353)) (node (node (lf 12013838499) (lf 138552827412566) (lf 12013838499) (lf 12013838499)) (lf 34638576148527) (lf 9076870068535266394278) (lf 3408193)) (node (lf 8560118009301034123428) (lf 745551) (lf 139104127393965) (lf 10469212167))))) (node (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 1794253) (lf 1957999)) (node (node (lf 10805715081) (lf 105564391079976) (lf 10805715081) (lf 10805715081)) (lf 106114751766673) (lf 118211661586583) (lf 8523800631)) (node (node (lf 51129237069837) (lf 131953878499386) (lf 51129237069837) (lf 51129237069837)) (lf 101717040857256) (lf 140202699579551) (lf 141304358772929)) (node (node (lf 15235113123) (lf 138553498501216) (lf 15235113123) (lf 15235113123)) (lf 106115691405487) (lf 1908841) (lf 3375433))) (node (node (node (lf 13221601413) (lf 15301927012) (lf 13221601413) (lf 13221601413)) (lf 97318390292645) (lf 14832738445) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 12886310976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170915) (lf 6510288921) (lf 8523849851)) (node (node (lf 8117414157133615939732) (lf 1695811) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224218816401005428890) (lf 123709622460577) (lf 3482023)) (node (lf 125905692598437) (lf 9371810785588751483038) (lf 62129453998121) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 1597464) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 101553901350691461298487368) (lf 9445818464107210014896)) (node (node (lf 84023517546408279781031942) (lf 12080242740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996995749) (lf 68725987057741) (lf 1711436586065690684)) (node (node (lf 14966579355) (lf 647240) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 15772442787) (lf 3211559)) (node (lf 88859811084653856798556166) (lf 9445602264933595545760) (lf 16040943843) (lf 3309935))) (node (node (node (lf 9961593105864873607174) (lf 10469531676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622121) (lf 14832787605) (lf 2023635)) (node (node (lf 32437673631771) (lf 117659958689846) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957911) (lf 14832738461) (lf 141304358985967)) (node (node (lf 123708011454623) (lf 15436734566) (lf 123708011454623) (lf 123708011454623)) (lf 7084401006900703232156) (lf 108203214782563847118798918) (lf 3408183)) (node (lf 57727649128487) (lf 1026932878448541828) (lf 130307900350637) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 12886007872) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 1794243) (lf 110620845065368920025317422)) (node (node (lf 14027071633) (lf 11274936360) (lf 14027071633) (lf 14027071633)) (lf 132504104607913) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 121506840682651) (lf 12885491776) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665770) (lf 53332690051105) (lf 141303419248833)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 7584161895) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 16107233392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103915728511141) (lf 663631) (lf 62129454063665)) (node (node (lf 29138736029701) (lf 1695916) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 6241869851) (lf 8523833403)) (node (node (lf 2214846491) (lf 14362894422) (lf 2214846491) (lf 2214846491)) (lf 35738222026781) (lf 9445746397716005191840) (lf 3244303)) (node (lf 99517413499013) (lf 35738356260913) (lf 132506789404841) (lf 3490145))) (node (node (node (lf 92368641532038) (lf 14362001432) (lf 92368641532038) (lf 92368641532038)) (lf 7449468967) (lf 132505178579089) (lf 9445818463007429755056)) (node (node (lf 819742003734659206) (lf 125356405981236) (lf 819742003734659206) (lf 819742003734659206)) (lf 103915996881045) (lf 15101305051) (lf 139105067180253)) (node (node (lf 1318945) (lf 15301640264) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 13134568226422340206660) (lf 3408169)) (node (lf 127005338443943) (lf 680003) (lf 16846250155) (lf 3457393))) (node (node (node (lf 1695889) (lf 13892812828) (lf 1695889) (lf 1695889)) (lf 62126769446929) (lf 14832672917) (lf 2056371)) (node (node (lf 87421711769747) (lf 131953610063926) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 53332690034775) (lf 140203773386943)) (node (node (lf 123708011454609) (lf 16913129596) (lf 123708011454609) (lf 123708011454609)) (lf 35738356244511) (lf 131407277777095) (lf 3359035)) (node (lf 10920940888539839889416) (lf 1035941177349128326) (lf 132507057823917) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 1695751) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 7315628109) (lf 140203907735783)) (node (node (lf 1812111379) (lf 125355600674856) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 1777753) (lf 16577781943)) (node (node (lf 121506572230797) (lf 123158187999296) (lf 121506572230797) (lf 121506572230797)) (lf 105016045559979) (lf 12986944728738332016672) (lf 1157563658807279808)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 7584161893) (lf 3342667))) (node (node (node (lf 1122439) (lf 10469212184) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 1712335) (lf 13577312604388730732592)) (node (node (lf 12147925139) (lf 15436447846) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 16846151899) (lf 16980598971)) (node (node (lf 4228112407) (lf 15302418532) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 1859683) (lf 3211543)) (node (lf 6641602578041397330052) (lf 1441187618913386528) (lf 131957033566376) (lf 3424613))) (node (node (node (lf 112710479126669) (lf 16107044888) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 1761491) (lf 1007715)) (node (node (lf 48930482233367) (lf 139650057355316) (lf 48930482233367) (lf 48930482233367)) (lf 846776247694688404) (lf 139103053766813) (lf 1139548160517701820)) (node (node (lf 53328528777241) (lf 17046683720) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 125909316706469) (lf 3178801)) (node (lf 127005875298467) (lf 1728707) (lf 68726792478821) (lf 3252619))) (node (node (node (lf 1695919) (lf 126454307012636) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 120960373522580) (lf 1126035161941164210)) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (lf 9076626847213796245654) (lf 123710025195735) (lf 9445881521099197104318)) (node (node (lf 2886000675) (lf 125358687682646) (lf 2886000675) (lf 2886000675)) (lf 69823350956087) (lf 127008828350631) (lf 3277119)) (node (lf 101716705222823) (lf 99135754527527676485877768) (lf 139104127590605) (lf 3539327)))) (node (node (node (node (lf 11074084997) (lf 14362402902) (lf 11074084997) (lf 11074084997)) (lf 837765199746654370) (lf 14832738501) (lf 140203773452463)) (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 48934106505241) (lf 966744)) (node (node (lf 121506840682637) (lf 138551351017536) (lf 121506840682637) (lf 121506840682637)) (lf 7010609527555859234970) (lf 123710025179345) (lf 3285391)) (node (lf 125905692565667) (lf 140200551866527) (lf 7047258153) (lf 3490135))) (node (node (node (lf 1122313) (lf 12214255640) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 1712209) (lf 141303419347177)) (node (node (lf 12147925125) (lf 100067638165556) (lf 12147925125) (lf 12147925125)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 16846250171)) (node (node (lf 12819112095) (lf 16107724912) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 15772459235) (lf 3522841)) (node (lf 1368103) (lf 141300197744817) (lf 16040960235) (lf 3457383))) (node (node (node (lf 918820095555379332) (lf 11544002588) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 14430134419) (lf 679987)) (node (node (lf 10330573011789929414664) (lf 13087719478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512784544503578662) (lf 139103322218701) (lf 14093884496544902529086)) (node (node (lf 53330676293649) (lf 15034081376) (lf 53330676293649) (lf 53330676293649)) (lf 103915996946589) (lf 1062975421309026468) (lf 3473717)) (node (lf 8486322024707295297670) (lf 55530236715013) (lf 132507057873125) (lf 3375485))) (node (node (node (lf 5436219409) (lf 11544100904) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 103367511432038939215052822) (lf 974935)) (node (node (lf 981871590655615122) (lf 117660227125306) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 123710025162911) (lf 141304359002337)) (node (node (lf 15235063971) (lf 139652339056726) (lf 15235063971) (lf 15235063971)) (lf 69823216705591) (lf 8781695141208057757862) (lf 3440961)) (node (lf 8560081976655523119240) (lf 876623) (lf 9298240007368016167116) (lf 10470088732))))) (node (node (node (node (node (lf 1335429) (lf 12214255623) (lf 1335429) (lf 1335429)) (lf 58827831894059) (lf 1925325) (lf 69826572574827)) (node (node (lf 11879456905) (lf 11274838056) (lf 11879456905) (lf 11879456905)) (lf 132504104607917) (lf 122609976533143) (lf 7986798679)) (node (node (lf 88521223397525) (lf 138550948364346) (lf 88521223397525) (lf 88521223397525)) (lf 105565532897448) (lf 8265145767599913156766) (lf 141304224686305)) (node (node (lf 8338730055520019054755) (lf 139653010145376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 62129454243941) (lf 3457353))) (node (node (node (lf 11074183301) (lf 15435874311) (lf 11074183301) (lf 11074183301)) (lf 103915728511147) (lf 15906480269) (lf 62129856946281)) (node (node (lf 1220629) (lf 1597612) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 5973286937) (lf 8389615723)) (node (node (lf 8117414157133615939724) (lf 1597519) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9224227823600260169882) (lf 141302345441441) (lf 3547567)) (node (lf 99517145063557) (lf 9371810785588483047582) (lf 7047028777) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 589848) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 100615985488019) (lf 13893009460) (lf 100615985488019) (lf 100615985488019)) (lf 99517816152213) (lf 68725987057693) (lf 1711436586065559612)) (node (node (lf 12819095703) (lf 1695816) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 8634112179769926238370) (lf 3227943)) (node (lf 100616656707747) (lf 9445602264933595480224) (lf 16846282987) (lf 3342703))) (node (node (node (lf 1187975) (lf 13087506460) (lf 1187975) (lf 1187975)) (lf 62126769446959) (lf 14161584277) (lf 2023603)) (node (node (lf 32437539397651) (lf 123157516910646) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091751) (lf 16980353181) (lf 141304358985919)) (node (node (lf 106113677893777) (lf 16107044943) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808194401632412) (lf 108203214755541699262988326) (lf 3424567)) (node (lf 57727649128485) (lf 1630279) (lf 139104127639725) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 1597575) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 1925315) (lf 132507192090855)) (node (node (lf 14027202705) (lf 13892911144) (lf 14027202705) (lf 14027202705)) (lf 132503030800529) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 86322065875085) (lf 12885549120) (lf 86322065875085) (lf 86322065875085)) (lf 94905178124558541550665754) (lf 53332555800609) (lf 1157564759124345056)) (node (node (lf 29139809902597) (lf 139653278580836) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117047) (lf 62129454243881) (lf 3244363))) (node (node (node (lf 73735) (lf 16912449543) (lf 73735) (lf 73735)) (lf 130304007577765) (lf 647239) (lf 13577312605488510992464)) (node (node (lf 29139004465157) (lf 14362706006) (lf 29139004465157) (lf 29139004465157)) (lf 12550824099) (lf 14967087323) (lf 17114833147)) (node (node (lf 2214846487) (lf 15033172035) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 9445746397716005126304) (lf 3260687)) (node (lf 125906229502117) (lf 1441187619047702576) (lf 132506789388457) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 15033171992) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 132506252353681) (lf 1007735)) (node (node (lf 963857191810515078) (lf 126455917625396) (lf 963857191810515078) (lf 963857191810515078)) (lf 846777897163571364) (lf 139103322218715) (lf 1153060609606910172)) (node (node (lf 35736342749213) (lf 15435874376) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021021) (lf 13134568226422340206628) (lf 3457321)) (node (lf 127005875314855) (lf 811075) (lf 9224444023324234498218) (lf 3482023))) (node (node (node (lf 1302663) (lf 117658213859356) (lf 1302663) (lf 1302663)) (lf 11216124826914795094032) (lf 120960776290500) (lf 1859795)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 7010591510958326464662) (lf 69825498701911) (lf 9445881521099734106334)) (node (node (lf 864779649745649808) (lf 17046683727) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823350956091) (lf 128108608413863) (lf 3391803)) (node (lf 10920940892388331913224) (lf 48933703852101) (lf 139104396091597) (lf 3408255)))) (node (node (node (node (lf 4630585349) (lf 1105999) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 14027432133) (lf 132507192058031)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 6510288983) (lf 16577650871)) (node (node (lf 121508719730843) (lf 125357211287616) (lf 121508719730843) (lf 121508719730843)) (lf 105015911211163) (lf 12986944727638820388896) (lf 3195139)) (node (node (lf 99517145063587) (lf 138554572243056) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 62129454227529) (lf 3178833))) (node (node (node (lf 1237127) (lf 11274616856) (lf 1237127) (lf 1237127)) (lf 8707655931444491223180) (lf 1695943) (lf 141303419363565)) (node (node (lf 99516339626117) (lf 16107536496) (lf 99516339626117) (lf 99516339626117)) (lf 11363464594523139899412) (lf 14967070875) (lf 17114816747)) (node (node (lf 6375858207) (lf 15435874371) (lf 6375858207) (lf 6375858207)) (lf 35738221977629) (lf 6913040483) (lf 3408153)) (node (lf 8412490009117514285188) (lf 106115691421881) (lf 1925227) (lf 3457381))) (node (node (node (lf 112711552868493) (lf 16912449560) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 1794259) (lf 1007667)) (node (node (lf 48930482233365) (lf 102266795671606) (lf 48930482233365) (lf 48930482233365)) (lf 846777897163456660) (lf 15101305037) (lf 1153060608667254972)) (node (node (lf 35736342732817) (lf 14362001487) (lf 35736342732817) (lf 35736342732817)) (lf 106115557073053) (lf 1062977070778040516) (lf 3375413)) (node (lf 127005875364007) (lf 1859779) (lf 68727060930661) (lf 3449251))) (node (node (node (lf 927837191354318982) (lf 131951865233436) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 120960776175764) (lf 2023543)) (node (node (lf 120407194820755) (lf 12482838586) (lf 120407194820755) (lf 120407194820755)) (lf 9076653869361651826838) (lf 140202833862875) (lf 9445881518900173848766)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 131407143297191) (lf 3350935)) (node (lf 128105521160357) (lf 647245) (lf 139104127590573) (lf 196615)))) (node (node (node (node (lf 13221568645) (lf 15033171975) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 15906480325) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 12081004596) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 5973401625) (lf 7919698008)) (node (node (lf 121508719763613) (lf 139650862661696) (lf 121508719763613) (lf 121508719763613)) (lf 9224227824150620029098) (lf 141302345490649) (lf 3293443)) (node (lf 125906229436579) (lf 140200551833775) (lf 57731139051561) (lf 3539287))) (node (node (node (lf 13745036271621) (lf 12482723864) (lf 13745036271621) (lf 13745036271621)) (lf 3288719403) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 810733704834072708) (lf 105565196386356) (lf 810733704834072708) (lf 810733704834072708)) (lf 11363464594523139899412) (lf 1810525) (lf 16846119099)) (node (node (lf 14966595743) (lf 16912449603) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 15369789603) (lf 3195163)) (node (lf 30239321546787) (lf 141300197695649) (lf 15906726115) (lf 3309933))) (node (node (node (lf 647185) (lf 100066027552796) (lf 647185) (lf 647185)) (lf 16040452263) (lf 14698569875) (lf 13651140118577370775602)) (node (node (lf 10330573015638421454856) (lf 12214403126) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512784544503578646) (lf 123709890863261) (lf 14093884496544902398014)) (node (node (lf 87046200935750735069642768) (lf 15301640271) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 1062977070777794724) (lf 3506485)) (node (lf 1384489) (lf 15369609413) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 82209907429036952849055752) (lf 98967321215016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766697) (lf 122610110881991) (lf 974903)) (node (node (lf 981886983952621714) (lf 123157785346106) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719529) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 9076843046387410583718) (lf 3506497)) (node (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 9298240007368016167084) (lf 11274616839))))))
set_option maxRecDepth 524288 in
private def p2458081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c9e0e782f0964b06a418082ce964706bc16a4b218842157258fc5a90ab12c7622085169637068445d4b1981920bd258bc32d16252c5633f88f08f1f1e3c1ff4b1382a60ec2588c20506192c3e2a987b30e992bde04f8af6961b0554585c04701c12c2633d8994960f168434f4b0581fe0492581c5ab0ab12c062c286a095ff16843504afd8b221a7a3d0c1c705e11e461ef855c8e3b1e841ff871d0f212bee02d823c86f707041bd82dc95f3095c0bf822295ef050407f473b8f5e1cea38dc71b0e712bd61a6821504752bce25086a095e3129c3504aef89421a7a576c5ab03f52bae355836b0d8a2ba64e783ae95cf153c32a86c48dc71b8c368841d15191dd604d84b301f90e0603283810e5e1f0c3ba4ae387be11ba56cc35515552b2e1aa86d295872b0c565887110d2168443b8ad90e0221ec5718ad695cb06ac1f1855a95b321a457187fd10ce21b45618585159621c443485a110ee164443a859b10e614ec572844915b2269e30a868d134e15e437784fb07d52b9656188690b2221d42cd88730a76168443b8acb10e2161443688670ffa2b8c56b887b0c2a1a3432185790bd60fac4d384fb0ddd2b8e253883495c31854346864b158a0e4c27f86f695bf1abc29d861b0bc615ec37885cf0ab207240e68389034a087256dc61115b52b7633d869c95b7177c3214ad990f62b5e33c869c95ab183c2a0857895a705341d84ad186ea0eba567c1990ab109ee13d8076959b177429e855695972b345658876959b2b0c2d08868959721a456185850b4e166c2c884a110b621cc43a869d0a7619dc33c867f10f6217c564c615039e15ea563c6690de1298e3578a62958b0a4413e807695871a8441a84a710d12b0633c869a957f022c12a8076957b0a6419582b895771a9436242bf85320ccc15f89d90d892ae63eb87e29517050c07d46e38dae1b4c2ef85ef15151b86371864f0dc12ade356830c956b1a8434e859b0cf2263a559c6550cae15444de82b89563169c3504aaf8d0a0df416f4a2f8e0e28ba556c6c50ba208e2552c6570d8d01060208077072f03bc1cb832080830834552403f808200fc4234a6d94da2152555c6ff140d2aa629f8558954f1e341ff4aa5872a0c7a551c1a905a52a8652888de953f0e6c1ce80768e1f1ad435d870e953b13ec34786f2953706540fc4a9984220c9254bc4e708aa11c254ac6b50d76266a549c6530d390e1e1c2838689df13bc36f4a7d86420c9409e8a7c952309cc03b4a8f87320bca546c6b115171acc209435b89ce0d6c3694a898cfe28a24dbc67f0d392176438887910f6217437e89b6950f0e441c980768f9308040bb82028f731f243dc4a8587060bca541c33910ad2a06108823494ff0ce445c4a7d84b201da53dca511101293e44a8a4f112d29e629d855694ef0d7c53ac19b05a929ce2fb855894e328841604a6f8bd21562536ca2710a129ae33e869c94d3107c20e86ce94cf0d7c167475985821c86390875894cb1abc3674a638c2a1bc2390c7210ef60ed2530c6bb064d297e33e869894bb19f434d4a5b8cfe26ba52cc6ab0d8d26de35789b694af1f3c3f24a55838e0aac17a4a538cfe2872528c67f0d35293e29b85890aa129361c786910de1292e2c4869894930af4523c9bd0aa1291633f8a43852e0b72520c67b0d310e1e1c38076947b072c51e838b05ef199c17b4a3f84a604f403b4a3d87160bba51dc2790396080251cc7250eb928de33d8a1c946b09e403b47b38fc21eca519c197059d28c615282ce945f17c43684a2d944e2542515c68f091928a624b869c944f165434d473f8b0a1a6a39ac7350fb61cfa512c27f03420c040fc4a238bee1b42510c9ab0ef5287e46181a9129928762c6869a9437125434e4a1988b202923dac7d70f6923d647a880b0029285e1468644942b222c4a685af12a1284e34786ee94231d8c3a54a0f8a8a19d23e4c7ed0f911cae03283ff0e561f6c3c64a0d85e20bd40a380ce9417136c23849b78da21b4c2f389b69413139c3694a078d5e1b42502c4d908e1280e4e783b494031dfc3d6c7af0f591f7e28987a98fbe1f843d449ff88aa123a3e5c9cd0f9527f64fd87c893d70a9c05a82d08fd727ac3f547bb8fae1eea3b5c7270ed527ee3f687ea93f314ec2d5857a93ef050404f80cc93eb13bc28949f382a60ed24f8c455091927be27386d48ecf1f5c3b349ed828612f24f5c7ed0ef127a624f894893cf0aec3b0c7270ec11cde3ac87e10e6d279622a84888fa7164c4a7465f8fa6197a4f1c0bb05a927860bf81dc93bf05940b6807693bb17b40d7855893b717b42ac49d98e461f8a4ebc2990575275611e823902f2088a4e9c9cf0761274636389cf8ef627363f087de939719ec34d49c9892a1a7a4e3c3010785271622f867493871fb43dc49c18ef21d8e3f687628e371f5c3be47178002019438b87db0e551c66000871b0e3126fe2a789bd8eba26ee3e787b693730a5c15d47818e4e1e024dbc4d109c6104a4dac00107fe1c643ea878e9367136436747238e461d6a4d8c6ab0d8926be2c4869a935b19dc34d49ab8fc21d62137c06504de1ca43ec875493530d2c18b8238934f1adc35c8412934b05a40b18076934716b40e78200881f103c00a49a1934225cc24d894a9343125c2508948933f239424b88e6933b26744c4858d131526762ca85891321) (q (ReplayFast.packedGroup 6 0x24e615882af081924d614d829d0e31109649884250472108423a49318846107c23a492d8cf20e340ea87bc81f31afc07c832092530aa41cc89278d760c7a491c0490121242e1a08275050a0e1c03b80ef063923761578324918319ac23948a78ce611d22c0c29705bd15f62be86630b0103e607c840c911319cc157886787a211d20dcc239046617842f68013001206e210fc703043d21762d58ade80830d2c020484590da2172416c4a115fd20962d38af0857f1aac15f4015905a005240cc821114d2036418888890071fe442247fd9012219a3f0c80d0fc11f6e40287da8fb320743ec47d590521f523e7c7fd0f9d1f3641287cc8f7b20cc3de47af90021eba3d2c8030f491e76409879c902f1acc5a744139032104a3bbc8170eed0f4e01d83d2901f00e44f043eb886e0faa1f6c43707d91e4e40c87928827203c20940138026104a004c009082500460088412802b24f400a48a792620052444c94100292116422801490cf237400a47e1921600523edc8c100291f6649680148fab24e400a47cf90ce00523e6c93500291ef64a180148f5f222400a47a5914e00523cec92300291e4e49480148eef249c00a440d881a00521e9c3d300290f561ea80148807100c00a43d187a200521ebc3d700291d263bb87488e831ddc3a043ff8f4a0ffa032c7a500c900063d280008e8f1f543a347838fb62a9a394c7d90e511d463c187508edf1f843b7407f8f5e01fa3c4c7af0f391e1e3d787888e671f3c3e647318f9e1ef2396c7cf0f0d0ffe3c983fe80ff1ccc03f40658e620192394c72900c91c7e396806480031c7c000421f972e087a570c70515c12b7e3468ade80830aa4020485d90ce21723c6c4330f191b8e1e886e2965b135c59649af8cf626ba5cbc287172d2e163468b84969f115c5a74af58bce2bd256dc6fb15b529de1528a76955f0a7c5574a3b85fe28ea0e2c0330389111e21684468c1b10cc30644f3886213ca222c42d0889031601880c497c30e645f04abf88762afa025c0350095013601a804c88a710d42294451886a1142067c037019d033601b80cc81a300dc06849e184ae27820edc03903b5187e21d861e83b300e40ec41dd807207721f2c3d107c9188621d86208a8f0f5c2a3450988721422283c4390a0d0fae1e983ea8c4710ec31143ed87a60fb25b6c03516d91dd6088877493ef00dc4fb4be7871e1c0c1e44be58e0a2f8e27d852c8e5f1cbc0324b978e062e5a5f0c6910d761be25efc04903f12f762e8823497b716742d1898a97b3167452847738f061dca5ebc59d0d351fb62ca8a508edb1fb43b64a3f811628fa5eac53f030d2f4e334857a97a303241794bcf965e245a32fc7ed0cbd2f36144827700ed2f2e108831e97931af418f47c18426061a3c6c3ff0c1a1e343ed87c0978f1a5c06582f2978b19b437944af896212bc37944258846109411c4bc3806e00e4419869105f12f0633682f0977f125456b480b91f6202a5dec5a315812eee560891e97730aa45dbc34b17652ed61548bb38d7a085418f4bb1906e06444284baf8322262a5cac67b0b1a1a621a1c5ed0abd087e1a1821f1729218619e833310c12eb62e88648843f1aec1c4834304fa1c0c56280ef063a0c8433382af043e1bc25d5c5a70d3d2ea638186150c890ea6035806907512e9e42a8b83106d124630d86f08917122c3328490974b1a9436347c38cfe2e0a397c7c30e5d2e8e2d186a097432e0c4c14b9f860a0f02191c615158e2dd218ec3230cda0c725cec69d162b19e458a4b9b896212cc19048e58cfa19fc4724b998be619225cbc341172b0e241e34b93950e01dc13a83c69723164c34f4b8f857a1d3c0f5475b8d4a1d6a584c58d0b42253a1c6c67916110e2e1c6838b00ed269e30a868d0e0a16a429d857b16ea00e41e9843715c211244d34b8d8cd61bba5c5c67f11d51f4e3e985a70b22225a3e9c7d311152e2654384ff0de92e1e40085a7102528d61458a348def0e7c1d080768deb1bdc33086f4970b073430e857a9707168c34d4b818a7615e25bfc53b16e9202e405807695732a4c34e82bb0c9e1d6e3ad8ab90d8d087e2e4821e96fb0654108823296f708440c34b7981e204925bbc6a50dbd2dd634686150af12dce34685430ce92dc633085ef0d9d28f617f8a3c96df09fc1e14b6d810a006c0254b6b88ea11dc22a84aa96d31aac5b3c4c70d8d2d9618082d696c70ce448f4b6181562d5a3cac79507fd2d7e252869c96bb127c34e4b3d967a2d6e4e083b096b30a8c1a282d496af038439b82ba96ab0a6419582ba96a719942374b5181560cc415d4b4f89a212f25a6c35111752d2e2cd869e96930ccc52c4b4786d20be25a2c2d30ce611ca5a1c66105e12bae3db854e94730cbc57549d78666275a3a7ca390e9d2d0636287cb0c692cfe0e38a0c967b030c34582de94af0a1413a80768f6f295c3db4b1d89462c7259dc351059d2c362518b0c8faf175c36247398fae1ce2546c49b0d311cf6357895510b2129c54686a08e4f1c9c39e4b39894e255215bc29903220adc39b80e0966f12943504b35892a1a82599c0bb05a12a36357894312e22a342cd8b3307be263a599c6af128625c454686690b0a16842cd8999131e17bc2ab4b31931e2cbe2ca86a0965b19ac299841708dd2cae02d823a8e4b1c943a74b298b3a1a7a52fc59d14bd) (ReplayFast.packedGroup 6 0x2a4e3bd89ab15260aea66cc67d16b9291e238846f014e0f6452382c099af23dc2cd86a111ee129c41f47478e8e1c7a66ac68f09112d1e1d880c1168d334e2cd869a94c71bec3468a6299a302a415d4ccf8b5229e2432c5a910c9333611e82330bc2088a5fbc16717ed332e146830103f5332630785410af532f61418afa97ef058403b4bc58a7617b40d28558957f0e3c34883c507862f1455f4b7f8b522dfa5c4c4fb0e021bba3cfc6150d1a1bbc0a586f08f3719ec2c9869a8ed3192437a844f09fe01da31cc291158a18e45c44731852e0ae2344c2830c8919760ad83b48cb31edc55d456780d6012a24ec26d0bb22fda0dfc1c1037e1c5a23dc2bb197a1b1a1f4c689018612741f4873108f6197432c82e10ed2159a398c6890f3e1e6c3b5873105c2196c2b3448b89f61224245866b08ba03340a386f2998f09740ec4cc58176282a0f0c2970f021d843b581e1075d330e29d853f03b91aa635486c699831b1c362841509821e3a0f0c2dd03c20ae265fc6a50eca1d9c4e687f10d8e14345bb4cbd814e12fc23840ad815a24d212fc25f0de92f1609d813f1789320e2ea878e956706442a98ab3190532ee135860b8b3206440f545d38ba6182a65cc26717ee1cac305c6a70d89181e30586070e551f7e3ef86c6996f006c01381fe996b068c02c823d0466170c1114cb395760dd44e94cb186a2312a5e2cbc505e52b1e34686150e022b1c2c14caf8daa19a42ac4a67891e12240a4809901992806500851493870684533478593861e123dcc45508dd110e2a08674887f110c21f42558c9a190c12a86228c671ee43194cad94420aea655c6b309a21b4a1d9c15b07651ee63dc856498030a2c1e547ab995630042f387aa99571b4436b86b10f55328e1aa8b248fa30a9417e8b3e8f5723ec2688ca28dc717a436886e30cd2155a31ac7d10c691cb639687aa994309ac6074b4585a62d1415382a5194132a629d857e994f03042758942994b19cc2384ca389c623d2537c5af14dd32861f183d0993f235c35588ee97970abc5e54c9d856203c4190427b851e09ea64dc1a105460d141674a8585522a1264cc13b01991da63988768992f11c464ac02907c9324e26b84490a6532460c081d8991f133427b852c991b230420e8bf899170aac15683d09913127c34f4b99851211345cc4c8789f627923e5c9fd0c5d18c655d87cb0c6132161438357078d320e4dd87e50d89320636287cb0c5d31fe2eb81910d8a276415c4c7d850e0d441e54c7b84be07623cac30f012e1d06186830f0b7203ac3a0879486db0d441b64c7985a20b5c15382a5035e31de0d987a498eb217c05b87fc98e70d7405882d493e709ac4f94c7188be0a9c33a4c6f95ae2652636c59d1165219629d89dc86db0f141e58285150d04b61b683b1025a0c3a29cc5390a990dee14f837a8ff7184435b86ee86ef1fec432872a84cb09941bb83ae98d71a542a181d50af52cee0d78b3a8f7f186c37c45db865e0ccc45f43ff8bb60ffc3df4c6985aa0a9c152801498cf21dc38ec35d116d132e38e84ca98cb04cc1874c63854e1ff2630c95f1266208c3954c5f871e2a7262ec45b0ce91d5639482718eaa09c262dc69118b30a8417d838f05e1315e4b68013001200444064c55894a2e8a601c6b30d62212c0048c0298a717a43674c518bd217d4627c969002600240088014989b19fc45e4c4b85420bec1674c0390961ac43598c0298930cb40ac83b0988f02c405b8802805f00c401780de988b0a8417d82d0988716743504c4185aa0b5c1508306987f30f44cc8707130d30f637e86fb130530ee21684330c6530e61ea83d70ce930de4b786ff121d30d64ad870712cd1c860f487208cbf17dc36a43cf886610c436d43cd879a0f3c32f4c31911e30c2611c32b184530ce1b786de9863002400980110f5d30be3f583b0985b1ac42f186d49857288415c4c2986de2c5a613c0c105f11f8648887e098472d541b78c228f9f00243e74c258e9e07ba390cb5506561c82611ca21076130863bc89fb0dc10de61bb83790e3d13be356836f09dd30364638c0c983f16f430f4c1d82b6054c4384c1b91c6004c00480110ff91f463d687d09833095430f46838f5a145a277c68309dd305e34086090db930560be867491eb002447a4c1386b230462f886d6981f011c2d281ee980b00246024c0d8026004400487da8fc3004c00880090fc1300647d8c008f8b01943e2860c981713ac2964c07854a066c1674c01980e3002604c2a701620b4221fc43f0e5500062dd80010ea60822603c6d30dae1ac435985fb0011301600880130f49300e00980111005300636986d70d621acc2fd88f58026004447a47cf802600443e74bff8d0a0b725fec97f0b3a224a4f8c67713e223925fdc34b00a608ca5fcc66b08e12fde13385d30e552fd630d85410b9d17f61f1802b0bfa08f25e4c2111792004a5f9c2870e1a0f1a5d9c2b1176600425f8c95d094a212a5cdc2b11736139407880110d7a0c8224bc49712b92fbe401849f0fb12fb647384a510792fae42c84a5130d2fa640c84a510052e5e14b8581057626ac3b24b4f8d7e12f224bc49712b12b7e46f84a710792a9e59c885893d32a9c4f48846954f126c253884c94c3278442784a71295278625284a1108d250e245848d0d260fb24a0c53d0ce924f6154839914c1))) (q (ReplayFast.packedGroup 6 0x16c02c810f024a2224631410f80b202cc08787fd04220c724cfc12b017202cc1828b7d0ff90eee07188a1050e047440488e3070e014c09389a901ea083e2f985e11835038e08e820f024a2284095805311ae304c47783bb117a327c143880911c6038c5f9899f1909038e071833305320da40a1830f00ee1dc43b682590e461f7415c86c503122f72107c8d7023a228460988ef077622f41998299193e0a1c40488e3014e275c3ab89fb155a014c10783c706d22a1c4788b151a6a1a7436f849518152ab639187e30eae1db4143812701c60c441028aac8777047445083bb017604ac02c824f05a10eee08e8b93077602ec0924b93914204745f98c850176267e381899f11e10eee18088811142047440488e30776050c63a8b93162a02ec095805917ae093c4748d11835e2a9263ac053017604aa4cfc6d9162a1a7463a8455133d31d636c8b150d3a12542384c6381ea306c35e8d40816304040588c75060902c605883048c272b5c47842918e06344414881611589093e1528c6284331b7c12786da823b04743818218823b136c69e84d31012238c08e816117ee34d430986b7072234da08ec4db023a22f440488e304320a441808bed1102350e55888de85230f2c1e28291150d047608e820f1a8609f41e383910431350e69e880911c6351c03b8d430bc222826a3cd47050e22826a3c20f023a0f1c1c982189a87083c26d88e71a7a0a4410c86110c8a16145cdcaf311bd086626d8d34841f1c0c478870d173504766a1880911c62fdc0b08ac5021a04740b384bf1a7a086446b829916920ccc3f487610572351c10788a09a8f062411988a084330e1c10c831c9a8b11443244d4389ce23ba6a0cc9d063e086c3fe48dd8d7a237269fc5dd0ab134f627284d3183534ee10682329a731afc07a83209a6f33cc37a868f0a0d34d64788b9b97da2b5a07cc347054602ec16a88e3033606b43fe800b08b203c464e8b9b01f211d409486bd0842306a353c4a515ad02b619c89ab139a0b0415c80ad0d4d34ce68a82f1030e09641d2418f9872103c20686c08317063c0c5871896f70abc2a1819516f5340e2388d03083934c622a89e514ce052420e8005019934be30c86449a5b17cc2f08c569a5703d40944d29842a178430785ce9a4f03d45a745fd87c217f23e8c00d0fa1281622a8a049a371aec35b86b911e9342e01c803b0af9180e21b843b0af917fe2ff84070c0532e61368cb8996b1a3468547698e021da22fec0250bf9014619c80508c0f10cc303443f885a10fa0dfc033037d32263458c888c8319bc68d46398c8218e2435c00719691f4600787d086ef21ac1bb4bc9855e2f22671c5ab19c52cfe0068b3e84f30bfc13c4b69866a2da265ec5f319790c8e3468322945319f45144b5185322d4207cc93901f12226158888890bb1bfc42e4bdf85022f7a679c70319e533fe3488cfe97131a3c5c44b1f8a762c7a639c2a718e524b64968b1496331a5c58c4d178d2e345a667c5e9199d31462f18c5097eb1adc5fa4c138e12304a602c8ad180923d647d88f499d700e46754cdf8d7a337a1f6c03b07d908964b88009044934961aa86e28e9f1d3c15c4b5b834e0b4a559c21506490f762f386d084572d6c5214229899a135c009419387ba064c2a8422592e2004c00887bc80a3175c559401d80a20014015801d045208941158321012210a408680fc9a47198c2ac4d21839e1a546544d1f87060aa417847cb8f961b825efc1a317bd32a62d58ca89477178c36842799476072c13c8d1f003a07ea506cd0114190fae01d83ea9a3f01ac0258a3a87170e2c5e380769a3b021c02581fe9a3711bc238802901320f5a5b7c35916dd01261458049040534662a181c90af52cfe0078b3e9a2f1174064849299830d2c07881288d4f1a9c6604d1585ea051c1784d1390ae20ec19c88409a230f2c1e1839117ed343e15680ce9a1b217c1ab88a09a172dd430a83eb08fe1bba684c4591a0e19cc1694d07832e069c1ea4d058df20bb42494cf995ca0f8c67c853d1a07139426980088f6f11cc23883d9097e15343db86ca883b11cc238841d07c9340601b803905e933fe0e5839f05e133f60c482d299f707ec00e8200967f0aac59f47a185561e8267ccae5017219bc23a4cf7839e0bd23c7c09f0f1d33c60cb81a70f7928ce1528a328c63175c318435386a6311232cc5d70cb233c267ac47108de02d41e84035806a00e41004cf3872218643784cf18bae14dc2c3854e99df10ec21c86ee8f1f050406742078f1e081c38f4a0589522812676c4f70d721bca675c56f07d933a615583d2810f07ec04381fe99cf131c3ef4ce5867a0cdc48e4b19855a2c62671c53b035606641e9857e90db26ac4e682b90cae1b223e7c86d0f9d338619c82f784d60eba177c2f705dd337e35a86bf18ad097612c825d030d317635c868f18b92e3621b843908761a3c5c684929643109c590445f833e28c2159c0130565026e22f809b097933760088009017d0ace008800908260acc61c4c8385aa0b4c1a88306954b0d744f141f7850e0f1c5fb86190c8a07dc32446a78d4e175436241f787860f1c0fb816715f61142525c67b14951aa6263833d0156129455c429b89861aa2054c33d05820ae405480af0cae0a6c55287190d8a130c2648c8299b7167457848a38c2229323d5c7ab1145) (q (ReplayFast.packedGroup 6 0x26ec3f18ae681f31654560405186960034003811d042208c412e87590b1618c43048051131a16743a5859d12521c3a028c34b001a001c08e8211046209742c586310c120abc32c805103722f6c07c8ac117b62664494810794a223b207cc34b001a001c08e8211046209742c586310c120abc32c805103722f6c07c8ac111aa24a452888bc81f30d2c0068007023a0844118825d0b1618c430482af0cb201440dc8bdb1582162c31882310c120034157834b0422001c08e825d0cb2041c2a18111030e062402881b9047217445ed8369045e0c6449480f9070f294447440f981f2294446c4319931e03e448f422f81c60e0c58a869a80a30abc108858b0a8604440c381070c6208c430487590cb20d2c0068007023a0974131890b045e28fc129838702860c6403b8bcd011e167c5ed8543030e06241b48051025612fc272861317ea004a309cbbb0eea184c560898e8eeb23444cc83390d4a27441d746138bae2b0443688d480a3050c2a181870312003c053877511122fd4009842907b20144309488986120e9c34a8a0d08aa19d23a6ca610d41167e00682310422162c31886090eb20d2c003811d04ba26342ce859f12521d2e560899a8b3f1d64108800d0462162c31886090696001c08e825d0b3d1c3e52888ee8223041c1b4858b0c6208c430482af0cb20d2c0068007023a084412e81bd02ee0754119823b04c628fc2e8838702862f34088460b8cfe182c5088a4282230444387898b0f8623a2387c59d032207ac3a5874d0ec61ecc2a7865b0ca20b7454c4111919a2f6445e410784620d2c0068007023a08445e58bc9063a19ac35d810702ee08ec20f8111092a001c007892d0d39167e4c68bd911dd10962ce8ac0820f0abc32c834b001a001c08e8211046209742c58bc917961aec330866b063a18c4304859f0472109420f810702221c3c24a830905e22e722cfc34b063a03bc35d866112162f3418482f1162a2e0c2cf869a8f230ce446c4231801a001c08e834b00b608c45e4463183922dea304c34b001a001c08e821104ba182431880ef063a28fc1c34609855e19641a5800d000e0474108825d112a06e43044631912a0d2c5e6860991321654560889d125229ea2c5c759055e1964108800d000e04741a5879117962f2418e86690d76016c2c780ef111224d443f8895112e22742c5889b0b1218222c5c34b001a001c08e87911792016c108831d01de24d44448bcb0cd2163c35d866b0eb20abc32c8233037210940c481070e1e162a304c26312162f344428899067218243184935801a2df41408a9091130d2c3c88bcb0cd20034003811d1792163c35d838d1112249e5eb89889113164c1a5879117961aec493470f84220d2c18e80ef055e19640068a57173e08441a5831d01de0034003811d1792016c5e586610cd60abc32c8a57078e08e411981b90e1e107c0bb811105f212a43c74791846222241a5800d000e0474108825d055e19643c881b912692a665c188ec8f2322241a5800d000e0474108823104ba0abc32c8a3f070e0c643c88934911308c41a5800d16fa0a0451f825311120e1a4d4c899175e23424cfc4e5085124d649a83990aa629ec2a9879b14a223aa49ac553124d03e667080f90ef9249e1c6869a91e31ad4504458b90fe225444d8899113a225c2c5888491bb136c295425d833a097411d486d86720ebc436877a8f230abc108834b063e0c940a18231001a001c08e8bcd11e206e22c7c19d0bf21e421c3c211001a001c08e834b024e2374272801284bb17942c7423184220034003811d06960abc02d805300260e1c54f854511ba1af40a18041074e097413082310b9d23c6108800d000e04741a582af032a2df45fd805b0026151446e825d1113050c03b4759801a001c08e834b0d6a139c36a86678bf6179c00941b9847217cc0dc465983362a922c7c5f90025162e19c86588aa7154c2c589890b1e262a2c5c58b0b3226422a9c8951132161c44b411188de0444239405180a221fc445889511320ce42cb8553137a0b02028cbdb00a1167e4c5859f12a10146333883b10a2014442a46678cce23444a88339008e309416046678cce1d3465088c300a22532333c9ab0f66154c46683390581154e2eb85528c27246c420890d123a245c442859f0bae2c3c60743c18156054c3ac43bf8da2108c36943bb8c9e1b12148c37d17fd083e26884e3183507de22c80b31a7a11d2057c0af126904761a580f50d7e24e454c41198d6a30b436a85f51835043e2d18af081f3168c3da854f0ca22e0a071c389124d02c647180e302ce20240588a8702d634d2058c11d1142304c47780e302d62024471810f077e02c407c8c9f041e046445e818911ae0a6415c87230fc61b142e888e7107a1a9c18281f711e1083e60988ef11ae0ccc45e8119860206bc44088e917da310a058c8a10162038c08783bf02d6239c41e88e310120584562816717ee0c145f68cbd023208d412d8d448233178460d86a70d3a23c433b86b919e502c6071880911c62fdc0b08ac5021e0c0445080b102d62fb464186670cda33cc30940b1823202c41058232821f038c40488e302d60a4469a40f981c6238c4048161158a2fdc07c88a08213192c20d864481f3083418e80f50212083c11c40e3823a228414380e307760f0408780f91179043e40482b5133e) (ReplayFast.packedGroup 6 0x194432986d1144617442f8898f133206442cc87cf937e0ae23c9c993067224623c8c79111dd12ce090812b096603fa3adc1910bae153a3aaca7f11491d3e05c83e108ed1d2e67288790672218a39bcb631335007e6718aec8037068c0fe801f003611da39ac5ab04011c5e1a788f08e2311bc0148470877b01b451a83bd01960bba303c46f08e229a464a46038bae3202100c53b19c62b9468e40e18112023c10040dd81ba0384097807b0ea9102e2058b0c8b0f1944329846f0b0e11c22cfc75b0571162e2a086bd1a51161e05383d9149103ae3288653032216642eb89bf0579031604b80eb0e6a0312286c169025512760a98b60892f194c3a781ee8917194c0558337195a27ca21dc6bd132622e44cb85411a5110e647784e710bd10de3298c2b076910ae3278653067231fa212c0e108171cdc15e440990f213942698c568803139c26884e30f9d05461b7840080db2e7c036896d02a2167c33c8b6512e2161437e8a9088030cac1d843198b422bc2171c2a1194508ae1a686d482bb0dac1d7409580560f92036c15d012a25c4036891102a210e421d86770e9619ec33f896511c625645be415d8d3a02544b8806d122210dc24a84970e0a10944e8848a812b0b8c33c894680eb168434d406d812a01b4471807512c21fb4171409580ea2584171832f11f616542c5869a80eb01d433b8b9e80eb054403a809511f60574471806d0672231c43688ac812b0cbc04a415d80ea29420a8c90b111d0256036892c80eb0b8c21b843b0b0a16345c0896480db0254485888f0812102c20082fd00da23d464d88ac80db0b8c03686770d2a25942c6884b0d3101b63618095061605444b082a11216223c17e81a905a601b40e3815d016a0252036c2a11216223c17e81a905a60b3c03a840b05ea0264036835d016e08845ea879280db0a84485888f05fa06a416982cf07560d9c05e82a11216223c17e81a9059e01b43c9853f030e089c02581f882a30b8c0a8849d12c905460a880950542242c44782fd086e10ec0e786950b060bd42a1809902bb02f43c9415185c60c642eb86c50fc61ed404a850d12ca1a54150890b111e0bf421b843b039e180c2c185850a6a33f42a7409585c6242c44784370876231c0a888fb0d56161c4b2822b12c2175c36287e90ec205744b8868d012a238c0e786030b06161429a866f165e275c24a80a70f6d025646382e302a223ec355822b12c2175c36287e90ec21e043ee876d0532249440a842b06d628e44dc8731025a0c3c13682670032063404a871682bb231c171815111f61aac11589610bae1b142c3896506de057438888e28457161c4b288c71216223c21b843b0b5614ec3018b650af206f40e7868d11c625c41ba895d0455161e51b82e28a1b0b8c24ec587139505465c9897102a20dd4471897102ba259417184358b1a2b020a8c8c7172625c435282e31216223c0a88c2f182e25940ae88e30d0a32cc11585d7037a12744b0415d921605744474151918e2e4c4ae88e312e21a94171890b111e10d42eb815112c22e943ee89fb182e25940e7849d8b56180a21ac6a505c6242c44788890fba27ec60b896502bb073c3018585158105460a6897105c6249440a842b0bb210d40a8815d0a1a130424e860718420eba21ac3ab086925760a683ab161e10d621a895c8e231a1435282e30fba1fa43b189fb0f021d8452186dd15a21cc44dc824d04da2eba21ac9710d860b8c312843508721c445df8530961f25c43428cbf161d2e4e5c98b9e975f0064492881508560ec42c08a43012604bc0b98716973f0b8c4a3c69b0b42251a5c9c43b08722f8433f88e2961f290c0de82e30d3616142c68b0e971b02dc02c812896fb0e3c37c4a7b8bb21324365458b887210ec33c867f0b1625c2057c0af0581242e53d88e316fa212e485884a96fb2e8c1714a9197e21a8224bc4970d1e2df253dc67f17060b8a537c17f03b125a60aa8b608eeb06a453742e3887610d4171896914f6191c54888ad17e20a0c3ba888e9523212c54884a7128d2a464b48a910d392df621b8439092a279424b4b7b8b2629425b2c67b0e962c3e30189648eeb1a7435087750b3a2582573c663030d2ab61b58c48953306bc5ac4a7b94f625a44ae873f152319e42cf870112e129ee2c28af3128d29760d08b6492b310dc21d86690cc2160a148c29f05210d4e05d8352921710dc21c8495093e242a171c96905c618f439f859f886e10e421d86770cf219ec33f867d12e2259447189590dea167c5c6866905da160a508c0c1092524b652888e289172564347848a884b10e421d892c85c70b8c50889610b3a077c4b4843700ea10e421d842512e226bc4b28b750c061a34334866f0a861be40ec82ed092629744ac442585c628442128960942325a42f688ac93a3127c425493583b60be2444c33915750b8e4b4888f115a22242f682e312c10c66204840b0872100421d86ab0d4a23d45f0897085c70c64171492d871e1bd2485c9590d2e2792444c88f12d222b42f6874b12c21a6c2cd89468e9719ec33f874a90db0bf464d4775886e19e433d897116fe25923a5c965039e238a309c5af0352332a304c2fd059d167e3488cee8b172f8447143198b5a180a171c9af12c90b6e1808a3284bb28844dc42318fda2202117c9890322233a08ec2e30ca60b6a088c75d0e46)))) (q (q (ReplayFast.packedGroup 6 0x5544d4822d084b26043548874845b055411689a913562a7c33f8181084a239c1178982884b19fc354842510bd26ae327865318aa21c44bf833d18fd26a654f867f0cf606044d4898111ce08bc4c1810f129526a6116867b094a2b14080822d153e19fc0c08c55084a1d3e4768d0d016110962528181045e2f6c350440b8cfa23941178978845b2a7c33f867b030208b44c088e7045e2c32116ca9f0cf63154116894f0fa62bca189c3e307be104c008801307a108b633e867b030219dc5cf84550e9e25445708af282ab2a7c1168155056f0c4c4c2422f8e061854526415583021944329835b02aa21c44bf8bfd0156064415e875d1376153c2e889aa82ab06041ad867f0cf60ad432984a518aa0adc4a7822f10ea011c055815508490ade0c086ff155602ac0aa840b0c2a298c526838911d2237c46b804706620ada205c0ab056a194c4a889a908152aae43b885f071e298a4b4c011002600243ea422d953e19f433d81810cee2afc4b48985132625ec25284550e9e08b24b4c67f0cfa19ec0c08677155612944b44aab8dfe2df44c0897311ce14ec22a838f149a19d4379861b055a0aac2808009103125a633f867d0cf606045d18b9f08aa2ecc4a7899110ea011c2f4896906522aaa5d9c1810cee14ec3a7867512a223b443b82a9008e2414198896896fb138c2fa8a6495a7186c5264abf8cfa19ec33b835b132625ec22a89530e9e043c4cb435b8dfe0d6a54fc67917d62a7a3adc6510eb5290e29f86748e9f33cc381853b0c2a16a433a857b149a32422afc3df0bf2157a215c4e50e9d06060c08abf0cfa10ac44884fb0cfe220433d88970cee11542548a7d14862264380861517121bd435b86b90dee30c42278bb2948710ac245c319111510ae56984a7121a2b4c25384950cfe19f433d8181157e19dc5dd83391292253c46f845509f629f421589510e02185437a83690dee25c4227877b148510ae46f84fb08aa28ac0648677091210ac245894d10d214ec26d87b90e222df41ef83d30cea317435b80129777129c33e82b512a62ebc4a44a8f85522a3a5d9c4d70a512ebe37e8a0495a7060455f8ba3175e2b4c37184fb0e0219fc33b84550952279451583ed0c2a14ec2d486f50af62ac417688de95a719f45694baf95622542088c1110571281635784fb08aa12a426c8a0514561c44369852d0132046c05f4b9f87d625dc5bf897897271bf43808996941b026405f49a583aa2832116cba3132d079e0de8cba830308b40f3889b112612940c083bb912a2d944454181894a1a8433d8897110a0ce4445853b0cfa224422a867f1102056c2528abf056a0c2432986770b0a16845c3889916fe1854635857b07761c8c15c82bb0312029c58f8181126217744d243bb8cfe220433e88910cf6225c19c86770efa1f8c1d883bb06d2174458f8a7900561ebc6458bd096cf129462141e783ce0d945fe8af112950d962528ab1094a0d9255cc4a515890c4e2528c431319079e11681e714c22ac44a541e7957e12940f383128e431aec55c41e7894a19ec5b08679094a19fc33e86770a762b4c22a8b630e4212fc5b384a50c9e194c36387e90f021d8432e82b903ce1a82390c45502b6129433f86771562254c3548b7d0cea317435d86b711ee1c84053847507c60f7c0088b8180261e72390c6530d421c845ab4b7d91be21a415582ad0f3a0f8c05c847496cf2ac44a94b6386720cac3c88907152a2ae615486749403029c55c418188aa0ce40ad864f0cee19d40c084bf0d8e1f7c3f484eb0f02280437c4181830200ec22a847508e20f8c23f8c8b198e1be2116cabf0d5e08b4449888b14c22d8c44a8b658b361a825b1c67d1122115433f88810cf6225c33b853b0cea0aac15687af07c6333c4168898845b08b433d8a6116c32ac44a74b0f86c6197a116cabf045a2984371cab106cb310c4a6431395622432116c53b14c219f435782b50cee2b4c22a8675161a1bec2d485e914c6185462986e30ab20c4c32284e7045a0d92586ca6115db1a84570c5a70b462542569cab112912b4637d8c52958b310c4c44abf8cf22a4444e4a9f95622552548c955150f2a9c5584a7f8b4e2bca53ec0370076123a52bc6f70de61bc42828a498c3201da521cad30a6128fe32787d694732afc52649698ca625a2504c73d141128d64c384e110f528061b483b093cf14ec0d2855a93bf03cc25e49d1814612f20ecc17703b126fe30a857a893b194c24e49ab930a22c41ac8aaa92db192c21e896c934b1ae461847b78f6e1fa405389e692e3193c32989ab139a11ea4b6c15b14020ec24b2c4551a62123a4b0c66f0ba21562258c6690cf2194c0d285590ba217e42e083bb044a1fa425887610576029c5fc481586b220524aec5cd030d25663278b6680db01b4681494780da28d2496c06d1a491d6603687588ccf01b433341b980da06e2114c06d045101460368050924b01b466e42b380da0aca1c5c06d071524460368cf88c7301b431c476980da1da2485c06d17ed0db6036836c8dc701b4371427b80da09ea004c06d00110046036801091f701b45d948f580da295a009c06d002523c60368a3e8def01b437b48e380da2a7a463c06d150d087e036821e915b01b45e648a580da2b12447c06d13bd21b60368ae090c701b453e404180da010203bc06d00ed212e03689a4902b) (q (ReplayFast.packedGroup 6 0x19a429d81bb131a254c147c59b15e106ee37d8a570dde0a3c280864b0c8a042404485f1001206ec0fe43bb8b5a185447281cf069f0fac2be43198cfe19ec33b8329066e0cac0628455077610e40e785ad0c2a33242bd857d057a19a409a89070c72121c5f041358df61b4a062c67d0cf619dc472897712f6073c06241198cf604d408c83191322253c5848af086330d3c4c183191295211627181ec869f19fc1a7881591da20b446f434f82b612941a784a28eb30e044c5859b12a10d3e06e81cf045a19dc2d5853b15ca15ec188861b0816317405380ab06260af45b54119826a115433f867b045a19e433b8329066e0cac1dd84390232261442288b111fe1abc273839905521b541a78bb90bf603d40f64439932621d445a89030d5e139c3ac83990e42197c5dc8546823308b409a867f08aa037433c867702321da21ddc45511de235c42f843911421abc36a85fb0bce0eec60d4769894a128e251875b87021a8231cc39905520be2251c98b16ca25421c0c5a10b2a253208cc32b066e0ca42d5853b16c62b9435786750622202446b843912720462188c1cf01d632a215ec401081104d633e897312f220b44a440c58d5e0cdc195886f11fa0e6415482bd069d010e251833902b619e4327865305762d5c3ab875f0e46010c3b6873b0efa1f8c06d865d07621b143638959026a090c20a84c107021cac06285b90621153e35c84b18626156a205c6530cee0aec3af87230e761df45a380da87771404693434f869e0c8215ec78f05f108b633c8b15045a03741c681cf0cee0bfc33e897d12aa2c645f58735156908b633c8beb12aa2ad433c838d0a7619dc06e8b15039e16ac2bd8ca90cfa25f422a8ae501d619d439e85c70e6e060417c82610c422f1445d41818cf219f44be84550cee0e3429d8b1501ba073c65485ab15ca03ac33a873d133615ec2e38481019212c41e98ce3030e156c12d83130d7e0882075c2ad19d1037633c818101ba227433d867d0cfe225c4488881071e03ac38284fb0dea1854245889881d7037444984a5077603740c08679113a19ec44b867d112219fc440822d01d62262116c38f0e0618545bf85a9045e20c437a803b0d72141461888a5021103ae06e888b1126129457f40dd830219dc06e822d0eb6205438282bd0cf619fc075838f11ca23ac27d84cd06461adc30d86ee81d71c1433b8ced01d613ec54e86b70647135c2548229001200441e989e4857b060406e88150e0a0af41c783910cfe239440484fb111e12a429642bd8302037440a875b045a1c1433b8ced056a03ac27d8a9d08aa12a437a86b717ca29f45fc816b13562492075c67d0cf61c1433b8ced0cf223944bb897510620adc07580a707d62524087840b12f219b4335861506462b1c5e189310c72075c3b440eb8cfa1c1433b8ced0cf625dc4728831056e16740c886510ca603ac15e840b12f21d743368615089226ec5e1886d0a9e18e45d649ab8cd613ec38284a91356280430e888e90631adc56948158eb619e44c78679154e310a3adc75b102a1ae435b866b01ba0ad44188a9f1557135c26d84a9062624942394a9f81ba1d6c41888150d721adc4d34a4d802200524d3c4a906261ee2418c75b102a1ae435b867d01ba0adc26b867d0eb6205435c86b70cf619ac0c080dd12ee0c4c2378495134e2bb240ac18101ba1d6c15a86771062293426b88149063060406e875b056a19dc418838f11ca293622a89bc906319f433d87050cf219dc54e86f30de223944bb8815081613fc30e83df0b462cd423788310ce62f0c4474a0187da12224dec4a909f628ac53e8705153a0e3c1c983890722033444780a117ca323c4a084d7056520c626b853308de112c3398bc300ed1d6e33c8a908b0f19e433e897d071a14ec58a867708aa12a433a82a9055a0aac48487bd06660f8c3888473097e2a9c500422d81ba060433b822d0b0e1c1433d867d0cfe1d6c477899312f620c41c784fb153a33b437a86b70c3a315c4d9c88f135712a4596475b856a2ebc357867d12ea20540c8859d09ba1abc38286510ca60d6c4d986d310de174419480ab0a9e26f415d45878302037411686791336263c33e81910b3a25f426c84550952161a116c2b50eb608b2430c0a301f52056382867d0cf619dc4728977071e2934676861b056d1d6e33e875b0cd61abc35b86b912f6315c18984a909ae11ba3adc7050cfe19f43ad88ef18be25ea3adcbaf0e0a19f433b88e516fa26cc1c785e319da0ade004801100261f62116c67913361c2c39e822d102a22ea116c73d0652288c45d41ed80220024009881882ab2e8c4c840dd953e055435d86af0cf606041d5875b084a08b415b89ab10c22b0c35480ab12b6207c4bf8bfd11fe275c0c8875f0eba29844a5873b0e4a011c24b81ed04820372212c42513251d6e33d8aab0eb62ae44c0475b95562a7c0aa86bb0cda19fc0c086790ca619dc15b836511ce25fc5fe88ff071e06441998bc305721d7c3ae873b13761d6c4c188b10e063214530894b029a242c02380df03ae309a55fc5a70b3a253215bcaab153e055435782b6955719ec1168981094a26a63e986a0845b2a7c0aa86b70d720c4c334867f056a26a4473822d0e9926a633f84a51a86129435b86b9062619a415a86a1045b1614570855b0aae18542f585ed18d600240da41558cf6) (ReplayFast.packedGroup 6 0x2f0437940c5937a1adc35c80c48037006c01a838d023213ec33b84a907da2792093c2b5175d006e00d8b15056a0c0c01a80dd0cee19fc47284fb095227c456f81bb024e23a459788ed0083185402041278b5614ec100800f024d06ee33f88e509f619dc25489e511be27c40e4856f0aea049c5b288e8824f115457287fd0142026433a8c5d191a1adc60d40418b5a087a00dc67d024e010400d803501ba19dc0dd891309f612a422a8a2b13ca2434253822d0c3618542b68571123606045e7422d8cfa244c0e7867713f20acc48b85ad165e246a0ddc0dd039e00d433b81bb09f612a422a8a2b13ca0d3c1ad861b0c2a15b42b881810eb208b20c0c455095213ec51580c913ca2b9413d818107a50d6e01a84a908aa03740e7867713f20acc2c285ad045b2bc44a6822d12a10d3e01a84fb0cee12a44f283e708aa28ac060865312a6129c1a782bb0ebe1cec3c380db029a054c43c84db11ba11bc296843d07b22e4c2d083f2869f115425480a70156282c43c42b38952115453e857b18d61504320822f899a0c8a0ddc67d037625d44f4834e845b19443298595147e175c3db421f97a62e220c0c6b90452269a093c041003619e44cd86790cfa25f441980dd039e00d415a8677095211544aa8aa7156a16ac29d8587030215ec2e3894309ea031655589a68083010433e803501ba0ad45d783bb12f227a457f89488087186c2a08582808319e439e86790cfa25f401a80dd0cee1364254845504f62a9c303850b187e1a842d089548037006c020867b1715010633c801b071a046401a867705b2031433d89190f260cac37e890307322a7200dc01b008219fc3c8404180362c5401a80dd056a2ebc021401b806a037433c867705b2010439b80c50036010a056c2b5015a176c19c88f2815b02b448e401b8e961d54254845514fa13ec25489e508aa073c4a180c90196006c37c839f0dee0ba4425828117be23741e980891535006e26d861d0ada01dc425828111ba006c04483d3032a07f2021c67d12260ce40214041806a037433c82b50d8601045d7804280831b0c194850b1066247c19b832b10f628d445d8909152a18c402081690502014c09380f501e21ef40d1892315ea112c11241f78016000c3ea40c5856a19a433586af0d762d8c48e85db11e502b61958906808719f40628912806b08b406e8043015a19ec33f88eb13020e3c17f84a5006a26240fb8425165e2644381828d07860d5c45a41f781ba19fc33d821f11d500d6056867b01ba010c33f88eb05fe08b4117842503ee26441468be70b5e00d413c890a83ef02b433d81f7130108be06e821f85fe0e3c37f8b6f1169046633d867d12ed02b6021822d07e219fc05688e714c20462056c67f07e2010c11680dd094a02b4354811910be087c4748b2f0e9d087e33f8809056a19dc2d5853b170a237c48586a10b4223b4381828d0c2a2ea4084821f0bba08bc35c8c1a845f0acc377411981ba19dc0e7838f05fe2c641788735023102b6252867f07e2010c11680dd0cee02b4117831191d22d9446f42b38a020aca117c67701ba08b402183f10cfe02b425281cf071e0bfc17881198cda08bc25140ad88aa16ac29d8ae5023223bc40486ff0d5e0d6c42e8b7d0cea306c2808817127202b208cc1cf071e0bfc18882f0815b1bcc0a18860808708b406e86770cf619fc021891512322364252890d015a2d9448b40ad839e16ac29d857b0c2a2bfc48d404382321b0c33f867d0cf608b406e8677067202b44758827130224dc4b1842512ee12940ad8455081626441f6894f0086029c5b289890b5e244424387d5038e0aac29f8199030e156c33a8c5d0b9a0c4a243c4550c9e19dc1568d1709d614043ef84bf08ea0c4c21cc6b71281102e33d81f7929e2c2457940ad823219fc33e822d01ba19dc1f88439015a2fb4473880711b62384354885f11be010c0538b6511d218542d684550a762dfc5e28911170a15ec0e487fd081634f40fb8471062611fc35c89de88171adc4a085dd17ea0ac410e40ad845a10e430a80dd0b5a18941f881190cee073c2bd8cc90afa2984338853b015a252c5b2897e815b0ce40ad86a90816029c24386a10d52056c22a83390c9e19dc2cd881112422514434806d09020be41b483b10ef62734056854b0d89121e22a83390c9e194c33b895f126621cc03684810c720be4480836907621de43bd876d139a0c3c18686c50d8e12b42dc841507fd10e633f8439102a239a21cc22d07e2298408c843913062bfc4a544398672056c25180dd039e115433b85ab0a7632a413d857b0cda1adc35c86e908160c4c17c80a7090223021f8c67d045a037447289a1039e06ec4ba834f965e25e42d68615069d06ee33b83eb1951046633f867d0cf608b406e82b50cee046448c891311b2247422a81cf0d5e09ec1f8891b0b5a18546648d0b18d606ea1f8c1190cee037433d89190cfe236433e891308aa08b448e86af04f6245c48a8319894a2cba13dc5ab0a762b941888674823319ec11680dd02320c6413d899313021bec4a783f114ca17c445a43f182b6129433d8653097e139c43a80ab093a1a8415d83f10d061d7a13dc0dd045a0c6433f86770b5a1854685843917da239c47786af0df6298c377879f06d213ac13d896c8873037411683bb0b5a185468582b50cee073c6358cc90af6))) (q (q (ReplayFast.packedGroup 6 0x6a42ed485b8d2a2c9a422c8450342065c0d387a4908b21f40d6819b0f5d20c60cf8aa8904f17b4326445d88ba0324246481580a2311a403c1a7032e00523f5c2a105fa0b423e7c2a105fa270a3dbc197034e200a3dac5e9035216bc6574795953220e23c9c6d70f23300c2fd88388f1b179c10a82348f0f14f42ac44e989d21d7e2fd86d48eab06540e481fc8ea312844a9418185a606a40c0474f992e1ee2370c43308621b823a5c1a51a451d0e1398d3a8e7715f434983ea8e6f329c36f471f80a20d2c339866b08ae11641ea831f085608540044143863e050c192415982b20cec1d847198ec627ec16f8ca716ed023e04786448d531344189468986c630420a1c14301f91a0e15889c48caf0ac40788ab3002119460cd8a808c83067c63b411d835a0b52019c4d1108900c601880330239112e2258c2d0cd61acc1898474804b00941f241e18672078221bc2b1086d0e9e09e83a68c3f15fc2bc817718f5181e2f3801100121e722edc1b3033e1eba21bc45d086d107620e802b08e50c560e387a10a7e34cc18a81868bb316544bf45cd8cae19543e7429d89422432134c7810ec202ba132c85b06ba21f20c5c79b112502be19b818b015e0a74668418b84ca062c1d882690769161e273836317f21b520bfc2a902fd15be0bb8c3884db337c431415184da0542277c19503f209cc1408076893b065c0d38818892f125c4a7859b1311125e2c88589143d12461ea886681d31ad4074444b8daa1b4c2f48712884b164c350417f884a0be40bf831e884b0be418f825703b50fbe1af88b087cf056419d8ce687b7335c480437986c62822134c26906f1062e0a781570e3d02be0c580ae872b17b44bf40af815e0ae217bc87f0672226a10cc2190f1a1b6a136ca21157906ee62487eb09dd064e0c9839700ed064e34a81d7072a0be20c6cc650f29060616981a70839049e17e81cf0542150c0cb8d32818b150c06240e581762a5a022c00f1349010605a80bd1871006e33d80410036214a020c67f003620f433b842505ee01141f384fb024e073c020801b01ca2152093c7050375039600d88410cee0bdc1f3842509f6211c3fb88431092194432786530b420604428812710ae007c2eb8a3f165e1f743f487e3092a1db43b087b505760ae40c9854d014e06341ec83db07de11dc4608b411902136c1368605106a1be45f080e4824f0bdc1f381270849060633b804505ee0f9c21281cf13f2186c2d5853b03010f9e33e801b10990bde33f83e705ed10de07880a487cf01140e7801b109e0f9c191c8510646211a1f3c01b084a19dc4fc8a61108e185457f8854808b011400d883687170f9c37943238b362bca184c4e304590116022867f05ef006c41e4045808a109422587050cfa19e400d8677071e33b43828831071e213411684fb153a1bd4336861d178626ca159c5a7108d099e1ac8a2280ab0154095422d8012004c11640458036011424a843683cf1adc35c801281cb335c1b480e481d717a4133404583be109433e801b056a1944327884d008a21445d8859d01d61fa42258baf08aa215c00f86c7097e291a075c01b0cfe20f40ef82b50612210421286530cee1d843a882b9157a007c41f83990552298c17881e710a9011600d867d109a109442081df056a0c2422584fb0a7619fc41e86790cee2ebc22a884716c6123402288550c2a16a438082b305da1bd2022c01b0cfa213422a82b5084a112c5d7885712e21dec33f883d0cee13ec24680c90b4e2794285853b0fee210c424804505ee06241b4883901d61c441f184cd064617942ae40eb900603ac1c5448794fe211a225c01b14c210de5588846884b19e400d885888170f2445285050de90fc635b849087cf141403b43bd95d61b121ddc6b90a021be21c5c1d505e10d6e1f181b10ab9088e1118238869f16b4344428b8d72140437742678b52333c321864514d2023e047845084970694539422d8022200a112c37104ce0eba10fc61b0011081e0ac8a0312b10806004801100261f320fbc21517e907ae269831281d30d3436840e58c9e194c187830d01ce03a40728719040d057e321808f0c8904c635c8312808b0ce4135801b0c9e194c15c8497086e1d7439180450e4a1df43f181eb19c21b142e9824b02621764397872b0e860a6c0af40dd85ce1be2062c1d50afd00d64a08312803f2a0c420401b8cee037401a801b0cf619fc00f8705018a046447584fb071e0bfc37986f50f4219b435b81f70515031633f867701ba006c00f80350e0a089427d81bb069e23bc11688df15be0ad43298455043e031442f88e90156166c59782bb11da080414685ad0ba22ea21a7c0dd006a006c00f8127044908b638284fb03761c1415a8a05043e23bc19e885e844b1c1433b822d11c9007e33e801b006a037433c867710662c541c6897d039e2a9c00f834f131e12a422a8b2f133216b46648279111e0d6c64984f504490d6e2d68279111e0bfc0e789430196251c4d18cfb00960224298434f85fe073c58c8734803f2c5417f8677071a073c33e897d163220cc38683bd1332007c598428b99fe0e2c30f888f05162f9a116c1cf071e0bfc0dd82ef05e213fc687421f895205ac26d8be4840319dc27d84a908aa1234328864f0eba1c8c4dd87e30a9a1b241ec84bf08ee2f9404c8165019906ee0e7838f05fe) (ReplayFast.packedGroup 6 0xba41d080bb06a61a44150817116d60374033810d08aa28641e98c390dd6124a3dfc49705ce0e7c20880bb0d220a8415a81b7001a05f44258b6b14c2134c27281e7002619d422a83eb00862c9a24bc39f01761a4415082b50006001c015884b01ba2dac22a84d309ca29840048443092e1a8208fc69105ce1efc0ed40dd80da116420880bb06a60a84255821f02e2019c06e83d5023e00ac5b5421f88ae1164335869100de0e8409f893507aa1be4215821e81bb0a8459984ab07d601b422b84590cd61a44033806907aa141c2158009165a010c30d80dc965b268415a8b278232125c34f49358d2201cc1d0813b126929ae03780ed07a101b6036811913421a72036c2a101761a4422184ab00d927f653588908a8f134c4fe44438d6e110a25ac6910542286400882e90d6e19d42e286f8882302ec34882a103be0bf43f58cff10020b4c085811f109634240d3819708e2124450c80c9095507ce35c84bc83e3141c25a84110a8d024634882a1024604ac57b835d05920bcc17a8d010dee05dc0db81f103e6024258ac4050d720f942aa86749383116422b80fe840706a42d7820292db0a8417d82f083df06440f7425d8d1e0fb455e40d788aa12a466240d584ba035406b896c84bb27041d880d304b92bae55988628cab12a427d845514562bac294813b0ca92c362f5864c961327ac4224aff89a634aa2fec34b00b200b42fe8215046507ae23981eb08e11e1e2f2878695eb0ab45e8486b80d60a044354aed8a02205a575c4a917c52b4e0d086bb05462d64318804095a302ac4dc48f3810e23cc0fd4ac786d62da44e7815894430c4c51049d9969227644eb4655811a05ba2a7c6690a9d18ce32a8632958b1abc5684abd8952321a4e0c3b113821602029c9d500a601da55cc01b144d2ad638a86f0956704a4040812495570684683800b000600343d245058a0a1be222dc45b0a021232554c19f18712a7e00d8b28953b1d6434f4607915217ec3034a9b8be222c208ec6910dee047254cc3a10a0d235e14b829911ad2a5e0f685df13052a5609e83a28a07140c3794a6f8c2224aa526c69d136e006c45e49d393a61b12304c2a103421822400c2a11a020bf44004a498f9e22ea226c32101de0c7c10680771a722424456844d003a2bea4b9c2d514de0b422a3c5470ce924ae209801112e5241e0b884b290371abc35d890689bf34e4004444792ae111a0f4c6b70d7200240f38a4c81bf1fa43c08727076a037c0f486a08437046434e411d8e021bcc37884ff1491015610b821b0026212c03b84df00a902de05b811c89e702dc0d982d4888f24ac40d872a87f313cc1fc8446879f0f3c352896a84db04a4092805b00a609b232bccc100b6195a547c8ad04712056570869a8f2b0eac42b8d130f2a0cec19788351072205441f4a838a962aea540c59b151929f633c8cd290f3215443c883894e7002c001880293eb12644fa4a718d6a0d2436a4a6f83420c1a0bfc66b08b205fc1cb80ce94d319bc2a185148e6319ac35886b30e612976358803294af0d7c6084719866e1cda23dc2970d0a0dd438c847a945f0a8c5174a478542344251ac6bd128128be1a389e2944317ac2ab4a0b817a02d440c4a098d7e0c4a502c1530156308a501c0ab12d9279e4f38470940302e409549fd89ca30c24f8c0b3017220621fac42d085e0fd239bc153015629c41d8472d93f61d8c3568737155d14563888cf487eb145439683f493cf11bc38880b307a1277e05e80b50fa9271605e80b5002926f605d82d6936714f469f49ab804a0f9420f823684571ad411540c58a7616a458f8557018a269e01583d092c319ac35e86bf0e630c4c237447b852e1a9419c87570fba1cc423d888903122582439c0b30172200a333c6670da91f1e27284d30cad1e561978795107d1d2605e80b51005183656085bb8b2216244a6424d853e1d8c3b689fb05222adc36e824d0b7621cc30687490f8d269617e885a93470bf434a8cf6830b172c0c2854692ef06845ac49738012004c61c4437819210da439c29f0d5a21cc14849038b56240a00ec40500390c560cc83148d0f126c34340458d2a0112496c70912590076034801c862b0aac18a4971855634ca0f0c01b03c1064e154819288171c0c20548798e0e21e2343c68715f9081e19d8206824f1a54093427b8d2a09ea1e0c337078125b600d8b9692c7006c34f495980361a720ddc36f037513be00684ee892f125c3e9404585560112076c2ad01d913a61b184e88f1b0d343c6439785520e5a328c3450ca1195e1a58656826b1abc09a493786762562492c5a917891c863488720924716ac4f3491d86ba2e322c7c53f0b1d160600d858088bb1a5c22e403389b200ca1ddc68f07750a2e347828a8c731a4431c49118d222a3a1f8c68d07e1010e3468042818b1a5406242db86aa0b6a485c35114b924262f88d2c8cb30a9432c40258842009212bc25714dd093e150824e920714ec12548fd8b4620da065c037019601da0abc157076923ce13980768c531f743f489fb0f021b7431483ae91bb17c4074488f802200245c046079152199c303487986be17c451786d709ba300a439c30d10df05d40e24293841a0a4a436c3cf13fa30ea32bc6570d7a0042434c64b0c9a177c31140ed818e03b40524867838e07ea430ccb71a3921760be83d68bb7)) (q (ReplayFast.packedGroup 6 0x56c34e86a11452193c49b83e70fd21f9c21881370e4e1eb4017851700fa18b4137872f0e522ac43d1879707f1010e3bd89cd126e1a72011cb091895005605d82a100460054021847508ee125422a82d106ba01b2026c1b300a5010e34882a10046340405d82d3002a010c0cf8555134e1164027404381760a8401182d300560b441ae8347002a00941f28405082e024420880ec80470bf400a8691054202ec0118a4700aa013429f819f009e115402180b793d226a2021c53f0d2207541f581870086160c12d8220809f11d421c81310ce901360118a47009a002c00187a4809b005434882a10176013423a847108720f8c1e8831301e628640f980c909ee12aa026c05505fa005434882a1017619ac22a8459187213cc1f181b308ee12ac06e80b70dee013c02640dd8cde0f8c0d9855b002a02ec23b82a109e6115c335805505fa1a4405b804d009e2c8408e800901ba16ca026c123005a05a402640dd8c360fc428f86f8816f27040898069009a00b202ac2a10db20d1c1cc86bb145e327406f84f31786014e0cf83d480470bf400a8691054202ec36c805301ae02dc1a383990d7628bc18f8321193a0e5c69c80df178605fc02a878f0922064c011850c816f014c15080b70cb22a941ae81ad01ae005434882a10176043423a8cc5162a0094535812902561e3c07f816901ba149c290800b00ee097c17c410d802a1a4415080bb0db219ac22c8457187201bc5e180ff01ba049205bc05301ae0bf44578839116621f433e849f1651014e17e80530cb203b2029c0b708aa005405d847505fa0a84029802b154a03b641c88b310fa336c4544053816e115406f8015017611d401282a107ca29ac20284071262105c0298aa50176115423882fd092a1b8c43e405385fa00541a982a101761b641648091036e03740b88bc300d6022c02940df802a02ec23a82a10db20d1c1cc86bb145e1c8464e8bc30056217205bc0b7002a02ec2558470816f00543488353054202ec335845908ae037c16480ed0cb202dc61c80370072019c037863902e22c12076c9a100d9037e4d082a1154a01b634e867d115d005634883530542139c26d84d309ca01b400a866f0cd61154231892b01da0bf416489a101be1a442ae85dd0b7a1c543788a990ddd03b634882a1002a19ac22c845509b602ec1698d011a1203b40d98aa881db268406fc6a10d3a19f44ba859d1121005627284d30d220a8405d80df087200444958009002607ac1e9849501da34845bf854717460052076c7d5166a16142a785930bb5037e05d82a10d22134c2728117023e07a40a2800f002203b435b82d301be11a40864145823e05140be8a0f125507a605d87d305420bf45ad417d8faa16243e641458d6e079c00482010b121f5208fc5850886004449580090026080433483d30b2a2dd40f4411781760a8434884d309ca045c221801112560024209801307a22cd4460411789b61a8434d867b022b2604252885281db01b408b84e509a6136c15080bb01da286425a80c90a0d043605d841c81bf01b408b84db0d220d4c15080bb01da286414480c903e20432036c4e509a6136c273869106a60a8405d89e30fd6062403684551096037c002800b086e03b400880c90d6e110c4a08a190cea06dc08a85350b7e17142e5823904c622b438a85530de20da414483d90d4205140be811f053a245208fc32f023e0eba0bec7511309051647f84a5107d047e3bd87b30aa2293c3cd898881bf0a8434884e513c601b422a884b01761fac26984db06a6037c4958443128214143ea87cd17d2292a06fc45509ca134c26d84bf02021a8c35b8d1b057a151c0f687e1045a002419784a502b60f4c3ef86c709d6284406f406d8542278c05d869106a601b408f806f0742043409f81450292048450c82f9004615ba036c4e509a61adc0f3801100da291c602411f89a60a844f184e50d2224ac08f8a4709e6067c4a084590f49047e1508b3306a61a4405d84d309b6141c08682e709ca24ac4d087eb13c6139c10f806d0cb205e40be811f0c22186c2a98222823f26842e786ef0bfe18f42bd821a80db136c05d89a10fd601b408f421f8d220a8427284d31256136c273835308b2125c33a87150b8a1bba08fc7af0f9a297c3ec406d85422ccc05d87eb13c6139426984db0d220d4c00280090046141435b806d08c2047c283810d07320374259410d89a6136c086411f8d6e1a4403983a1072e087c0908af7028a047c17c406d89b601b2282c4e509a6002435b82a113c6008c00180050176136c348835308aa19d42e285cb12521efc37b8505120d1efe22a800500d21efa425c1e718291efe05d87eb05422ccc4f184e509a6136c273869106a6002401186b7088619d42d885bf0b8a172c49484b30116023406e864715690a2634882a101760014005800f08b21bdc23a847309a6139424a80110d6e110c33a85bf0b961efc0648a19022a045c4f187eb036e08e414485530d411efe26d84aa892f139426980110d22116415086b70cea172c2df800f0016001405d8c0913c61fac25a81b7022a2a3a111c1190d3d043637c86f309ce1394537871481bb0e841cf83990592104405d849701ba00941f28405080e139420f812901fe002c00788f1044606da06ec39f08221efc32c80dd109629cc4098b8715e103763df8659092e) (ReplayFast.packedGroup 6 0x34001800b17d21a8208ac8090006093c17d8d0080cf2024038806f00ce00e401b880b0c7220cc1238115007600dc5df89fe84bb2564402424d97de2b5a124c49b1025091e037806700e2202c4048697022b20743fc8037007218e408a88328483006c66941ab84ee34ba021c043119e06ac429422989422c1a0e2c35907b9069e1b189ee82e70a6419982b882b31a3c463838a82ab0df412641038036092434d4043808623ac33f81030d39046637d8a64820b19fc5af410382e6214a06bc68b16b902de05e82d6808702dc06b80bd016a1f5402182fb180e22d205bc0b70085035e0218c45016f0d4445a4043820a2464150801510ea02dc021899301ae225c17e81a705a602f405a81550fa9010e08280431302136437e86af02061b4a05bc1050d22010c4c080b705fa05f412e8b3f13bd02de44b81050d22010c4c082a1038a02dc21c8159017a02d43ea853f045219d423783df023102de22a80b682b310e40ac41c5892a2d820acc47108e613341894155838e214c4a78d1d094e2c02082c10510a5045624f8ad6820b05cc63740438a16010c33c81150d39010e4ca804302aa1cf44298105094a225c08186d10da60efc26889691746177c4c841559232264c429802f002a21d2021c9190086225c00a887510a6129401789930df60552021c01510ea2464082899310a600be252802f008605620d3c2fd002a06a40d08197034e1f544f5845906ce2444390809f030a24f2082c7cf1169040e1af88b480ff1aac197836b053e19fc34d869d045e1fa436386c5082a00fc3b287630ede1de4187830d076212b42dc850f0206132a01fc6ab065e19fc34d822f0fd21b14363841506d60a7c16f82dd025e1de43bf876d061e0c340998097095a091c0ba85b90e8226d43c1872b158e040c08287450f3200fc0e28b830b4e0794222807e825f0dac14f867f05ba0b7c355832f0d8a05741d882410c56079403d812f04dd08be1b5829f0cfe1e043b5877302ba0ec416e830d025a090403d81e50e8e21ba0f5c0591401046635c86b712d1035e08c833b131216743f487810d4207ac1358853094a035c4c041eb876a054c429411993120cec08c859d01ae260449b869a8233167451f869a81af26444c4859d01ae1a6c33b838d023213ec0f5822e81af09b44c4859d0756264406b8101124e0e3408c87010ca9035e43a80d702321a6a136c9890b3a037446741ab80361a740b9c4a7129d045e346844281e30ac40788aea815f14ec581404983560122049c0f5025209b402c8938803302bc4294001822e00641be8aaf05222adc36e809302e60002125c5af0495055e2e9829b14f61cac65c8156853b026464c42898186280a134c69b04bf006c33e88c8848b104c009800900220f441ea846e822304442e6865b0779090e1be872c844311fc1f541eb89f61c043fd41e9854a29d20dbc6bd1411066635e8674815f19e4057869a829f014441c40af844602bc26c824303d2211c0cc859b036e2142057c243044619e41d5884910861fdc42b86a5029e20ec68980af097e136c36388350fd209a441b869b039e07aa057c243092a2b040f480af17f2066642389e90b36115413d8850815f02bc41a8243158207a40e785850d2a125443982ab0a86346442389e90b42166c22a885510a209ec3078617033225844928221030d02be5608857029e20ec10f8495015e11c422a89e8829f088c0a7883501ae27a20a7c6790486053c1b482a1134a07a434d414f86761a9412184950cf21a6c2c2814f0dba1fd43f78781139a0ebc5d28263097e07a412f81df05fa073c0fd80b51089053e11186790ac20cec34d85850d4a090c24a88490fee1814635874904be12fc26684d70d8e08b43f486290b6e1e041d783b1048a01ec0a787c484bf1fe423881e905fa342212dc69308aa19d41528514848720f424a86790d36090c41d825b04be087e10f885084bf215c3ca8585092a088c3fc884713d2169c2d0869308aa20dc42a81a9163e26cc2e885eb045a32cc26684f5029a145429686371a31096e11187f909b229a40f4825b10a21dd410d425b84461fb443c42438cf21a6c12189e884931d5c3ee8a830571090e2c2883d092a088c3fc8455108e16842cd885510a211ec42b870709b206dc62942398eb21a6a057c0af0447298456b40af8a76029c08082b50cf21fe411180af0eae27ec56b869b092a16140f48ae5017e027422c809913d21a4c4a1867509d61a8c4b086df06de20fa057c53b066e212442187f713722d5415d883d107e0a5434a823912c219d422a89e9015d08e619b89b9107a212442187f7092a12a4057ca9307d602bc69088368447029c19b884910861fdc25f84cd09b2135c232822d10ae1a9436389d90fd220fc3b082690d7a26e441b827b1079087e2cd884683d7133426b822d0b0a07ac10dc85503e3168442341eb9992183c39d41e9856620da0dbc4950e6106ce268830883270a6c1d783b1029e32e20bfc487106d05f615082fd1545051600d813794c21a72098c4a71695048e253869c823b043445f411786fe0c3412486dc8227006c5eb410d80361a6c07fc59b121903b634689be81bf17e42f2801081bb006c34d409189b211ba03ec59b00db129c4b1405580362d7a029c5af104d013e34885ad159100be19d84a50086197412184c715ae))))) (q (q (q (ReplayFast.packedGroup 6 0x261c61f81350da20efc2688a96857303ac465884f1306261427383610f6a252c147897e828725cc458411f81d6232c4c282a5032e047c1b089e2823f261407588cb1306140c4bf82a5109e023c17e88e7057223fc08f86b514b618aa08fc3490a060a9400784550cc619a41ee811f064a050c4fb84b70076124a15cc871130a03ac46589830a0625fc16d891503be0c2c19681550572261a047c98305b6245442781df130a03ac465844514660a940cb832906920d8416988ff10e23074053808f130e30a43be8739074612ac473815512fe140e29f87748957071c34b82f50182298406d43a393422b5a047c98501d6232c2228a3306c20d244c182db187a0ae404786910fa1023e36c808f12fe1abc47384ab0b120f741d142b9930a1abc61e80eb11960a94007898308aa1a3c33a854500661b3c2f78a9715da140415c44ab8cfe268434f4445930a03ac46583ef09390e8e1c684ab090e11141d141558cfe1ab4614877914b6055216dc98501d6232c1aa830105b612764f58819093a02da075c0eb1161112e2d4850300ed0ae654586f281d7261407582b886630f741a982ab0ce90ae648a82b90896224c4c1801b143a1a6c2a185d885730d6438485f118262974368424b85320cc415c40eb930a092c44980eb0897006c5d040eb953622c4449879b0c4a161c47f844b130e30fc35780eb14c2258a2c3c22b0a0e00ca225c6d907561a2c43881a70d661ac40f6844b13e203742c78bfc88970d8c273844b0b0e2ff424a89628497261431b865b049622c234ac6b513dd1976308814a811f189461f89870bd216bc5628b7d00662b6c308808e849717c4141865d049621c434a834d045600cc27184d10f1a213c0c481a3032a1cdc40c836911f51a561258871050617c4312801b11fe1a2c61e81190066184432285af12fe1a4e4a5868d8262213a345c987140a213a125c5f1034e19a4125897f0b12037232ec337065621c447f86b5034d196e4c283ab0c6e22c42f8865b0447088c4c3465b8c4a30f435783b50cb518de31b89848cb709341c6814a8cab16142c4863d876a052e37886ef0c8a057c0a585ab04a616b41d140eb83be164c5fe824d01d518de4c186370c73006c50e463781ba16544bf8543116118c61e282510276022c03b462d803608e212ec25d0d3518ae22a83af0ce918a600d81598d3a129c4a8400380060562078c00301e10136001804c8127000c049425b8006096a121c0030485188e00189a6889b000c226461f800623ca2b8c0030ae1187600189e68c37000c396456f800615ba062c0030189145600185148c2f000c38f461580063422248c0030921102e001840a8c1f000c51c4041800601022ffc003128d063e001818e8bb7000c67a44f3800613ca2e9c00319150db6001836c8b9b000c5a245cb800624e22e2c00311e90f4600183d087af000c1eb440d80061032207c003081d0f5600183d48807000c20145b38006250a2d8c00311e116b600186f68b57000c47145a98006231a2c5c0031159160e00188a48aff000c4314077800601da2bec1c9059101b62d3806c8af70f844cf40b191b2217c05888ec8af3200c021c0030af61f6c1ea8403081a0f4c2bc8ad70f7a1a7435086770cfe19ec3ce87fd049e010c2a38ab10f5d15ee4ac8579894e1e722bbc38d06a6073c13b45758156158619e89b88123000c1e883d5092a02445f441858ac2306208fc5610309010e08f8042815f02bc021425b84b6010a08bc1170085013e02780428887110c02140ed81da010a2b9c561183d15c656980428adf29a4021456d95aa010a2b5c56110d1031606280428aab346402145539346010a2a8c9a50085153e42d80428a8f348402145439206010a2a0c755008514ee30f8042824f049c0214045808a010a29ac9f9008503ae075804283ef07dc021434f869e010a293c9250085147e53c804284f709ec021450f9246010a286c7350085141e2c580428a0b18c402144f3996a010a265c865008509562b08254896b332402144b3963e010a255ca630085125e6678042890f1e7c021447f96fe010a23dcba9008511a6635804288c315843e94445970a010a21bcb730085074e0e9804283af075c02141cd839a010a209c577008507260e4804283ab075402144118c2e010a1fcc61d00850fc630d804287db183c02143e58ae2010a1eec5430085073e0e78042877b15b402143b58d1a010a1d7c69300850e362d68042871716ac021437f8ac216c21a9c69500850c262b0880e83b715840ed41dd8ac20772173c58300850b262be8042852315ec02142778afe010a136c579008509762b0899c849b185402142498ad6010a123c575008504562b9804280e31504021406f8a76010a033c5610c4500ee2b083ec807316a402140378ac216ca006c76d0619002e1e383c504fe0c12001c00b136e000a005c0030cfe1a6c24a803b006e204c24d8591103a20a434989fe8007202401c86911066003400580030d2e093201cc039022a092201cc06706162024038806f007200dc12386d9074a0be41508249900a006c34e803b006e12544ff82491039091e006800300161ef4123882100762af4409881d09362ac4006800300161ef401d8abd103a204c24d880910020972123c50b001a002c0018809048e20044028be912b1091e0ef8b870a16) (q (ReplayFast.packedGroup 6 0xfdc031806100be2a0422383af083a15ce22a874e883b039423e8565099a0c2c3fd841c8acb112426b852088fb039424a84a912ae21244a283eb0186257c33e813081871a1c33e8047086210bc037847f12de0f3c3f9878908fa1a6406185a711c215dc446443784e6251220ecac112dd0396072896687eb11cc23780bd016a135c266877706160a9408b41ed83562b02072c1ab01ca21220d5c5a11289062e291808d0a4103965788944808f06ac22581ab01ca30d44b3804703da231452b88aa81cb011c0d583f503da231431280e512de1abc347836d09c21bcc37782610ae6176436840e5808e163420e890f0cf606ac1fa81ed118a0ff41fd83f700c6018402f8431086610b422a844b0952039428a8377109210dc2b2826b111a28cc17e88e103160dd43fa87cb0f02174458b8a7111f11596219842f085a18cc4364437808e07b42ec88c4883b011c21b8681083a1a6a21bc1ab064a011c0f688c506aa0fd44b7873d15b213842cc85bd142506ae2b2804703561a8220ec0470b1a259c02381ed118a0ff41fd83f700c6018402f841c87eb0fd44ab441d8b0a16244968c6087eb011c3438944877f1a1c4ab407589c2111a023c94504e623142ec807512de0ed4357894504e623141fe83fb07ee018c030805f08620efc33e867f088e2384150860f08aa0054315843706ee01bc02082d5083a1fac4248495095222340a98047157e0fd2307c3bf0cfe238403a896f0d5e251413988c5121e30dc17d860e877f01d44b786af128a186c1df86d10da6112c268830b0bbe185a30dc07512de251437d836d0c2f08a44b34075928a29f41fe805f00c60fdc1fd806118c2251433c861700ea259a30bc94504e6231426588aa8bb30d7c45545998da60efc267830a8b0f1384377457f88961b4a2b2c4a5109105ee0bd86228a9b01dc2c185338822192a0c9c33b032514c6342861a8a5f1a0457e450b880a2882011c2fb004505c628581708a5b142c389452b8a161c52228c50b08a1000e29880028a5314ac00145258a5e000a291c52d0005148629480028a3b14cc001416d82da000a0b1c163000505960b2800289eb13d400144cf899e000a266c4cd0005146e2908002895312a400145198a3a000a281c5250005113e227800289ff148c00144fd8a36000a27dc4fd000513e627f800289ef13e400144e589ee000a270c4fb0005137628c80028893112400144d789ae000a26dc4dd000513663808002896f136c001416982d2000a24ec4e1000511ee38680028897136400143958e0e000a1b6c6fd00050d0e382800282d705ac00143258e16000a0a2c70702890c2e009801100121dda157ca8d12ad0a060d280ae84e72564253884883ef12844ac41ed80361a6c0d5c5911289062e1ba86e0811f10bc21985648107179c0fb407d80a2185c30e406d817219ac66f84e507c211d2001c00300da2ff403e894a80db020c04789830006224c45884cb1196252c036884e8223175c2cc81910221023e00188930b461d32041c003031501fe140827300ed000e001839480fb2bc442740039162020c4bf8003034201f2001c08312fe01fc48a8003060201f628188ca8007000c035808312fe0c2c03f89150e060abc458827f1296213c03e88cb06a20db419280811999000e18588b10356020c4bf807f122a1c0c15788ff0afe21c42d48341119622c42f085f303da1ae438185a9057214dc2c4867b0ba2023c19a86ab109e2d443ae872313761f8c2a686c90d3e0f6425f849513422d4c6798002835706ac4a5838d0cf6020c346897e868309fc1a889c68357020c4bf830b00fe2454458827f08f619ec3494083861601fc48a8703055e22c413f81a50bda16bc1a180530356191469184170c2207b41a08083011208dc57c81fc86831ae4225430b91620e541a088cb061625fc4a585270b220372185c98706162b02011c35100450e564c183411196006c25b4341916201fc48a8351060212741a881a106490abe458807f122a09fc1a085870a0a065410882af01c608d44c3868111621a6c51b8589072a260a2c3c07f122a22c41a0814511960c0424e457f916201fc48a8145119602ec485400185320ccc355801b169227642cf87dd0ec61db44fd80008ae32acc2bf81248a07006c34944b78d3616844a544ab95f208da097c12f0d35088e10a85e5047504de2c886a080ff01fc0a288ca80ff088c03f867b026d01fe04788b112b624bc40f83b50ae223fc255807f11cd12ae1da88b103420a8417e81cf1a2a187c2c2874c89270a8417e82d2888b0d4c68f43ef85420bec16943a3876a075462c4361854a065c18082d2869307540c34325860228c2185c59b1295094612881d885b7317418942c3807201bc07642b9876a0934378415580de19d20a1c333136104d63118472811f213c4a5808f104a224a08fc5e9096503ae12686ee811f023c08f897f01d6232c4c288b10f9e1fb4473411f811e189416d80eb1196261408f803311620d7c2fb86d70cbe1abc389411f81d6232c0d4808f130a178c0578a611729023e07588cb011e26844c28ad7130e1abc1f78134811f03ac465898507de213c04782b910e2055416d80eb1196047c50582fd028504d64c181351309055607588cb05fa239c4c182db122a077c4c286710cda0a8c161877511fe25fc1968155026b) (ReplayFast.packedGroup 6 0x20e2307c33106a611c42378515005205544598839113e006c09888a8833301c40cc460393d602f43d245f582d612dc3dc8573082e14722ecc3430bb115ae0a283d90ad6138c22845e388f617661f983c88b7312a44ff459f8e22283423845998a8a257433a4141828212f2097c4a9025d12ae03184bc85df17d42f1801083b70bbc17981db06a5015e203841f00ae12aa219c433115d00a601485d283ef07dc4a845718ae21a6a216c4a908aa1a3c216457b8c5221521eac45907a90a4e08d816e84c31bbc37985ad0b56098454a402d86960f8c02c802d15fe088c00485f90af62cac57d8089052515de33f88148ac719fc11c40d781ae215218ac1bd0b0a18142b183af062915c62c889508a13142429245698262254a0a7c83f106a053c439454d8d4e215a29bc841060220da138c06f0ab107fe0ff82708a6b17a436a44bb828a237225cc47b142d111617f81cf08890c56037829081b7051429640b7897202dc524899a816f2c6c25c82fd10b212ec05b83ab092602f405a804301b6263c18a869719b225f206dc4b90976216424980bb10f6029c553815305420bf406d877d07fa0da4525854e81b70a8439c80db0d4203042c485528a5f2a9c34e450786d60a7c59e44bb923e0c045a680b793d628cc67880b70f7912e65538b9c89630e340e784b4868f0d1c5bc423f88961b3a10ec23f043911f60b48076888f155c20b864288731394075443782ca13ec00144198a4610640014433893614ba218c30107860f140b285fe885f12545d143e789420f9a14dc1a105fa073c1c6828303f5080e1b5867f053e1aac3bc877b0eda2734186829b0d8e287452885b9082a1624101429b866a0a6a216c4e1091110761af8a06861708f411a8081027b04f418543ff8b0a272c1c643fd86762c4a1fdc59115e10fde24f86a087eb162c32443f382ca05b403b43d980ea314a1e7c37501a90efe33e8a80877301ac22843779392000a185c25900ed0b6e19e84c70b3d060e1a9818282f3021403b40f58d7e03d42b8400580de0fb44d98acd0bba1af42e78507000a05e431142bf836a2b5c548427388f605b40b2854c836b09cc25384a5092a1e6c5538bbd12a227a40da84a7099622a2157c9b3096106d65de89511582161403781df118606d425f84b7158602ac19e8ba50fd21d8416088a90312276a0dac8c3075e11544a88921158216142a484710e221ee405382af062616dc4d984b5031205dc0da861d0a0e2b0c47b89d9057e13242618202855f029c46184f50b66026405f879d1a4e23dc19989d70e461f8c55d85d1115206742594273954e2afc560426f85420d4c33a40eb876a03aa12dc68f0871084e10985e7046908be2c285930c7904be2b7825a808f011c0974221808e08ba01fc047007d055e02381568327011c0c9421d808e09ba054c047015106fe02381be831b011c0c64217808e1d02101c04707fd0196023806483ff011c39441db82ee076a0f6c4490a390016002800f036906ae2a381cf16320faa0c1c1cf0a69057e4f4869881c7168444540758d661ac4334831301c616140af855d0d9a01d20afc15f09c61cc424a8b0101c5057e35886b30626057c00880130af1057e35986b10cd6009c00484e308e9038e35886b3062619a4071855681cb004400980090af1038e35986b10bea17dc6024075966a1cc2031c4b9097619d2030c67f1755017e150838b03522c942a881cf077207ea023c07507fa0fec1fb806300c2017c29b864f003619e433d867f118a25bc470801506ee2514023896b054210c425083e7121e0e3c4248551104a2232047c4a1169501d603a808f068611ec4b781ed12cd023e023896b00ea0ff41fd83f700c6018402f8433085a243c2bb896f09b2259c21b88c508fa06ac047864f0cf619f433f844711c21154150801507ea0ddc061833b0c06257a061c455022e01bc16d408f80ea15dc4b784d912ce06ac34d40758186257c03a859b128901d603a808e8187023c0618967035601d603a89448187251404780c3111a169c03ac075158225bc27082ae80eb0ff41fd83f700c6018402f86790cfa01d44b740c3811e030c2d780e501c5030e24a84a90442255c061884881cb09cc46282fd11c2212433f812281c709cc46281a9086610bc21685cd017a02d443088490eee06f40c181c9094e156c33d85910ad20f643c283f2811f10bc21680e508fa1594047894504e62314071841d02be0c2c22b84cd0a46148428a846f08e205341ec80a716da21240ff83f30f161c9c585888d0b5e080c31f883083ff09cc462819f0b0a0f3c2c8888d039207fa0afc08f01ca251413988c5083a057c4b786790d3216141e789b3035222320afc53d0bba09cc46287fb0c221adc33b868f0dea173c4ab815f093616bc5d5888c81c72514072847d0aca15dc4b780e306161fec1da868f077d057e322883102be277412985ab0439038e35c8457099a148c28a8471031612f400782a501760b2c09c80fb02de01dc10b80e28aef19e429bc69d083b21242538944879f169c4a2408f92be107429b847d008e0ff41fd83f700c6018402f867b0b12023c3dd87f1079e25bc4a286870076111c22a8cd4883b039423e856507fa0fec1fb806300c2017c20e86770cf219f44b784470ff60934145830a883b25144af847d01ca166c2b283fd07f6))) (q (ReplayFast.packedGroup 6 0x1ba41cc883f071e210419783690c9e194c17e81cf03062c6442887b70fae124c3ee87490eda2c440c341ad8cf22164043801b10760a8433e884d0cf61b9c31540c98c4a006c41d82a10cfa213433c88590cf619dc2a880c90df21bd41dd866b0d5e1adc11681ad082a135c38885db026e11a41ef85b4835b006c41d867b0c4a19f4426867910b219dc29582fb0746010457a8803035a32c2064c01b10760a8433d8551106e211c53f867910b219ec1f883f9003620ec15080870cfa213433b80c908260be424280cb0902091c3728674848f1bcc0c586b9022b135c11640c98cf2216433e842d1099021e33e884d0cf2216433d86770cd219bc25d84b5010e1be41f28246810f006c41d86770cf619f442684bb0cde0a840438553091a10bc41b40878cf221641cc883f0b5a0da400d883b0cee19ec33e884d0976045462d8841096a01bc428866901920ba4244824907ca021c377883706da09ac42b8497065e2ba2244c67d109a19dc25d84b50cde091e20a8488810f1edc04341158cde19a412381151a0912ee33e884d0cf2216427084b5908e12841fa86a0892f0cbc51f447990ae1abc3154401835a01021fac21b0cf2216433d824d108e166c2d38851030620da1e0c5df0bde039200cc01915ad0d8e2fd8040869b12ec02042c986c60102162ca570081006600c86790d36164442342bf8cbe0102143c5430081079622a83ea83c70d3402041e186be01020e1c44b0da906be2f68040809f1a8456b88d50d3a19ec33f88bd1186166c2d085a7119a234443f806f009d06762f88040831b0fd4020417389c6046208fc5af0e9503b655f80ed15c103de0d7804081db070c03781bd0b0a03b40b9811f08f2169c1f58955059209dc544860508220fb43328661031a243423d8041050e17b432682710a3e0d6c227819d062601dc3ce84cd09ee03dc25e418d8d4a19fc1ba81e082e7070c08f84790b4e16140de8ae112a60fac16483ed15120e540b9411f8b4e211c0de81c30b3a168c2fb81e503c6063415f8abf0b4e168c2c2806f12a225241d784b5121a254c03a811f092e0f0418988c30c5613441628534878305141ec83c1080106360e185a7031a0ebc4a4418d837a070c2ce85a30bee0afc2d385a30b0a2afc4a884b512a61c240b9c3d90d52125a000c4c502e60004260818c898b0a5c16d433388f609cc326852509ee160a0c6c7230fc61d5c3b68763052e1a941be83331692050c55784c50319027604e80be8c2f067402045a5908e169442a46038026002400883d283c31b743fa81e11186277402045f78b4e2534161895087af0f741eb445180ea288a0d2c1a500810386325810908a2038403580890f9207722fac8cd0b36230a2eccbb70081172625388c28a1b2ed402041ab8356073c28644ad850e01020dcc58b037103a60748040893b242c020448786b201021f7c45507dd09fe13f804087b72d441ed447d847e1ac435980e488b312a44f2441589522132207c487076a0934322858302950fbe254824285cf01d424e8b0e83b7058c23e404d8bee010201bc2a10cde199422a845908ae01342ac855d06260f8c20783eb006e07540ed8bd485bf1ac451d42178d2e183a101c455095211c204bc69b143a16141384041808222a201fc67f06d60a7c3bc876305be1dec4e6876d0d560cbc01f830f0d8a1b1c0998097040612b420a821684fb1abc11f41db8b920b9a0e8c3f10df1025623a8931012a0b520bbc4a90be9010602088a10c3626da0aac457095213d42d989f7169d04d64fb85b280bf01d40aa40458c620f0a020c637113e0104319804512da017c43e83530b2619dc34c8637113e0104319804512da1a5c0e840458c6618dc44f804105f6076c13e8495008a05dc166813503a322bc24f8838826b115434b8af50269011613e80410c6e227c022863305f60fbc05e80b510721e9425281d503a2178c51b88b684fb017c43e88a90b4e010431b889f03b60d5445c80450c660bec41c869f15e60afc33d81d70bb1076e31b889f00820bec6228c4b02ee180a022c05f10fa18cc0208637113e0bec150863d116e160c5e388af0cfa076c1f780bd016a20e43d2849f0089076e3198637113e0a8402082fb0c7a22dc2c18bc7115e19f413e805f10fa076c06388390c82127c30b463d9152017c43e810f1071017e31b889f054218cc2a8867b1152010441c82fb094e1a642cd859100be22ca319c041071e22ec33c86328c6f006c319c8a90d3a186e25388388c1f0aac52144338e061adc451428f828a1c5a09bc4a90f71048e4f4869c808320e402088a90036048a020c8a91072129c56b88a91072129c09b889f11760054348828f1166183c1b383990d7610cc15082fd02fa1e84020460f9072227c45484a70c3610ce558887c851f20e414788a8826f22a409b86af00ea22ec33c8636826f227c09b82d308aa22bc454863308650b4e22a84590cca0a8417e8aab05a62cfc020443389362eac43e4137913e22a430788bb026e0d4c34b8432826f20e444f88a9094e04dc150863302aa04c44594637916604c441c460f9152183c1fd88388c1f0a84348860e8c670a8433b867b0cfa22bc22a860f8c1e055424a8b65116501165c880448c530d4c0cc461b85fa28cc30187ea8c2f31b434f460f8c1e112c27184d1180a01c4137889f00aa) (q (ReplayFast.packedGroup 6 0x10202cc059008108461088040850b2754020423b8476010211bc2370081016e02d8040850717e40204235846a010211ec23d008109f62f08040832b0654020419b833601020d8c1b1008109e6141804084cf0a14020425d86960102123c35d008107ee1c18d1f150a0cfc02241598d1e161a06bc0d70af623440ac88ed05fa07ea0acc8550cfe05620fdcc9b008106ee1a28040834319ec2b841278ca20102011c0230081035e06b857b11a20c0410a825c81e3099c02040d7923603c409380d70ac623b206bc0d710ee15ec46882fd04ba215401781e1132d05f6249813783420102093c91b01e2049c42a82470af6234406b88770d2205f442a86af005e265a093c91b0af623440d480f1120a035c43b8999024e23b417e8493138a071c29f89710d2e06ec4bc412786de1ab433c80d710ee0a7c5448aad12f21de43b189fb05ba1b7418a86a1094a2152078c91b0af6234406b8877120a0cb409380f1133219e41b7885502a62c5c3bc825d05fa23b4283813681e307ec4cb857b11a2077c49d882b04ba0bf4078425d946627ac4e2827c83f71abc1b6857e824f246c2bd88d101ae21dc482832d024e0bf4165885511da054c33f81fb0896080c13c899912f230fc24f82e9153907ee48d890503be24ec415832e824f246c2bd88d101ae21dc48281df127620ac42a812706be06844cb86ab008e23b41508493017a02d44e281c704ba061c102822703f61614006836906de1e843488998801b0cb458b869b0ef2194c006425d8a7e0f5c33d825c868f15143e0432f808e265a093c91b01ae21dc0a98905065a0d9c09388ed04f2266461f82e9131619fc098895085d3112c532890511da3144272881708ae27dc161850712f10b0e2548a2a84f30dac33f80d710ee054c1968b170a0e1de409bc3ef12f1049e06b8367089615ec46881270542112c4cc8c3f0d5e1a4453282d30cea16fc0be86011262107c4e28137167d05f6169817d0c1e2712093c57b11a21b6413c89c5024e0fec4a842798af6234430a8bbf08e1035e080857b11a2319c06b4247820a23b206bc0d704f103c602388ec81af035c18082b881af077c49d882b123615ec46882fd017623b406b89970082011c4bb890481af0b0c2bd88d10176139c06b86b5145e201c078834681af139c06b82c3008215ec46880bb034231a4123891d10d604e40b840d78af6234405d84b70406035c4bc42e392ee0102161c57b0e3a234215cc57b11a10ace0d485cc84f309e44de427d900e0b5a13cc9eb100d099e03a8266841b0834020423384660102130c4ef0081068e0d1804080fb01f402042498b9220ea123c1eb01761964639849084531144020407d896e01f210dc58b008108561a8804083670d5c0204173854e02d4591804082bb085402040eb8452211a024c04101d621041ac804910aa1c242f88c130da21ac40d94049809223f4047c0870d350126075884101920bfc047807505c620ec0d5821b10aa0a3438485af07b205cc13c856b02ba06cc02484630ba6250210dc0c9108e021c114415d8e120f6456681b2811f211c0648851010e023a075c0870d36086c2c2801910b21bec0ae885101d6211a0aec01910b21bec35783ab0bd2091c1ec410b85661a6a064c0410492057439e8859021610741af85e701921b4a0aec249003221040ae8249021621041aa8793159509261b6832510b2087600c8840821720ec10e810b0492121c36b42498216121c10e87910da50876085815d89b60324601815c8217112c085884100321cf436782078bce0102085c84100321cf400d80c90d9e1b4c50d80c91082006439e8859021613941b1822c8217210400c88590a4614840c5841b045a098433284bd0272042c0b741c58896081a0aec1c5008104b60ce839504f901ee4b1883a808f0a7c1b5832f0d5600fc1d8815d00f6011c186812d0439011e33f87710eda1d9c3ee80468193133c06442478cba06ca075c0870d2203ac2c8803b048e1a6424a89e513d105ce348838f086605cc11684af040f304c02040eb810e093407586690d6e1ae4116820710a2091c124428b8be60102124c6f502fe16b2103c0390bd6111a075c691010e0ae40758207048e2144161803908fe01bc2f585dd05da13cc1f5845b0459091e2cd8a8115de138442642078e7e103a064c4db0459021e33b801b0cf219ec33e883b10b22134150808710aa093406488570df60a2c22a8443045a05ce2f7817282ff2e6402040c9810e215433e884d0cf2216433d80c90cd212d426c84e101d50326423867910b2006c41d8015106a19f442684550e4220fc19a8677054219ec2218c5d045a18ac043885507ea032457984d9082a1592064c67b0cf221640438855049a19f4426801b1076193c27584e10dd60f9c25084c710821f7c17d814d0815021e33e884d0cf2216400d883b108e021c06484eb09c21284220817f10ae005422a88350e42131c41f85110f522da20bfc67910b219f442680c909c2021c00d883b054219ec357826f0906154c0bf40c9810e006c41d82a10cfa213433c88590cf6032423c41ad85420bf44e18040819319e442c80c9071e21042d68087003620ec150867d109a19ec33b81ad002a115441a8c5d088608b4123883704d62e8c103849509ae062a123c67910b219ec00d883b0cfa213415080870c56) (ReplayFast.packedGroup 6 0x1484291845307e6104419a86690ae6034401c81d705210cd6252849509ea0ebc22a848d020204bc2cf42198202056405b80230076129424a8071015e02d404ec12f08aa080c388809d0c5502d6253803b02f6132426185b702021a941d78455124219e424a866d0d7a17042b988f7091202d4124859f16a216cc3ab80dd09d627ec36d8627043102d638885db033e20c46758598815f01c40ac84a7092a1fa43b081b5111602d435e85c10ae623dc2a480af16a2287a05ac4a702b206d444587e90ec212940fd812f04922d4405588f71372111446f40238076056405b8679094e129425f84cd089612dc4478953158601c4352802309d613ec27e817b0fba1fa44fd87610dbe06d41b4888b016a17fc0fd83c905fe0c0456f8ad1049105ee0388ba5092207ec35e88f6804700ec25384a5099a223c03884b71586112c4a984bf075e11540ac80b7092a12340bd82eb00460e1417688f680470ebc24a845500461232176c3af0cf212443ee83ef11be2b04176858505210bae0ac80b7094e254c0388455094a125405a81fb174a1f743f48761066a0a540a38249054609bc47b8adf059b0df4298414786ce0aea05ac159094e254c1d78455094a125433686bd11ee12443f4876116a206d4124888b0602060421880b5059a03360e4859880470564253814700ee028419a86bd11ee0ea424887e90ec22d440da8023049102860a382eb0142033219ac0710c5507ee19e8335049223dc151862a82f71334447803b0b8e16f41de83ed12a219e4513894d1282025c28f80a102f5056625384a5092a0d0c4f484e1085a00ec0ac81fb099a135c44741fb8686062c29185a907e60fe437a41598d6e0fc40ac40b5816a02f41e9845514ce0a8417d81fb031d0d9e05380ab057e080a14ec4a711ed0a4e1248b2e84ab092402741c58c9a19241bf8410837713dc4f6412d80660e54096413f8b0a1624299412d880a067423e4033825a02dc1ca81c50782112c23e823f0dae112401981bb01162efc2908bf9027e0a4a0ddc12d07820e54225847d0892147424a81ba8237243448988d90b363222019c395025a02dc1e0844b0dae08fc335847d16e2112401986790c9a19242c283bd0872046c0af40d182760a7410180d080cf15542be83af07d500ce1ca803308960f62019c395077600cc1b38395007604b41dd80e500662dc42f786d7047e19ac21c811b089209541bf82790c92019c035807307ad046e254820313fe07b408d859e88730e5416243d7838a04b41ca816f0a110eee1ca84070bbe11f21d8c2010b36223a1b9c5a712c50dae03f81a3046500b60d8802c8693006c626426583460eea129c0bb1585005641b84a5002a06ee56b80b681eb0ec407a4015906e226c00a888505f604144404015906e0eac0178307002a2b0a061c451018606ea08bc47f07a1030e0f082651136030c08b83fd106d08964db8880822f030c44d86ab04ca094c11283290ffe221c3bc877b007e1db44e6888109221a7456b82a1097e194c33d867d016e0c34448820508aa12a4270845d0a2a15bc4228348818708944fe836b11020a841b780b704a6089425484e108ba211434e84550cf6045c4458b65112a01bc0618c5d0aba047c618425384ca078444d802f106d089641b84a7111506ee0dd8882832710e405b4157844a29ec0ab8373032501f625b805104ba01f430e83d5017201640f5847703b600ac129437181720f5a173c20701c906ce0d98ac2838309ac0e083710c1509ee513846283cb151c0f2827a816f02dc46a801b0a5d0afe25b8ac284530b2403a84e7057d036e164822901b60b9a05bc955016e2a1c44e44a187ce0c1c20a8042892f05ac561424b99ae06441254491866a2962244c335136112162a58ac089070c9411f448189ae149222ec4a908b911fe1528a4284271f4402141f5842607d41a343f58cd60fd223cc36d047d103e0d784b285c70b8c2078043816a02f40218748858b06740f086d10d621acc16284e301c91096252842487730ee4323446588922c3211bc21b04fa057411b446381ae226222dc5af1365114610a8884889b03dc026855c888f03dc09b88948887229c12c8474831f02f405a818e87eb115c23283f484b307a412c82d4858f0a9c20082c70921096620083d484a70964129823281eb03d421744218336188a122c66b08de145412286c1083e10840dd82110475047e20f842308dd010608f8040837306e4020405780ae0102173c2e7008110ce3af80408427084c020435b86b60102217c657008100b6016804085370a6c020430b86160102111c2230081020e0418040834f069c020407f80fe01021a0c34100810a061408040883b143c0204415980e0102209c5410081103e28280408817132c020434f869e0102005c00b008107ae0f58040845708ac02040938126010206fc0df00810fd63338040868f0d1c020405380a601020f4c1e900810f9e4b9804087cb113402043d78bfa01021ddc74300810ec63e380408747182402043838c3e01021bcc78700810d9e344804086bf26ac020435d89d201021acc37900810d5e2af804086a3149c020405180a201021a5c9090081007600e8040868b163c020433f98fa0102197cb3b00810cb62e28040862b29dc02042e9944a0102105c20b0081089e113804084eb09d4020429f8bca)))) (q (q (ReplayFast.packedGroup 6 0x3c25b8ac3000e133444784bf13d2115424a81fb02f61f743f48761028e092413782a315be090c47b4023894a003c00384cd111e27a422a8023016e1a3c270842d05861adc01d807103a2028433a4023894a27a40068953001e12fc00384cd111e12dc5618033004600a446f40338676115401980b7174a008c3f488df0f021a5c61488f7055228d2019c4550d1e138421682c30d6e096c01d80a103a1008e19d8375174a273c1fe400f801a254c00389e908aa129424a800f15be19fc01980b70d4a00d412480570ae614545618023121a0dd40a9833b13a61a6c2e885851061008e4f48495000e00d4124857308aa145429f819f0a92003c56f84a5004604bc51b895100b60abc5bd8a1480b713d409a84bc806b00344a98033016e003c56f800713d21154252849500b623dc0aa888f006a00ec306820314ce29442c6846112a217740204035800e129400789e9092a00344a98adf006602dc02d88f702aa223c22a803500a2187202dc45506ce03e201ac071094a00344a9800f15be00cc05b8035121a27a40118495013900d619c83ce8067003c56f800d12a6001c4f48455094a056434784e1085a0b0c486803b13ee07cc44786b703a204bc1b4824906720352007c00713d21154252800f006602dc21681e700760cc2019c4a513d200cc1248495000e15cc007819f04061b640068953036a2b04445858505fa071c4304033801a254c36c800f13d2115425284950066253429f821708de0d9c0db88f713ae037439185850fc6050c0da85d1159e222a019c9e9000e12542a4857280531a5c04b400f93d21a5c0038455094a12542b982030e2211bc28a861d00521e74124859f158611742dc84e109ea00ec05b888f006a18a405788f7140a2432006c00713d211542528495089615cc101871108de01d400688df0d2e174c10b8035012213d404d400d894a27a424a8007089615cc114807508aa1c44101800d0122145404c82490b66138427a80b7111e0bbc616848306520f3c486400d80ea112c09689510a7e294c04e400793d211542528495080a135c0b5800d121a001c007895300661d6423784170a420db456080b6801f00344868007092a27a422a84a502d6253426b800f0856015c12483391572254422485650a52136459c814d03b60f3c02d828b11be10a434b85d308ba11641e9803b07ba01440e9820b11ee061c0c4815080af02ec101400f93d2115424a800d121a001c2d984a502d6135c007842d0076015c28a812f08de105c290852909b21b9437380d1054a11a42a885b480af27a4252800d121a115424a80070b66135c2cf400f801a24344f48455092a001c2d984a502d6253426b80b70cf2289c4a884490a5204ec0b78081051610a42cf8081011601ac09d84d7080e115428a812704060344152819b074a0a1434b805705960bc2006c495094a27a40ac80b708aa05ac26b8679129a289c4a8844908f610dc28e858307e604fc34d4007894a27a427080b70cf2125422a816b080a001c4a980330471001e25289e909c202dc33c849508aa05ac4a68405000e092408f8a27001a2542003c4a513d2138405b86a50cf213ec275849508aa05ac4a684d71242204415a833915720f3c081895104360a2c46f88f70892001c007873f0c8e181436d87ef139a1214444400f85161a9433c800f0db6181439f8646801f0ce420287f50fde1d844e680a905822b0c053842b085e100a003c495094a05ac12484d7080a003c00382ab0422014456180bf01fa01f423b832706be0da40c4871882071a9433c8c33053227ec081400d89ae080c05d8ac308aa11bc388851509c202dc35286c309f605ac4a684070436066c093824506be23dc097820506de162400640b59282025e36c81b51582222c2dd84b10eb101f642384a50db212543368bf9191a12fc26684b7111e2b0c35e88f709221fa43c0876118522d440da890d0492222c17d81808047056405b866108aa129c24a8adf004600ec05a8a6712ca2b0c5fc847300ea06dc25f895311ee0b343ee84908047056405b86610cd2115425384a5092a01f40118a670b7211644b28bf908e613d403a81b7062612fc25b895311ee171c56182ed05d501f656f8159016e198422a84a7094a1254192895300fa2b0c04b8a6708b213745fc407d88aa125425b8bf9014e02ec12480f900fa23da07cc9d7059a1d5a05ac495094a12dc5fc80bb049211542378661094e00ec22c84f5016a05dc18985c10b8e03742c2858d08c212e40d040b588f618e44a84097894e1294011847b12a20c944a98159016e19e422a849501f225340b58097097e133444786bd0b8e05ec47b87dd07de237c0da81831115025e24a84a508aa129c0ac8023064a11ec4a880f9129a05ac0808953016e19e41d7871112c223dc057888f09ea12342cf85db033e025c3ee83ef11be06d417d81ab1115025e33c84890ba2025a057c4a7094a008c192895302b202dc05780b482d7135c57140f981f202da011c455094a125401184d708de0f7c20b84a509ae125428e84a7129a056405b86790e7e09cc516402382b202dc33c8455094e129424a802317f215cc053896100ea23dc4a98219158605ac30e80bb0a46092427a888f13ae03742e387570b0a0fbc23488de8433008c01d83af08aa129c25284950432223c27a848d0316) (q (ReplayFast.packedGroup 6 0x4440b54009835e0022008c09b012202da004c4cd084609f410086030012004c008888f02ee0efc3ec41778136024422c416b88f613f40b583f282e31e6c066416f8232044403b4169815605a20b5c0d5026905a604680b682cf023406d813a82930284334809d0126180c1364141829205020b1c4550952026c2d941618ec215d20aec27d0319056e28c864902a3054432641598d0e03320aac0d500ed05461bf80cc820304040b7405d8202017207dc10101f504a60948ac2824b0494561414d85922b0a0a5c1631585051e0b48ac2828b0584561414382ce2b0a059c0b3158503be0778ac281e703cc561413f8db2188205bc6ef016d04ee37980b682731bc405b41358dea02da097c4f9016d04ae1a180b6824f0fc405b4121873602da08fc39d016d04661c980b682230e4405b4103873e02da07ec3a1016d03e628080b681eb0fe405b40e9871202da06dc38f016d035630c80b681a7184405b40cd849a02da063c6ed016d031638180b681731b9c05b40b58df602da056c6ff016d02861da80b6813b1ae405b40938d6e02da048c68f016d023634880b681171aec05b4083832a07d2002c039000901f635f868280e704dc03e401d803a0442036c5b10615014e13c8052808306bc02040698cd60b4a02cc2471585015627280b680a3001c56b402b800e1a7200cc02b09a20064028819d009a18b2028c1a70456015200cc02b09a2006c00c804d033a29b200cc019016e0464034402b8056014402c80e506c6138c367814500aa01a642a80dd0b2a163447e828110a10156561805508f201a405b405980a200ac5618059016e0064034ca05053a2b5a02cc207003611e402c81f70c222d7c0a283ab01ba161432a822f02962144020883680b301540f880dc80a3078c1a6802d01ca081c0e180e900360eac2bd852d143a020a016c4e3086500ae02881a6803b0ca419c833715860074273802b0d6a1a54016805186ba0b9a015c02b0756007419b8ac3065602442bd80db15722402015c01d06520cdc561832b0672206c4f7820706c6039426a802b00aa0272016c051012602cc05c840c80572b0c41f814f0125007e1b680b6803b0cdc56183ab015a014419c8329019a034c406805900da0074204815d003e01cc03480ef072e0c7409085ab074d007e1d580ad06720cdc00e840902ba16dc00f802b12f62b0c25b849902b612fc1948051019a034c406805915fe20bc49f82b506d60bdc0dc8997005a2634045851713ea144c05b84ed09e202d421f81c111dd022e19c83ab066e2b0c0568051019a0ca4069880d003a10240ae805906d62bfc15a81b9005a263417b899704d612dc00f87a70f621d8c3c080c7076623bc1b4850c803b00ac19b8ac3075602b4028833906520334069880d00b2007c15a81eb025204e40508085011a022c00e836b01a9007602880cd01a62034036805915fe057418d831718ae031400e837081ab0cdc56183ab015a014419c8329019a034c40681eb056a007c01580a101160164094813915fe08cc0dc80d5132d028602880cd01a6203402c812903d604e457f83ab00ee083413281b9005a028206ac339066e2b0c1d580ad00a2033419480d30c4611dc24a82b5101a068c5d182f680570ca419b8ac3075602b419c8051019a034c406805915fe007c15a845501aa07ac094813908ea080c01583e102e20024045823700a2033419480d3101a016409481eb0272265c07a823306e208340bc40f5901a068c17b80ed821e254a06ac3ab015a0ce419b840902ba007c56184b7097e0ca402880cd01a6203422a80d5131a0ad407a81a305ee03b4212843a81eb056c02c823b0466174413e8263132e254c58e84410b2e18d2076c82d12a50356561805907c606c411182bd08e9034e15880f4819b02e4059880c818f0a5c00d8191018e033416e83ad0b3a2e3a063c0c7019b03b452840c7852e006c1d5801f05c2034c54f40c587ca176426f404585f60a844b6804505e502fe203850a8177097456140b587321432057c9f30d361dec4e68a3e8157136405b40a980361aac14c83cc814b2564003c4a7000d02864c688d3113625ec2ce849f12c5027636c836d06b1026e27080b68133006c3128238812f19b45a1409186520514147832b0f5501f610a827f0465018e339825880b711c4652825880af04ac561403588f6147c1f1827100de10441f683f30626115c2668333089e18ec03b84f70a4612a423583eb006a0d4c2e980c5018e018c05240358a760c1433081bb0bc500ce12883b903b100a612b85ce80471c24162400f89a62b0a006c2e904fe2be41194007894a27a422a8007001a254c00784bf099a12dc4478ac3004624340ac80b700520924055833d13b22e9447b87e90d7a1d842b082bb11be0a5434b80b48053001c252800f099a223c014853d004624340ac800d12a612540da888b060206a4159845b08da25442ad8a37071500a6011890d02b202dc4f480290c1a0eba014c029004624340ac80b7094a003c25b8ac3000e133444784bf001a254c4f48455092a00cc0bd81990fd21d841ed81b50492222c1808181031e065c0664033804624340ac860d016d00a6011890d094a003c4f48455092a00a401d8459091e259427d84fd09ba0284172832d079100a633682950ce200344a98023121a056405b8679094a) (ReplayFast.packedGroup 6 0x4cc0ba8065037e07fc3a981ef0412005c04a402b91a205c4227817f02ba036402a8c0c80170b640054025889e05fc0ae80d900aa08b200ec4a90136058c06885228017004424b81b3008a04ac182800b01820f2a008c09900221cf400f80af019200640cf4011804a009c00e80470342018c06b80ab002204dc02b88e50055015e04682130925011e01281a3014a007412a803d80ae01641d14025803a009c012883d011a011c41d813705fa0a840348493007a010c0e387a114aa1f4468a809b02ee12a4065826116da022401d800301720cc2023c241108d009600e80270fda035c05580250022020a012c7f71086215c04c801d03be009c3f68047107e19fc42380250b3612a40af408381ae09e41f58a5b0142016c066838d01fe106c13681490ce2064c05080cd071a15b4084892a80af016412983e6804b02ec15f814f08ee32940128083028e015a080c0ed01ad03fe066838d0c9503f63f6883c81170d2451340838176022c041807681db2394513403d811a00f204cc099004e2104031891b0156004407f81208133007404c8137004e060412984a90926046c4204099823a009a01ec1cb007902562ea853880b703341a7401d803a20dc013805b0156018c231405b803a016c41b802700c6118c0088cd91121018e0038b2e803b026404f801d003e02ac076401d804e026404f806300b600740578101132e00444bd809502b204a204ac09900b6018c013801d015e027c07e8101132e023404a40af8e7a02ba080c007174503f6013859d00b6018c04c801d013e068c25081e10e1d02be0f0857e8133018c02d80af013202ac08f88548133009c02d8063015e03f408f8102812b026402d8139026a05ac097809509ae07b40bf81008207009c047c59d011d03f62ce81070022239434d40af804e03f4081859d067602ba081c087144d03f601387ed023e20f204cc10301fa01dc227810d00aa026200ec01d0342027a00ec59d003a0ae4055801104d1007600e82928253254c39e81e10da21b4c26786068023026c0b184550952159400880e5013a13340a0852303160402008c09301a60042090c3f7122504360ae817f01c902660b48135013a024c07e8098812b04bc02a821b02b609f404a4099831a025614580e480c7009c420859d0305016e0318837014a21fc15f82530406224433e802700b609ea031c09900b6009c2ce811302ae20ea02dc0ab057e0164129805b008a018c0f48c410a06052c0a382c7012a05540c640998242026408641218e7a0532086c09f01db03b44cb409f8192215a04cc02701320afc09081a3021a016412984a1008a110c620808d0296051c012842100ee04a44d7809f0206075c17c410d821a16740abc5c90d410486086859d107601640ab410d803a15ea04cc0990156043445f8059057e094c02d804500c607a462085030296051c1638120821b04340134099804e167448d8099117e016415f815784a62cd402d4121812a04820a6c01f029a15fa0a9cab910fd04f600389b6819f0bfc04b827f032d025e06d812b05fe02340b283f3039628f41788097055a059c04d80ce804f009c46680a510a1043e3368093030a153a077c28d071a0176095805c81830464196402d87022942013c851005a245c013830101822afc44a40d98a4a002432440c1805a245c01382fb11d219fc053c0070d3d01fe1e384ff0c91011612982bf02f6110a013c02d122e08540168917008a23a462289eb00fe009c0cd87cc808b00b448b8045042a111c03f4045820a0114016891708f603040954045805a245c10a804480bb03343258109089e0662022c05d005a245c0538045020a23a2022c0db011a0112053c6a700bb00b448b80a700ba0cfc1e5898b04ce09fc0b78bbd112901760168917092e05b409e80ef112a111c24e807300da0084213805c818319e45c1898a814f0f0c1e2827507e501fe4f582d7059e02f415287cc807f05b4600403d82060bc2016c10f026e00b402c825305aa068c428402d821e04dc0c38901005a0e1c15082fd0926029c0218851038e054c01f81f9007a26b417a87a101820da406c871b162d00fe03f869b0cee3452016c1871202043c0ef802d1266208c2c28157007e23a20abc13705420bf41d184930086071c0bc8383044e2b9c68a403f8d560cec023803f02ae163411087e8830f043c171867b0b761a6a090c0770436071208fcabf0305043e428889501df20944a6408b8116047c0774083811604840c8402d821e26340c381bb1316078439e802d00862144152841507ea070444a81ad010623a4100867f19562d7c00f41c190a21cf401683ab03be0c1c04686750a8a08046558c55003d043e4c681870376262c0f0885103460b54223810f129906ee05a82c481df02ec07783208373115c60641b7918604d404d88c90936097c34f41b581b6023409c41a794fe230a0ccc0a1019a05bc0a481988347068415282a70af2001c338840103460f8c580855a8347068400382a10d3a19fc18841a1814a067e2e4804e833303340628138831f265c0c7869a832f036c09583c8832b023406d821500890646106831e831f16844a941878cf21a741d580070439060e00386a08303094c02c82bf00b505ee012805682f3065c4334009884613340048ac1035e09f41d8416b813a024c072401387e6))) (q (q (ReplayFast.packedGroup 6 0x2d60f28002815f119400140a988fe000a053c44d0005027e0d8800281370694001404d809a000a04cc0f70005025e1438002812b03c400140418082000a047c281000502361ad80028117185c0014089865e000a042c41d0005020e0d5800281030d44001405f80be000a03fc2df000500de01b800280f7103c001407580ea000a002c005000501e61c5800280df01bc00140398072000a039c0df0005014e029800280e30de4001406d8626000a035c613000501a61a2800280cb250400140638aba000a030cae50005017614f800280b7156c00140598506000a02bc5570005011e2ac8002808b06bc001401780060d4c17f81aa801b011c022800d0006087400b840b006a2e9a023c045001a011a028c003042a31e2023c003002e102c5d38003042a05cc037838b15ca0c0422f8802808b003441d4033800602840378039035e033420780bf00660a4201ec003014201bc01c80cd017e0524136862b07d500be04e8055099a115c255400d801a067c02880030816001c01a803d15c22e8c083402b805e00ac48d403d8186068c2504035800603dc050806f07162b9420e835706f2039404e845718e2045a015c02f105a2432012c25300b2009400181a903460b52012c00301ee094c02c8c40801b00340038ba3000e077c028802511da01844a84027800611ec01c81af095a00d43224025800601bc01c80bf01420334062819902920a4413680b700d607641f580f9055d00360128051004e00ac095800d091500ae2e48a4c804f1294013801500061a7410a8c79065e19fc05e824e804f20b4461402588c6000c0d78281081621fa004c0510439000e0138009108e166c560800280130144001c027000600945b38025001200ac0018769094a03140ca800d044900561808014802f19fc00b402b800600ac46185f515e500ae00d803d16be000a00cc1b30032099c015832c807f0354322403d843e037441d400d826e09fc180821506820f2c074816f00da020404280730b860032018c0a100e2049c148402d8cfe0414075402b82de05141e2401987860f2c0a1816e801720f405288bc80130024013802b0016035c0ce80b5135e016a005c00b005600240018027005a165400c81ad1735006639e801904a900ae0048003004a029401588d3094a00c406b810511de2b7414d4031804a000c252875a8057002c001802503460294004802f094a00f402740258646000a00bc0871079002e0048003004e210400b80d700162cdc2c4829b020a2362005c841094a002a00bc02700060c64420400b92b222fa004c0090006005c052887f094a002c0dd84a2802f20dc004c017001600240dd88550016009c07e8011811a0122005c00300160044442889b014a068c43f80c3002a0b440178252802f0d940014011804e002c5b38002801720dc013808f004e000c2ce8a7f1541002600180270226069a001c0030e7a004409584870afd000e008812b0012000c06d82ff012e065c14685ff025e04d408781668007009c00188ef10ae19fc2b440038012004406780090006035c008828d004e03bc33d800b0d3e03bc009c03b02ee27a2001c0030012004409580270682022a001c013002205bc0b68009023217fc013812b000603bc005844f0cf60dda001c013002205bc0b680db001204ac01380d70b2a175c00b8025007e0ca425480910316106400184bf087a1b2c3f287330c5e18140b580b6804b0c04045401781ae03b40134013802e00440b7812b0012004c01f8329018e015404d811901b60da40138215004a03b406b844f008a05fc0ae82b705123032012c01101b6009c080811902de04ac227817f02ba08b200bc01102de04ac0048013036600fa009c01101b6026c4728009023217fc0138013144e035c003800b0d3d004e1db80db01362394063816f02da289c00b80d6801716142c4805c8013002c008812b0026009423184ad0056002409a80d501a60fcc02b8167013a30c4224848080130044095816f02da113c29280d900120542015c0270136224433e813111150096008812b004e08c40ca81528027002c0098025002204ac01580db026a0654013859d006223442e48046806316740038962804b009c008800b002600ac09581950136097c012402b804e1674008812b0062018c09a806507e6015c25688ed005612a4644897880cb1e6c07a4063825604bc02a832d00ae0fcc27f8bd911da03540c6815d0516306a02bc3c9078e08541824031804e1674008812b023205bc196816d006223b42278045000e0364023ca41019901162278055018e05fc0ae8c1a806319fc012c59d014d004e0138063001720dc00580110256009c41e80db032a20ec55c8855004a05941f9801301aa06d409a866b013a024c28d84ff08de08b420f818c804b009c008812b032a20ec06d8ab910aa021c2ce807b092a009409a81670a46034c04e8114804b026c0af400b813e0044013800b042a20dc33f812b144e21540b884ad002e0fcc088813500fe015413e828b0459005e256812b078e0464012816e801720dc013800b002216743e18017022604ac4688171036d00ae09a852309ae13343cd8127189d005e2ce867f02560eac1b480e9023205bc196807902da00ac19e82970496335c3ab875d0d5602a43b1876d0e4a26ec187830d006229142c0837b01ce) (ReplayFast.packedGroup 5 0x2784002401d93c2006e4ac804e80331c2404a4017886a0002008c79b0001003e2c1803f00ed003604e80a8800b2b74000c001000a003400880a50002003c006c019001a005c41b801b0215005e002800100de073c03c80b5013600c404e8058800b0004002835300920294007c06f003a01d4007806905560754045834703720cc2007c06f009a023400e835307aa1f6c156805e800b003400080050032087400b8837056a003c2d28ac0803302940064005800227843538847043a005c558883680030064000893f00ea0014012801e800b000400c8029127d00060008005004a01d400fc01f009a08fa012c0970066009c012401d809a023400e80a680030004014c097005203240968007004e1a82014c0290132025c4f086a7107620dc1b98846805301bc02680470b0a00a40c180c8805301bc02680470b0a00964f086a0803b013403a81e1016e1b541e8846d0629006600c8843027a236a00cc6c30009002e1ff80d6800b001401a800d0002026c00c801b0015006603780390176033405580290292064a005c0270d3500160068005056a002a002c035001a000400d82b500f6001418182b900320284037807900c2347401281c9013a115c01784cd00aa2744206401980561a6a002c07b056a00142bd80190056294200cc12b014201bc03c8061004a027422b802f099a01542e5813b097a046405180fa800b04ac050806f057e006400e830507d601e40308085000a09dc0e483d0806b003400d80348053027c045809b014201bc29d83d300e6015c0368093024e00a4018403593c21a72000c0010011009e570802b08c5009602d807100d9003e04080268003003400d8001031e003c04d8001006a118c4a8882510a9003e0068001001e009401acac100572b84071402588c615dc476400f80de01e4030808f04fe021406b80710ba2003c1e88005067a2b0455d85a10fd2211c0b088de801f01e403384130ace04fa002c0b3010a01e4038806d04fe01bc03081b3001e03cc09281450286012c03b81cd03f9000600682b50102009c2a6801b00020ebc091400180f6022c01c806f008a015c31182b50102009c0c486250002001403e806c80030eac46b82db036602c435387f7000220fa006c00d04aa02fc01280371136254c4128856804b002401582a100de00940cd81d5006900de1a982fd010500d61a38058805701bc04e845704dd0096021817d0542002401e8025010e2e9a012c2a1007a0d4c0378099004a00d4015802f00b20174049803700c9016603680e500b2018a05fc00d04aa02f615082fb0111000e6618002817702fc00140b988b6000a05bc1730005)) (q (ReplayFast.packedGroup 3 0xd2c233800c8037000400d88df0b222b7c520401b802e006c000802d0043004c5ca401b800219ec00b801b0b260014009869e8037000400b8463004a006a00cc9530032254200bc0010f36005c2318001000e0eac01083010a6e0fec4454025800e1b0c00a8463004300040038099042a011425684150112014411a823d054e0c24010806b0f5d0076231812d1135004e00980008037003c44583fb106d003e022812b0016014c020809b089e05bc007812f027619a4023400780021e6c00082550c72000423184ad003a11ec01d801b000e27a441b800b0082026c0578459017213d4116401f8b1a19ec4f0869e800b) (ReplayFast.packedGroup 2 0x1000600140098adc8007002400380bd002e001c00d800311de01d40568355159601fc107400380021e6c00080170036000c0108463001e0072001c0110002007c000801b002e001c00c84630b22008c06288571136005409b800b00d60a340de80e107d203544bd800303ba0244023805b06c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458081 : (runProg 6 (evenMask 217) (s2458081,get4 s2458081 0) p2458081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h76 h100 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458081 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R u101 Z1889 101),Z2802⟩,⟨⟨(R u71 Z362 71),Z3982,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1220,Z2205,(R u57 Z3010 57)⟩,⟨⟨Z652,Z4059,Z652,Z652⟩,Z1431,Z2420,Z3298⟩,⟨⟨(R u65 Z851 65),Z4148,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1579,Z2645,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1073 u69 69),(R u101 Z1938 101),Z2856⟩,⟨⟨(R u65 Z427 65),(R Z4000 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1265 121),(R u60 Z2240 60),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z699,(R Z4079 u100 100),Z699,Z699⟩,Z1496,Z2468,Z3331⟩,⟨Z901,Z1598,(R u60 Z2664 60),Z3746⟩⟩,⟨⟨⟨Z154,(R Z3945 u76 76),Z154,Z154⟩,(R u7 Z1135 7),Z2028,Z2903⟩,⟨⟨Z493,Z4021,Z493,Z493⟩,(R (R Z1314 u28 28) u58 58),Z2332,Z3155⟩,⟨⟨(R u71 Z742 71),Z4100,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1528,(R u121 Z2525 121),Z3449⟩,⟨Z922,Z1653,(R u101 Z2734 101),Z3820⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3964,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R u106 Z2144 106),(R u121 Z2935 121)⟩,⟨⟨(R Z572 u28 28),Z4039,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1365 u28 28),Z2371,(R Z3235 u64 64)⟩,⟨⟨Z787,Z4121,Z787,Z787⟩,Z1545,Z2594,Z3570⟩,⟨Z971,(R u106 Z1756 106),Z2783,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1046 u5 5) u22 22),(R u101 Z1895 101),Z2811⟩,⟨⟨(R u71 Z367 71),Z3986,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1224,Z2217,(R u57 Z3014 57)⟩,⟨⟨Z680,Z4064,Z680,Z680⟩,(R (R Z1446 u76 76) u124 124),Z2434,Z3305⟩,⟨⟨Z864,Z4153,Z864,Z864⟩,Z1583,(R u60 Z2649 60),Z3658⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1107,Z1957,Z2866⟩,⟨⟨Z446,(R (R Z4005 u22 22) u100 100),Z446,Z446⟩,(R u121 Z1274 121),(R u106 Z2250 106),(R u57 Z3111 57)⟩,⟨⟨Z703,Z4084,Z703,Z703⟩,Z1500,Z2482,Z3382⟩,⟨Z905,Z1605,Z2674,Z3759⟩⟩,⟨⟨⟨Z179,(R Z3949 u76 76),Z179,Z179⟩,(R u7 Z1145 7),Z2051,Z2909⟩,⟨⟨Z535,Z4026,Z535,Z535⟩,Z1325,Z2349,(R Z3183 u58 58)⟩,⟨⟨(R u71 Z749 71),(R Z4106 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1533,Z2541,Z3506⟩,⟨Z947,Z1657,(R u101 Z2742 101),Z3826⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3968 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1199,(R u106 Z2154 106),(R u121 Z2939 121)⟩,⟨⟨Z609,Z4044,Z609,Z609⟩,Z1373,Z2375,Z3252⟩,⟨⟨Z799,Z4125,Z799,Z799⟩,Z1553,Z2619,Z3577⟩,⟨Z989,Z1773,Z2790,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3915 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1054,(R u101 Z1901 101),Z2834⟩,⟨⟨Z386,Z3991,Z386,Z386⟩,Z1228,Z2221,(R u121 Z3038 121)⟩,⟨⟨Z685,Z4069,Z685,Z685⟩,Z1472,(R Z2456 u64 64),(R Z3312 u124 124)⟩,⟨⟨Z879,Z4158,Z879,Z879⟩,Z1588,(R u60 Z2655 60),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3936,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1121,(R u37 (R u7 Z1973 7) 37),(R Z2881 u64 64)⟩,⟨⟨Z472,(R Z4010 u22 22),Z472,Z472⟩,(R u121 Z1280 121),(R u101 Z2310 101),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z713 7),Z4090,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1506,Z2486,Z3388⟩,⟨Z909,(R (R Z1629 u28 28) u64 64),(R (R Z2697 u100 100) u124 124),Z3764⟩⟩,⟨⟨⟨Z285,(R Z3954 u76 76),Z285,Z285⟩,(R u71 Z1161 71),(R Z2059 u100 100),(R u57 Z2920 57)⟩,⟨⟨(R Z544 u76 76),Z4030,(R Z544 u76 76),(R Z544 u76 76)⟩,(R Z1337 u122 122),(R u106 Z2361 106),(R Z3206 u122 122)⟩,⟨⟨Z768,(R Z4110 u100 100),Z768,Z768⟩,Z1537,(R Z2565 u58 58),Z3515⟩,⟨Z954,(R u101 (R u65 Z1692 65) 101),Z2753,Z3831⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3973,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1206 u22 22),(R (R u106 Z2166 106) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z631,Z4049,Z631,Z631⟩,Z1389,Z2389,Z3259⟩,⟨⟨(R Z809 u76 76),Z4131,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1558,Z2632,Z3593⟩,⟨Z997,Z1837,Z2794,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3920,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1064,(R u101 Z1933 101),Z2841⟩,⟨⟨(R u65 Z415 65),Z3995,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1242 57),Z2230,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z689,Z4074,Z689,Z689⟩,Z1489,Z2464,Z3321⟩,⟨⟨Z894,Z4164,Z894,Z894⟩,Z1592,Z2660,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3941 u22 22) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1126,(R u101 (R u71 Z1999 71) 101),Z2892⟩,⟨⟨(R u106 Z484 106),(R Z4015 u22 22),(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1513,(R u57 Z2493 57),Z3434⟩,⟨Z914,Z1634,(R u37 Z2710 37),Z3784⟩⟩,⟨⟨⟨Z290,(R Z3959 u76 76),Z290,Z290⟩,(R u71 Z1169 71),(R u121 (R u106 Z2100 106) 121),(R u57 Z2926 57)⟩,⟨⟨(R Z567 u28 28),Z4035,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1341,(R u106 Z2367 106),Z3211⟩,⟨⟨Z774,Z4117,Z774,Z774⟩,Z1541,(R Z2589 u122 122),Z3564⟩,⟨Z964,Z1712,Z2767,Z3866⟩⟩,⟨⟨⟨Z334,Z3978,Z334,Z334⟩,Z1213,Z2170,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z644,Z4054,Z644,Z644⟩,Z1393,Z2412,Z3263⟩,⟨⟨(R u65 Z843 65),Z4143,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1563,Z2641,Z3614⟩,⟨Z1017,(R u37 Z1875 37),Z2798,(R Z3896 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3902 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u101 Z1890 101),Z2805⟩,⟨⟨(R u71 Z364 71),Z3983,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1221,Z2209,(R u57 Z3011 57)⟩,⟨⟨Z656,Z4060,Z656,Z656⟩,(R (R Z1443 u76 76) u124 124),Z2424,Z3299⟩,⟨⟨(R u65 Z853 65),Z4149,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1580,Z2646,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1075 u69 69),(R u101 Z1939 101),Z2858⟩,⟨⟨(R u65 Z430 65),(R Z4001 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1268 121),Z2241,Z3105⟩,⟨⟨Z700,(R Z4080 u100 100),Z700,Z700⟩,Z1497,Z2470,Z3333⟩,⟨Z902,Z1600,(R u60 Z2665 60),Z3754⟩⟩,⟨⟨⟨Z159,(R Z3946 u76 76),Z159,Z159⟩,(R u7 Z1137 7),Z2031,Z2906⟩,⟨⟨Z503,(R Z4022 u100 100),Z503,Z503⟩,Z1315,Z2339,Z3158⟩,⟨⟨(R u71 Z745 71),Z4102,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1529,(R u121 Z2529 121),Z3472⟩,⟨Z926,Z1654,(R u101 Z2736 101),Z3823⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3965,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R u106 Z2148 106),(R u121 Z2936 121)⟩,⟨⟨Z599,Z4040,Z599,Z599⟩,(R Z1366 u28 28),(R u106 Z2372 106),(R Z3236 u64 64)⟩,⟨⟨Z788,Z4122,Z788,Z788⟩,Z1546,Z2601,Z3572⟩,⟨Z974,(R u106 Z1758 106),Z2784,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1050,(R u101 Z1896 101),Z2815⟩,⟨⟨(R u71 Z368 71),(R Z3987 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1225,Z2218,(R u57 Z3015 57)⟩,⟨⟨Z681,Z4066,Z681,Z681⟩,Z1447,Z2435,Z3306⟩,⟨⟨Z866,Z4154,Z866,Z866⟩,Z1584,Z2651,Z3660⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1109,Z1958,Z2872⟩,⟨⟨Z452,(R Z4006 u22 22),Z452,Z452⟩,(R u121 Z1276 121),(R (R (R Z2274 u76 76) u100 100) u124 124),(R u57 Z3112 57)⟩,⟨⟨Z704,Z4087,Z704,Z704⟩,Z1501,Z2483,Z3384⟩,⟨Z906,Z1606,Z2677,Z3761⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z3950 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u7 Z1146 7),Z2052,Z2910⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,Z1326,(R Z2351 u42 42),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),(R Z4107 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1534,Z2554,Z3508⟩,⟨Z948,Z1658,(R u101 Z2745 101),Z3827⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1200,(R u106 Z2158 106),(R u121 Z2940 121)⟩,⟨⟨(R Z621 u5 5),Z4045,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1379,Z2382,Z3253⟩,⟨⟨Z800,Z4128,Z800,Z800⟩,Z1554,Z2623,Z3579⟩,⟨(R Z992 u28 28),(R Z1813 u100 100),Z2791,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3916 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1056,(R u101 (R Z1904 u69 69) 101),Z2836⟩,⟨⟨(R u1 Z389 1),Z3992,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1233,Z2222,(R u121 Z3039 121)⟩,⟨⟨Z686,Z4071,Z686,Z686⟩,Z1474,(R Z2458 u64 64),(R Z3315 u124 124)⟩,⟨⟨Z884,Z4160,Z884,Z884⟩,Z1589,(R u60 Z2656 60),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1123,(R u37 (R u7 Z1974 7) 37),(R Z2884 u64 64)⟩,⟨⟨(R u106 Z473 106),(R Z4011 u22 22),(R u106 Z473 106),(R u106 Z473 106)⟩,Z1282,(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4091,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1507,Z2487,Z3397⟩,⟨Z910,(R (R Z1631 u28 28) u64 64),(R (R Z2698 u100 100) u124 124),Z3776⟩⟩,⟨⟨⟨Z287,(R Z3955 u76 76),Z287,Z287⟩,(R u71 Z1163 71),(R Z2060 u100 100),(R u57 Z2922 57)⟩,⟨⟨Z550,Z4032,Z550,Z550⟩,(R Z1338 u122 122),(R u106 Z2362 106),(R Z3207 u122 122)⟩,⟨⟨Z770,(R Z4112 u100 100),Z770,Z770⟩,Z1538,(R Z2567 u58 58),Z3524⟩,⟨Z956,(R u101 (R u65 Z1698 65) 101),Z2755,Z3833⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3974,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1209,(R (R u106 Z2167 106) u122 122),(R u121 Z2944 121)⟩,⟨⟨Z632,Z4050,Z632,Z632⟩,Z1390,Z2408,Z3260⟩,⟨⟨(R u1 Z814 1),Z4140,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1559,Z2633,Z3596⟩,⟨Z999,Z1839,Z2795,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,(R u101 Z1934 101),Z2843⟩,⟨⟨(R u65 Z418 65),Z3997,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1244 57),(R u60 Z2231 60),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z690,Z4075,Z690,Z690⟩,Z1490,Z2465,Z3322⟩,⟨⟨Z895,Z4167,Z895,Z895⟩,Z1594,(R u60 Z2661 60),Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3942 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1127,(R u101 (R u71 Z2000 71) 101),Z2895⟩,⟨⟨(R u106 Z485 106),(R Z4016 u22 22),(R u106 Z485 106),(R u106 Z485 106)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z736 71),Z4095,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1516,(R u121 Z2516 121),Z3437⟩,⟨Z915,Z1639,(R u37 Z2716 37),Z3787⟩⟩,⟨⟨⟨Z293,Z3960,Z293,Z293⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R Z569 u28 28),Z4036,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1362 u28 28),(R u106 Z2368 106),(R Z3232 u64 64)⟩,⟨⟨Z777,Z4118,Z777,Z777⟩,Z1542,(R Z2591 u122 122),Z3566⟩,⟨Z966,Z1724,(R Z2776 u22 22),Z3868⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3979,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1215,Z2194,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z646 u69 69),Z4055,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1421,Z2414,Z3292⟩,⟨⟨(R u65 Z845 65),Z4145,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1564,Z2642,Z3615⟩,⟨Z1018,(R u37 Z1879 37),Z2799,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R u101 Z1891 101),Z2806⟩,⟨⟨(R u71 Z365 71),Z3984,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1222,Z2211,(R u57 Z3012 57)⟩,⟨⟨Z661,Z4061,Z661,Z661⟩,(R (R Z1444 u76 76) u124 124),Z2427,Z3300⟩,⟨⟨(R u65 Z856 65),Z4151,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1581,Z2647,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1103,(R u101 Z1940 101),Z2859⟩,⟨⟨Z436,(R Z4002 u22 22),Z436,Z436⟩,(R u121 Z1270 121),(R u60 Z2242 60),(R u57 Z3106 57)⟩,⟨⟨Z701,Z4082,Z701,Z701⟩,Z1498,Z2479,Z3335⟩,⟨Z903,Z1603,Z2666,Z3756⟩⟩,⟨⟨⟨Z160,(R Z3947 u76 76),Z160,Z160⟩,(R u7 Z1139 7),Z2032,Z2907⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,Z1319,Z2343,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),(R Z4103 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1531,(R u121 Z2532 121),Z3500⟩,⟨Z940,Z1655,(R u101 Z2738 101),Z3824⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3966,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1187,(R u106 Z2150 106),(R u121 Z2937 121)⟩,⟨⟨Z602,Z4042,Z602,Z602⟩,Z1370,(R u106 Z2373 106),Z3239⟩,⟨⟨Z794,Z4123,Z794,Z794⟩,Z1547,Z2615,Z3574⟩,⟨Z977,(R Z1761 u100 100),Z2786,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,(R u101 Z1898 101),Z2829⟩,⟨⟨(R u71 Z369 71),Z3988,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1226,Z2219,(R u121 Z3036 121)⟩,⟨⟨Z682,(R Z4067 u100 100),Z682,Z682⟩,Z1469,Z2439,Z3310⟩,⟨⟨Z873,Z4156,Z873,Z873⟩,Z1585,(R u60 Z2652 60),Z3663⟩⟩,⟨⟨⟨Z87,Z3932,Z87,Z87⟩,Z1113,(R u37 (R u7 Z1962 7) 37),Z2878⟩,⟨⟨Z454,(R Z4007 u22 22),Z454,Z454⟩,(R u121 Z1277 121),(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z707 7),Z4088,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1503,Z2484,Z3385⟩,⟨Z907,Z1608,Z2680,Z3762⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z3952 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u7 Z1148 7),Z2053,Z2911⟩,⟨⟨(R Z540 u76 76),Z4028,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1331,(R u106 Z2356 106),Z3192⟩,⟨⟨Z758,(R Z4108 u100 100),Z758,Z758⟩,Z1535,(R Z2562 u58 58),Z3509⟩,⟨Z950,(R u37 (R u1 Z1677 1) 37),(R u101 Z2746 101),Z3829⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3970,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1202,(R u106 Z2161 106),(R u121 Z2941 121)⟩,⟨⟨Z626,Z4046,Z626,Z626⟩,Z1384,Z2383,Z3257⟩,⟨⟨Z804,Z4129,Z804,Z804⟩,Z1556,Z2626,Z3589⟩,⟨(R Z994 u28 28),(R Z1814 u100 100),Z2792,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3918,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1058,(R u37 Z1913 37),Z2837⟩,⟨⟨(R u1 Z392 1),Z3993,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1235,Z2223,(R u121 Z3040 121)⟩,⟨⟨Z687,Z4072,Z687,Z687⟩,Z1475,(R Z2460 u64 64),(R Z3316 u124 124)⟩,⟨⟨Z891,Z4161,Z891,Z891⟩,Z1590,(R u60 Z2658 60),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3939 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1124,(R u101 (R u71 Z1988 71) 101),(R Z2885 u64 64)⟩,⟨⟨(R u106 Z476 106),(R Z4012 u22 22),(R u106 Z476 106),(R u106 Z476 106)⟩,Z1288,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z722 7),Z4092,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1510,Z2488,Z3424⟩,⟨Z911,(R (R Z1632 u28 28) u64 64),(R (R Z2699 u100 100) u124 124),Z3778⟩⟩,⟨⟨⟨Z288,(R Z3956 u76 76),Z288,Z288⟩,(R u71 Z1165 71),(R u121 (R u106 Z2093 106) 121),(R u57 Z2923 57)⟩,⟨⟨Z553,Z4033,Z553,Z553⟩,(R Z1339 u122 122),Z2365,(R Z3209 u122 122)⟩,⟨⟨Z771,(R Z4113 u100 100),Z771,Z771⟩,Z1539,Z2577,Z3545⟩,⟨Z958,(R u101 (R u65 Z1703 65) 101),Z2758,Z3854⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3975,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,(R (R u106 Z2168 106) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z635,Z4052,Z635,Z635⟩,Z1391,Z2409,Z3261⟩,⟨⟨(R u1 Z823 1),Z4141,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1560,Z2636,Z3610⟩,⟨Z1001,Z1843,Z2796,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3924,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1070 u69 69),(R u101 Z1936 101),Z2850⟩,⟨⟨(R u65 Z421 65),Z3998,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1245 57),Z2232,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z693,Z4077,Z693,Z693⟩,Z1494,Z2466,Z3324⟩,⟨Z897,Z1595,(R u60 Z2662 60),Z3722⟩⟩,⟨⟨⟨Z141,(R Z3943 u76 76),Z141,Z141⟩,Z1128,Z2011,Z2896⟩,⟨⟨(R u106 Z486 106),Z4017,(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R Z1312 u28 28) u58 58),Z2325,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z739 71),Z4096,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1519,(R u121 Z2519 121),Z3439⟩,⟨Z917,Z1641,(R u101 Z2729 101),Z3789⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3961 u22 22),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R Z570 u28 28),Z4037,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1363 u28 28),Z2369,(R Z3233 u64 64)⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,Z1543,(R Z2592 u122 122),Z3568⟩,⟨Z969,Z1728,Z2780,Z3873⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z3980 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,Z2195,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z647 u69 69),Z4057,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1422,Z2415,Z3293⟩,⟨⟨(R u65 Z847 65),Z4146,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1566,Z2643,Z3616⟩,⟨Z1019,(R u37 Z1880 37),Z2800,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R u101 Z1892 101),Z2808⟩,⟨⟨(R u71 Z366 71),Z3985,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1223,Z2214,(R u57 Z3013 57)⟩,⟨⟨Z679,Z4063,Z679,Z679⟩,(R (R Z1445 u76 76) u124 124),Z2430,Z3304⟩,⟨⟨Z859,Z4152,Z859,Z859⟩,Z1582,Z2648,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1104,(R u101 Z1941 101),Z2860⟩,⟨⟨Z440,(R Z4004 u22 22),Z440,Z440⟩,(R u121 Z1271 121),(R u60 Z2243 60),(R u57 Z3110 57)⟩,⟨⟨Z702,Z4083,Z702,Z702⟩,Z1499,Z2480,Z3339⟩,⟨Z904,Z1604,(R u60 Z2667 60),Z3758⟩⟩,⟨⟨⟨Z161,(R (R Z3948 u76 76) u100 100),Z161,Z161⟩,(R u7 Z1141 7),Z2034,Z2908⟩,⟨⟨Z531,Z4024,Z531,Z531⟩,Z1322,Z2345,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z4104 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1532,Z2537,Z3501⟩,⟨Z945,Z1656,(R u101 Z2740 101),Z3825⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3967,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1191,(R u106 Z2152 106),(R u121 Z2938 121)⟩,⟨⟨Z605,Z4043,Z605,Z605⟩,Z1372,(R u106 Z2374 106),Z3241⟩,⟨⟨Z798,Z4124,Z798,Z798⟩,Z1550,Z2618,Z3575⟩,⟨Z983,Z1765,Z2788,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u101 Z1899 101),Z2833⟩,⟨⟨(R u71 Z370 71),Z3989,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1227,Z2220,(R u121 Z3037 121)⟩,⟨⟨Z683,Z4068,Z683,Z683⟩,Z1470,Z2448,(R Z3311 u124 124)⟩,⟨⟨Z878,Z4157,Z878,Z878⟩,Z1586,Z2654,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3935,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1115,(R u37 (R u7 Z1971 7) 37),(R Z2880 u64 64)⟩,⟨⟨Z457,(R Z4009 u22 22),Z457,Z457⟩,(R u121 Z1279 121),(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z710 7),Z4089,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1504,Z2485,Z3386⟩,⟨Z908,(R (R Z1628 u28 28) u64 64),Z2686,Z3763⟩⟩,⟨⟨⟨Z284,(R Z3953 u76 76),Z284,Z284⟩,(R u7 Z1149 7),Z2057,(R u57 Z2919 57)⟩,⟨⟨(R Z541 u76 76),Z4029,(R Z541 u76 76),(R Z541 u76 76)⟩,(R Z1336 u122 122),Z2358,(R Z3205 u122 122)⟩,⟨⟨Z761,(R Z4109 u100 100),Z761,Z761⟩,Z1536,(R Z2563 u58 58),Z3512⟩,⟨Z952,(R u37 (R u1 Z1678 1) 37),Z2748,Z3830⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3972,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1205 u22 22),(R (R u106 Z2164 106) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z628,Z4048,Z628,Z628⟩,Z1388,Z2388,Z3258⟩,⟨⟨(R Z805 u76 76),Z4130,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1557,Z2630,Z3591⟩,⟨(R Z996 u28 28),Z1829,Z2793,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,(R u101 Z1932 101),Z2839⟩,⟨⟨(R u1 Z398 1),Z3994,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1239 57),(R u60 Z2229 60),(R u121 Z3041 121)⟩,⟨⟨Z688,Z4073,Z688,Z688⟩,Z1487,(R Z2461 u64 64),Z3319⟩,⟨⟨Z892,Z4163,Z892,Z892⟩,Z1591,Z2659,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3940 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1125,(R u101 (R u71 Z1997 71) 101),Z2887⟩,⟨⟨Z483,(R Z4013 u22 22),Z483,Z483⟩,(R Z1309 u28 28),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z725 7),Z4093,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1512,(R u57 Z2490 57),Z3433⟩,⟨Z913,Z1633,Z2700,Z3780⟩⟩,⟨⟨⟨Z289,(R Z3958 u76 76),Z289,Z289⟩,(R u71 Z1167 71),(R u121 (R u106 Z2096 106) 121),(R u57 Z2925 57)⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,(R Z1340 u122 122),(R u106 Z2366 106),(R Z3210 u122 122)⟩,⟨⟨Z772,Z4116,Z772,Z772⟩,Z1540,(R Z2588 u122 122),Z3563⟩,⟨Z961,(R u101 (R u65 Z1704 65) 101),Z2764,Z3861⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3976,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,(R (R u106 Z2169 106) u122 122),Z2999⟩,⟨⟨Z638,(R Z4053 u100 100),Z638,Z638⟩,Z1392,Z2411,Z3262⟩,⟨⟨(R u65 Z840 65),Z4142,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,Z2639,Z3613⟩,⟨Z1011,(R u37 Z1873 37),Z2797,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3925,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R u101 Z1937 101),Z2855⟩,⟨⟨(R u65 Z424 65),(R Z3999 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1248 57),(R u60 Z2233 60),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z694,Z4078,Z694,Z694⟩,Z1495,Z2467,Z3325⟩,⟨Z899,Z1597,Z2663,Z3724⟩⟩,⟨⟨⟨Z152,(R Z3944 u76 76),Z152,Z152⟩,(R u7 Z1132 7),Z2025,Z2901⟩,⟨⟨(R Z487 u76 76),Z4019,(R Z487 u76 76),(R Z487 u76 76)⟩,(R Z1313 u58 58),Z2329,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z740 71),Z4099,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1527,(R u121 Z2523 121),Z3443⟩,⟨Z919,Z1651,(R u101 Z2732 101),Z3816⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3963,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),(R u121 Z2109 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z571 u28 28),(R Z4038 u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1364 u28 28),Z2370,(R Z3234 u64 64)⟩,⟨⟨Z780,Z4120,Z780,Z780⟩,Z1544,(R Z2593 u122 122),Z3569⟩,⟨Z970,(R u106 Z1755 106),Z2781,Z3874⟩⟩,⟨⟨⟨Z360,Z3981,Z360,Z360⟩,Z1219,Z2201,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z651 u69 69),Z4058,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1425,Z2418,Z3294⟩,⟨⟨(R u65 Z849 65),Z4147,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1568,Z2644,Z3618⟩,⟨Z1020,(R u37 (R Z1888 u5 5) 37),Z2801,Z3899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458081 ok2458081)
