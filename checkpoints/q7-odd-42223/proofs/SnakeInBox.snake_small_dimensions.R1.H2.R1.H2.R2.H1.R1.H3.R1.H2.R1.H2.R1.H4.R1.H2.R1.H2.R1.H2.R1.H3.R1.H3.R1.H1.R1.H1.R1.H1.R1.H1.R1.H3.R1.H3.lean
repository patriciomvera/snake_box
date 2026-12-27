import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2457348 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033171975) (lf 286725) (lf 286725)) (lf 10920688686960707141640) (lf 1777861) (lf 1007667)) (node (node (lf 1695889) (lf 11543273516) (lf 1695889) (lf 1695889)) (lf 7583703085) (lf 69825498701911) (lf 141304359002337)) (node (node (lf 119307280507029) (lf 15436734566) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 57731273498665) (lf 3178801)) (node (lf 123705863954585) (lf 99135754527527676485877768) (lf 139104396091627) (lf 3359079))) (node (node (node (lf 13221568645) (lf 94568200896536) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 1777753) (lf 206716307161176)) (node (node (lf 10805715085) (lf 13893025846) (lf 10805715085) (lf 10805715085)) (lf 3691405347) (lf 12986944728738332016672) (lf 3252619)) (node (node (lf 2214830101) (lf 125359358771296) (lf 2214830101) (lf 2214830101)) (lf 105015911309487) (lf 66527500509225) (lf 3547567)) (node (lf 24741763391523) (lf 1695949) (lf 8855504637150434525356) (lf 3408241))) (node (node (node (lf 22541666164741) (lf 94568469331996) (lf 22541666164741) (lf 22541666164741)) (lf 90673421184014633310388236) (lf 16711884953) (lf 8389615707)) (node (node (lf 10537345173) (lf 126456320278586) (lf 10537345173) (lf 10537345173)) (lf 105015777091751) (lf 59930162274341) (lf 3211535)) (node (node (lf 2080595991) (lf 138554572243056) (lf 2080595991) (lf 2080595991)) (lf 565315) (lf 128108474212521) (lf 3244363)) (node (lf 95119098552453) (lf 15906611405) (lf 140203907735783) (lf 3187075))) (node (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (lf 11879702699) (lf 12839492372788972978204) (lf 69827243532351)) (node (node (lf 47832447049751) (lf 13893173320) (lf 47832447049751) (lf 47832447049751)) (lf 136901614182553) (lf 108203214782563847118798886) (lf 3522847)) (node (lf 1318945) (lf 1630279) (lf 16040943787) (lf 3277149)) (node (lf 56628540137507) (lf 53331750395921) (lf 141303419363565) (lf 10470088732)))) (node (node (node (node (lf 1335429) (lf 15435874311) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 1613973) (lf 8121147495)) (node (node (lf 1695903) (lf 11543429164) (lf 1695903) (lf 1695903)) (lf 7583703057) (lf 69825364418591) (lf 141304224751857)) (node (node (lf 119309428007061) (lf 16644694136) (lf 119309428007061) (lf 119309428007061)) (lf 8523341883) (lf 66527500755017) (lf 3506487)) (node (lf 123705863905425) (lf 8560262142083443769540) (lf 139104127639725) (lf 3506535))) (node (node (node (lf 11074183301) (lf 109961363914776) (lf 11074183301) (lf 11074183301)) (lf 102816082649251) (lf 66526426882121) (lf 141303956185305)) (node (node (lf 14026940553) (lf 126456051843126) (lf 14026940553) (lf 14026940553)) (lf 1507492) (lf 8302034753247350751392) (lf 3326211)) (node (node (lf 121506840682651) (lf 138553498501216) (lf 121506840682651) (lf 121506840682651)) (lf 140200551866527) (lf 128108608659625) (lf 3293509)) (node (lf 55528357437477) (lf 1679437) (lf 62129856929895) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 792728653582860428) (lf 136903761928345) (lf 2072701)) (node (node (lf 10537312389) (lf 139650460008506) (lf 10537312389) (lf 10537312389)) (lf 104465954168982) (lf 13134568226422339960868) (lf 3326223)) (node (node (lf 6375858207) (lf 139654889193596) (lf 6375858207) (lf 6375858207)) (lf 55530505183301) (lf 136904835670185) (lf 3178833)) (node (lf 125905424130181) (lf 663631) (lf 8855513644349823500462) (lf 3416479))) (node (node (node (lf 112711552966797) (lf 11274936360) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 15101304989) (lf 14093884496544902529086)) (node (node (lf 86871620378758) (lf 126457259802696) (lf 86871620378758) (lf 86871620378758)) (lf 12752216234) (lf 131407277777063) (lf 3211559)) (node (lf 2214830105) (lf 98531217821735768159698950) (lf 62129722712109) (lf 3342687)) (node (lf 88859811120685952352403462) (lf 62127843385361) (lf 141303419363537) (lf 11543830572)))) (node (node (node (node (lf 1409359877) (lf 16643981319) (lf 1409359877) (lf 1409359877)) (lf 101716705222793) (lf 14832672917) (lf 8523800663)) (node (node (lf 2214731785) (lf 131952938975276) (lf 2214731785) (lf 2214731785)) (lf 132503030849705) (lf 139652943691934) (lf 1157564759124410592)) (node (node (lf 7969822190145161576596) (lf 17047347326) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8523341871) (lf 62129454227529) (lf 3277119)) (node (lf 1335331) (lf 8560262142083443769480) (lf 139104396091597) (lf 3195245))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 53332287234073) (lf 140754200363224)) (node (node (lf 3422724115) (lf 139650191573046) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 6913040483) (lf 3482023)) (node (node (lf 720662262378037388) (lf 136354743648356) (lf 720662262378037388) (lf 720662262378037388)) (lf 1144019321196298398) (lf 136904835915977) (lf 3342663)) (node (lf 10773348923200854310916) (lf 6241755205) (lf 69826572574767) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 123155772080156) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693858444) (lf 8255168603) (lf 140754468831452)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 12416639129) (lf 1062977070777794724) (lf 3211543)) (node (lf 12819112095) (lf 13758963909) (lf 9150666052578913616040) (lf 3359063)) (node (lf 15369281669) (lf 1712335) (lf 62129856913457) (lf 3383707))) (node (node (node (lf 647185) (lf 125355600674856) (lf 647185) (lf 647185)) (lf 26941189365801) (lf 16980353229) (lf 141304358887615)) (node (node (lf 13745439023113) (lf 139651399532616) (lf 13745439023113) (lf 13745439023113)) (lf 483373) (lf 1071984270166769830) (lf 3375401)) (node (lf 6509830173) (lf 1646665) (lf 62129722662989) (lf 3473761)) (node (lf 127005875298467) (lf 123709085556937) (lf 8892402629997261095088) (lf 12483354682)))) (node (node (node (node (lf 4630683653) (lf 17046683655) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123400) (lf 12618104422856315822102) (lf 7986667575)) (node (node (lf 5436088337) (lf 102266795671606) (lf 5436088337) (lf 5436088337)) (lf 132503030800529) (lf 53332287299617) (lf 3162371)) (node (node (lf 102815008792731) (lf 16107044950) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705583) (lf 57731139051561) (lf 3440961)) (node (lf 11476967587) (lf 745551) (lf 139104127590573) (lf 3285391))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 16711950553) (lf 1153058409375531192)) (node (node (lf 15944596496389) (lf 13893058618) (lf 15944596496389) (lf 15944596496389)) (lf 11437512784544503578662) (lf 6913024035) (lf 3211529)) (node (node (lf 990879889489035404) (lf 136354877866086) (lf 990879889489035404) (lf 990879889489035404)) (lf 516129) (lf 132506789388489) (lf 3490121)) (node (lf 11611185315) (lf 14832771277) (lf 110621361578709332567638062) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 136349911810076) (lf 110512261177481) (lf 110512261177481)) (lf 3154468903) (lf 68725987057741) (lf 16980476124)) (node (node (lf 30238650343447) (lf 16643981379) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297241) (lf 1892455) (lf 3424537)) (node (lf 14966579355) (lf 15369609413) (lf 8255299691) (lf 3539287)) (node (lf 56627600613411) (lf 1712209) (lf 13577312605488510992432) (lf 3539327))) (node (node (node (lf 9961593105864873607174) (lf 138549740404776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703017) (lf 1826911) (lf 1153061708313116862)) (node (node (lf 10330573015638421454868) (lf 15034081376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1024045) (lf 1908841) (lf 3506473)) (node (lf 6509830161) (lf 44535120437257) (lf 68726792429613) (lf 3391845)) (node (lf 8486322024707362447494) (lf 132505178546321) (lf 1007735) (lf 1105999))))) (node (node (node (node (node (lf 548869) (lf 15033491552) (lf 548869) (lf 548869)) (lf 10920940892388331929636) (lf 1777813) (lf 811059)) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (lf 3288670225) (lf 53332690001951) (lf 141304358969585)) (node (node (lf 119307817394327) (lf 16107044943) (lf 119307817394327) (lf 119307817394327)) (lf 4228341815) (lf 66528037642343) (lf 3359031)) (node (lf 88521223381137) (lf 99135754527527676485861384) (lf 132507057873069) (lf 3408231))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 53332287348809) (lf 1693419988264484952)) (node (node (lf 14026940557) (lf 12214517814) (lf 14026940557) (lf 14026940557)) (lf 3691405331) (lf 12986944727638820388896) (lf 3260675)) (node (node (lf 51129237020685) (lf 126458870415456) (lf 51129237020685) (lf 51129237020685)) (lf 105015911309471) (lf 132506789404901) (lf 3178821)) (node (lf 55528088969251) (lf 1925325) (lf 9298240007368015970476) (lf 3441009))) (node (node (node (lf 40133852209157) (lf 100066027552796) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125925) (lf 136904298930377) (lf 8523833451)) (node (node (lf 10268876933) (lf 131953878499386) (lf 10268876933) (lf 10268876933)) (lf 105015777091735) (lf 13134568226422340206660) (lf 3244303)) (node (node (lf 6375596059) (lf 139654083887216) (lf 6375596059) (lf 6375596059)) (lf 581699) (lf 136905372803273) (lf 3260747)) (node (lf 125905692598437) (lf 15906480269) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 102265856147496) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 12839492374438441746460) (lf 69826975227967)) (node (node (lf 84022336846697872777953286) (lf 13422477384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1116994424628641944) (lf 108203214755541699262988326) (lf 3178785)) (node (lf 2214846489) (lf 56630687899719) (lf 130857723322538) (lf 3211615)) (node (lf 56628540203047) (lf 62127843418129) (lf 132507192107185) (lf 11274616839)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 14832836805) (lf 8121147479)) (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 105785658223678075989245982) (lf 141304224751841)) (node (node (lf 119309428072601) (lf 16912449615) (lf 119309428072601) (lf 119309428072601)) (lf 4228309039) (lf 66527500754985) (lf 3522871)) (node (lf 725166411895472272) (lf 7969930299079227113608) (lf 139104396091621) (lf 3539303))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 129205167055019) (lf 48934106505241) (lf 141303956185273)) (node (node (lf 11879587985) (lf 131953610063926) (lf 11879587985) (lf 11879587985)) (lf 1507476) (lf 9445746397716005191840) (lf 3350935)) (node (node (lf 86322065875085) (lf 139653010145376) (lf 86322065875085) (lf 86322065875085)) (lf 140200551833775) (lf 136905372803303) (lf 3211591)) (node (lf 55528088969221) (lf 5436448837) (lf 69826572574827) (lf 3539313))) (node (node (node (lf 40134926016521) (lf 10469629980) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907620) (lf 1117015867454455960) (lf 68727732019293)) (node (node (lf 10537312389) (lf 13422362691) (lf 10537312389) (lf 10537312389)) (lf 101167352037526) (lf 130307766132901) (lf 3490065)) (node (lf 86441664369572614550798358) (lf 42336097181701) (lf 9150666052579048063144) (lf 3211601)) (node (lf 11611185285) (lf 647239) (lf 9372026984762365821102) (lf 3441021))) (node (node (node (lf 918820095555379332) (lf 13892911144) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 139103322218701) (lf 14093884496544902398014)) (node (node (lf 100066162565254) (lf 131954818023496) (lf 100066162565254) (lf 100066162565254)) (lf 12752216218) (lf 131407143297191) (lf 3227943)) (node (lf 53328528777241) (lf 113263121064070) (lf 68726792478821) (lf 3375457)) (node (lf 100616656707747) (lf 62128917192721) (lf 141303419347177) (lf 12214255623)))) (node (node (node (node (lf 2483101701) (lf 16644104312) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 120960776175764) (lf 8523800631)) (node (node (lf 3288473609) (lf 136350985551916) (lf 3288473609) (lf 3288473609)) (lf 97318390276241) (lf 1843297) (lf 1157564759124345056)) (node (node (lf 7969822186296669536392) (lf 15033172054) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8523341855) (lf 62129454227497) (lf 3350935)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 139104396091565) (lf 3309933))) (node (node (node (lf 319495) (lf 125354526933016) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 66526963769369) (lf 140754200363192)) (node (node (lf 3422740499) (lf 12482797626) (lf 3422740499) (lf 3422740499)) (lf 34638307680295) (lf 7181475939) (lf 3547567)) (node (node (lf 8117288054694580748428) (lf 138553766936676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1144019321196232862) (lf 136904835915945) (lf 3375433)) (node (lf 95119098552483) (lf 7315497029) (lf 69826438324327) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 125354795368476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 1810525) (lf 17181941996)) (node (node (lf 17044108140563) (lf 15301640259) (lf 17044108140563) (lf 17044108140563)) (lf 16711622839) (lf 127558718357668) (lf 3227927)) (node (lf 14966595743) (lf 125907840344261) (lf 1925227) (lf 3424599)) (node (lf 8412490009117514285188) (lf 1695943) (lf 62129856716849) (lf 3441023))) (node (node (node (lf 385055) (lf 126455112319016) (lf 385055) (lf 385055)) (lf 3288719405) (lf 14832738461) (lf 140754603065566)) (node (node (lf 18143619768329) (lf 704591) (lf 18143619768329) (lf 18143619768329)) (lf 483357) (lf 127558852591782) (lf 3408169)) (node (lf 2214797329) (lf 44535120453701) (lf 62129722662957) (lf 3490145)) (node (lf 127005875364007) (lf 132505178579145) (lf 9445818464107209818288) (lf 1105987)))) (node (node (node (node (lf 4630814725) (lf 17046757502) (lf 4630814725) (lf 4630814725)) (lf 8560118009301034107016) (lf 12618104419557713690646) (lf 2039929)) (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 797232803100295312) (lf 12986944728738600517712) (lf 3187075)) (node (node (lf 10604478619) (lf 16643981398) (lf 10604478619) (lf 10604478619)) (lf 69823216672815) (lf 66528037642313) (lf 3473729)) (node (lf 11476983971) (lf 876623) (lf 130307497500845) (lf 3309935))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 15101272217) (lf 1153058409375531192)) (node (node (lf 1243008891726479364) (lf 12482953274) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11437512784544503578646) (lf 1876069) (lf 3227913)) (node (node (lf 2214846487) (lf 138553901154406) (lf 2214846487) (lf 2214846487)) (lf 4228259873) (lf 132506789388457) (lf 3539273)) (node (lf 125905692565667) (lf 15906513101) (lf 110621361574202983892762670) (lf 3473785))) (node (node (node (lf 110512261243017) (lf 138548935098396) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 53332555702301) (lf 2089087)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 12416524441) (lf 57731273252903) (lf 3473689)) (node (lf 12819095703) (lf 13758931077) (lf 109412288176133265261609002) (lf 3178845)) (node (lf 30239724216359) (lf 53331750395977) (lf 13577312605488510795824) (lf 10200743943))) (node (node (node (lf 1187975) (lf 139649252048936) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 53332690034775) (lf 140203706269886)) (node (node (lf 10330573011789929414664) (lf 15301640271) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1024029) (lf 62129454243941) (lf 3522857)) (node (lf 87046200935750735069642768) (lf 99135754527527676485877828) (lf 59930162339885) (lf 3424613)) (node (lf 1384489) (lf 132506252353681) (lf 974947) (lf 1695879))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940888539839889416) (lf 1810629) (lf 1666398940256026674)) (node (node (lf 1433735) (lf 11543371820) (lf 1433735) (lf 1433735)) (lf 7583703081) (lf 69825498701855) (lf 141304358969569)) (node (node (lf 88520954912905) (lf 16107823216) (lf 88520954912905) (lf 88520954912905)) (lf 4228341807) (lf 62129454243913) (lf 3424567)) (node (lf 123705863938201) (lf 114912455614661) (lf 139104127639781) (lf 3424615))) (node (node (node (lf 11074117765) (lf 102264782405656) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 66526963769431) (lf 1693419988264484952)) (node (node (lf 10805715081) (lf 123157516910646) (lf 10805715081) (lf 10805715081)) (lf 12416491669) (lf 141302345441441) (lf 3285391)) (node (node (lf 6241361941) (lf 131956428636256) (lf 6241361941) (lf 6241361941)) (lf 140200551866551) (lf 136904835916005) (lf 3195205)) (node (lf 55528357404707) (lf 1925327) (lf 9298226494919463764140) (lf 3457393))) (node (node (node (lf 40134925950981) (lf 102265050841116) (lf 40134925950981) (lf 40134925950981)) (lf 130303739125901) (lf 123709622395033) (lf 8523833435)) (node (node (lf 10268876933) (lf 136351925076026) (lf 10268876933) (lf 10268876933)) (lf 855785096552431766) (lf 13134568226422340206628) (lf 3260687)) (node (node (lf 4228112407) (lf 138555109113976) (lf 4228112407) (lf 4228112407)) (lf 811075) (lf 136905372803241) (lf 3293515)) (node (lf 11342749829) (lf 8707854109071898083468) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 95118293049477) (lf 11274838056) (lf 95118293049477) (lf 95118293049477)) (lf 11745452199) (lf 15101305037) (lf 69826438225983)) (node (node (lf 84023517438318590189256710) (lf 123158724870216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 108203214782563847118569510) (lf 3178789)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 1941613) (lf 3277151)) (node (lf 88858040197222780681601030) (lf 62128917192777) (lf 141303419363561) (lf 11275395112)))) (node (node (node (node (lf 10872733828) (lf 16107044871) (lf 10872733828) (lf 10872733828)) (lf 101716705222823) (lf 14832836757) (lf 8121147447)) (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318524526761) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 6789122479188201341064) (lf 16913129596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228309023) (lf 57731273269289) (lf 3195197)) (node (lf 1008894837821505680) (lf 8560226109437932765320) (lf 132507057823949) (lf 3359083))) (node (node (node (lf 1105927) (lf 13892780056) (lf 1105927) (lf 1105927)) (lf 129205167022243) (lf 66526426882073) (lf 141303956054201)) (node (node (lf 14027071633) (lf 136351656640566) (lf 14027071633) (lf 14027071633)) (lf 12349374612) (lf 9445746397715736690848) (lf 3416479)) (node (node (lf 121506572230805) (lf 126459138850916) (lf 121506572230805) (lf 121506572230805)) (lf 140200551833759) (lf 132506789404873) (lf 3227975)) (node (lf 55528357404677) (lf 6241787981) (lf 69826572574823) (lf 3359091))) (node (node (node (lf 40134926082057) (lf 13892812828) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693907596) (lf 6376104027) (lf 1711436586065690716)) (node (node (lf 1286293) (lf 1695811) (lf 1286293) (lf 1286293)) (lf 104465886920854) (lf 129757943210180) (lf 3195157)) (node (lf 10805829787) (lf 55530236715013) (lf 9150634525732254580904) (lf 3244369)) (node (lf 15369347237) (lf 778319) (lf 1974385) (lf 3539325))) (node (node (node (lf 918828891648401540) (lf 11274993704) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 123709890863261) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 12550750362) (lf 130857454854342) (lf 3309863)) (node (lf 2214830097) (lf 1035941177416278150) (lf 59930565189677) (lf 3408225)) (node (lf 127004935774371) (lf 101553310987325458780586000) (lf 141303419314385) (lf 12214919222)))) (node (node (node (node (lf 4630585349) (lf 16912449543) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 52232641372183) (lf 7986798679)) (node (node (lf 5435957257) (lf 138550008840236) (lf 5435957257) (lf 5435957257)) (lf 132503030833321) (lf 53332690051105) (lf 1157564758855909600)) (node (node (lf 7969822190145161576584) (lf 15301640278) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576148527) (lf 66527500738633) (lf 3375425)) (node (lf 3422871587) (lf 647245) (lf 132507057627309) (lf 3211631))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 1417261) (lf 66526426767385) (lf 140754200232120)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 6778806307) (lf 3383707)) (node (node (lf 990879889489084564) (lf 139653278580836) (lf 990879889489084564) (lf 990879889489084564)) (lf 1144019320927797406) (lf 128108608430249) (lf 3424585)) (node (lf 11342749859) (lf 7315628109) (lf 69826438291503) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 68725987057755) (lf 17181941980)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 129757741613220) (lf 3277079)) (node (lf 10671579287) (lf 15369576645) (lf 7315742819) (lf 3473751)) (node (lf 1368103) (lf 1827023) (lf 62129722499121) (lf 3473791))) (node (node (node (lf 647199) (lf 131952670539816) (lf 647199) (lf 647199)) (lf 3288719401) (lf 16980353181) (lf 140754603065534)) (node (node (lf 48929945346057) (lf 1695830) (lf 48929945346057) (lf 48929945346057)) (lf 1024059) (lf 1071984270166769830) (lf 3424553)) (node (lf 53328528744465) (lf 40136939708425) (lf 68727060930605) (lf 3514795)) (node (lf 6715398561535624495238) (lf 132506252353741) (lf 9445818464106941382832) (lf 13422878792)))) (node (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 10994520702001000833058) (lf 103367511432038939215052822) (lf 1693419988264484952)) (node (node (lf 82209907429036952849055752) (lf 109963377180726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1080961229026295952) (lf 106389051217826615441096736) (lf 3195139)) (node (node (lf 12483543195) (lf 16912449622) (lf 12483543195) (lf 12483543195)) (lf 69823216672799) (lf 66528037642281) (lf 3506497)) (node (lf 93469629776035) (lf 876635) (lf 139104127393965) (lf 3342703))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 3020201997) (lf 16711885001) (lf 8523849851)) (node (node (lf 86321931657349) (lf 123157785346106) (lf 86321931657349) (lf 86321931657349)) (lf 11437512780695877238806) (lf 59930162520133) (lf 3326217)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 401441) (lf 136904835899593) (lf 3162443)) (node (lf 15369281699) (lf 15906480325) (lf 132507192090855) (lf 3506553))) (node (node (node (lf 6198790635083801870468) (lf 139648446742556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 68725987057693) (lf 69827243663455)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 16711622825) (lf 61029808136231) (lf 3490073)) (node (lf 14966579351) (lf 15369543813) (lf 16040960235) (lf 3195229)) (node (lf 56628003282983) (lf 62127843418185) (lf 13577312605488242360368) (lf 10201653272))) (node (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 69825498701915) (lf 141304359002361)) (node (node (lf 10330573015638421454856) (lf 15302516836) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 8388976669) (lf 66527500755045) (lf 3195179)) (node (lf 88521357631641) (lf 99135164195684672269221896) (lf 110016824881924623630434348) (lf 3457381)) (node (lf 26940786663433) (lf 8855446076609906966672) (lf 974899) (lf 704519))))) (node (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (lf 10920940892388331929608) (lf 1810581) (lf 8523817079)) (node (node (lf 1433759) (lf 13892943916) (lf 1433759) (lf 1433759)) (lf 62125695639569) (lf 69825364451415) (lf 141304358904033)) (node (node (lf 101715631349909) (lf 16643981391) (lf 101715631349909) (lf 101715631349909)) (lf 4228341791) (lf 62129454243881) (lf 3473719)) (node (lf 123705863938193) (lf 128106595147973) (lf 130307900350637) (lf 3457383))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 53332287348761) (lf 206716307046488)) (node (node (lf 11879456905) (lf 125356540198966) (lf 11879456905) (lf 11879456905)) (lf 12349374612) (lf 9445746397716005191888) (lf 3293443)) (node (node (lf 88521223397525) (lf 136354475212896) (lf 88521223397525) (lf 88521223397525)) (lf 140200551866543) (lf 128108608659657) (lf 3227973)) (node (lf 24741763391493) (lf 15705161932) (lf 1957999) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 10469531676) (lf 22541666230281) (lf 22541666230281)) (lf 130303739076749) (lf 136904298930329) (lf 8523833403)) (node (node (lf 1253525) (lf 138550948364346) (lf 1253525) (lf 1253525)) (lf 104465954168998) (lf 13134550210374361710628) (lf 3293455)) (node (node (lf 6375596055) (lf 139654620758136) (lf 6375596055) (lf 6375596055)) (lf 1613893) (lf 132506789159081) (lf 3342667)) (node (lf 15369314469) (lf 1695823) (lf 140203773485287) (lf 3391869))) (node (node (node (lf 112710479093893) (lf 109962437656616) (lf 112710479093893) (lf 112710479093893)) (lf 16040452267) (lf 16980386013) (lf 14093884496544902529118)) (node (node (lf 84023517546408279781031942) (lf 125357748158536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015911211163) (lf 108203214782563297027211302) (lf 3309861)) (node (lf 6509830175) (lf 98531217785703672605851654) (lf 62129722712165) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 53331750363153) (lf 132507192074417) (lf 11543085063)))) (node (node (node (node (lf 1089541) (lf 16107233392) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 14564237461) (lf 8523800679)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 123160269275294) (lf 141303956250849)) (node (node (lf 7969714099905612644488) (lf 17046683727) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341879) (lf 66528037642341) (lf 3326269)) (node (lf 1008894837821472912) (lf 8560262138234951729288) (lf 132507057823917) (lf 3441003))) (node (node (node (lf 73735) (lf 10201251864) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 66526963769417) (lf 136904835801273)) (node (node (lf 1543675923) (lf 138550679928886) (lf 1543675923) (lf 1543675923)) (lf 1343636) (lf 9445746396616225063072) (lf 3449251)) (node (node (lf 121506840682637) (lf 131956697071716) (lf 121506840682637) (lf 121506840682637)) (lf 1144019321196298414) (lf 132506789404841) (lf 3260743)) (node (lf 10773096719422698307588) (lf 7315529805) (lf 62129856897071) (lf 3391859))) (node (node (node (lf 79790579942186610048679940) (lf 10469687324) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062944631225090188) (lf 8255152219) (lf 141304224653533)) (node (node (lf 1220741) (lf 704579) (lf 1220741) (lf 1220741)) (lf 12416639145) (lf 129757943210148) (lf 3277077)) (node (lf 10805829783) (lf 11953832472922519257092) (lf 9150666052579047833768) (lf 3342673)) (node (lf 125905692565637) (lf 909391) (lf 62129856913489) (lf 3359103))) (node (node (node (lf 253969) (lf 123156577386536) (lf 253969) (lf 253969)) (lf 1450033) (lf 139103322218653) (lf 14093884494345342271550)) (node (node (lf 18143619768341) (lf 138551887888456) (lf 18143619768341) (lf 18143619768341)) (lf 104466155389082) (lf 130857454854310) (lf 3326247)) (node (lf 53328528777233) (lf 126457663250566) (lf 68727060930661) (lf 3440993)) (node (lf 127005875314855) (lf 101553901283135817486237712) (lf 9445818464107210014928) (lf 12482723847)))) (node (node (node (node (lf 2483200005) (lf 16912539772) (lf 2483200005) (lf 2483200005)) (lf 8560118005452542083208) (lf 12618104422856315822150) (lf 7986798647)) (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 53332689952801) (lf 1157563659344281824)) (node (node (lf 7969822190145161560200) (lf 15435874390) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823216705591) (lf 66527500738601) (lf 3408193)) (node (lf 11208532131) (lf 745549) (lf 139104127590605) (lf 3244399))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 15101272265) (lf 136904768684216)) (node (node (lf 15944596496403) (lf 12482895930) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579116744491030) (lf 7181492323) (lf 3178761)) (node (node (lf 990878240020267148) (lf 131956831289446) (lf 990878240020267148) (lf 990878240020267148)) (lf 516145) (lf 136905372803301) (lf 3457353)) (node (lf 125905424130211) (lf 14027432133) (lf 110620845065368920025317422) (lf 3424633))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 53332555816989) (lf 140754468831452)) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297257) (lf 1062977070777794724) (lf 3375385)) (node (lf 12819095707) (lf 13490495621) (lf 7449960547) (lf 3490135)) (node (lf 30239321546787) (lf 1958095) (lf 13577312605488510992464) (lf 3506559))) (node (node (node (lf 647215) (lf 136350717116456) (lf 647215) (lf 647215)) (lf 7583703087) (lf 139103053652125) (lf 140754602934462)) (node (node (lf 10330320810210796666888) (lf 15033172047) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 368669) (lf 130857387475110) (lf 3457321)) (node (lf 6509830169) (lf 44535120453641) (lf 68726792429645) (lf 3539297)) (node (lf 8486285992611741450374) (lf 132506252353737) (lf 9445818463007429755056) (lf 1695751)))) (node (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318601250) (lf 12618104422856248573974) (lf 206716307161192)) (node (node (lf 9731940489) (lf 12214460470) (lf 9731940489) (lf 9731940489)) (lf 3959873587) (lf 12986944728738600517664) (lf 3227907)) (node (node (lf 1286173) (lf 17046683734) (lf 1286173) (lf 1286173)) (lf 96114251522628260181950494) (lf 62129453998121) (lf 3522881)) (node (lf 1351717) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 3375473))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 14564270233) (lf 8389615723)) (node (node (lf 10537345173) (lf 125356808634426) (lf 10537345173) (lf 10537345173)) (lf 11437512784544503480342) (lf 59930162520101) (lf 3162383)) (node (node (lf 6375612447) (lf 136355548954736) (lf 6375612447) (lf 6375612447)) (lf 175926021586976) (lf 136904835899561) (lf 3195211)) (node (lf 11611218085) (lf 13758931085) (lf 140203907735787) (lf 3539321))) (node (node (node (lf 7379382255801213173892) (lf 94569274638376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 12839366271999406604316) (lf 69827243663423)) (node (node (lf 47832446984211) (lf 13422420040) (lf 47832446984211) (lf 47832446984211)) (lf 16711622809) (lf 108203214782563847118798918) (lf 3522841)) (node (lf 14966841503) (lf 1026932878649892996) (lf 15906726059) (lf 3244381)) (node (lf 56628540153895) (lf 62128917192781) (lf 13577312604388730732592) (lf 10469212167))) (node (node (node (lf 1433745) (lf 102266124582956) (lf 1433745) (lf 1433745)) (lf 3288702993) (lf 53332690034719) (lf 141304359002353)) (node (node (lf 10330573015638421438472) (lf 15435874383) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1423205655862673436) (lf 57731273498697) (lf 3522861)) (node (lf 123705863954589) (lf 99135754527523827993837576) (lf 132507057873125) (lf 3539301)) (node (lf 26940786647049) (lf 1810649) (lf 1007715) (lf 1106006))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x252e46282f11125 0x253628784fd126d 0x25344968503125d 0x228c21288a4929b) (w 0x1094219882e929f 0x115c23d849e92a3 0xf7c22d84a292a7 0x384241841892ab)) (q (w 0x78c2d784e092af 0x374213841a92b3 0x714006495b8c32 0x138430182b892bb) (w 0x664006495f83be 0x258e16e863692c3 0x2324aec1b512b9 0x9320bfc18702fe))) (q (q (w 0x1f04380424d85ce 0xa2e03c828b0d7e 0x1f1c380c7c90f69 0x1435586a892cb) (w 0x259e23386508d53 0xe7c34f87b10e81 0x2d41574969800a 0x25b623883a692d7)) (q (w 0xe9a38fc6b30e3d 0x1e9c3be496f8b22 0x14350869e8efb 0x1a743e186c08d3f) (w 0x1c62350c00500f2 0x25ce3db89718f72 0x1c0a4bac5450c65 0x25e638a89778fa2)))) (q (q (q (w 0x18ca4bdc7d10f01 0xb4c319497d85ba 0x26064bb87b292ff 0x260e0e581b90019) (w 0xb644c2c4410c69 0x1f1e3e487c6930f 0x26124bec54512f9 0x734267498985be)) (q (w 0x1ebc302498b8b1e 0x1ecc30f47af8d5a 0x263e38186b5131b 0x1b224c8c45d093d) (w 0x1cc4355c0790d56 0x138430182bc8d93 0x33415749938c2e 0x1afc3e086b6932b))) (q (q (w 0x133a4cbc07900a6 0x179c2f18203033e 0x1eb430245e384de 0x31c15645e78d6a) (w 0x6de0db800c8c0b 0x323d6c42d11c5 0xcfa4ccc1bd03a2 0x77c270499b82ee)) (q (w 0x267e2b28652933b 0x1d4a4d0c597074d 0x26963e989a38f72 0x1f4c382c7b90e09) (w 0x26a623a8658934f 0x127a4d0c5851341 0x16b42ec49ab8902 0x1ad43a88418935b))))) (q (q (q (q (w 0x26be4bd87b28d6b 0x1eda202c40509a9 0xa400649b18f72 0x1e143dc87d29367) (w 0x26de142833e936b 0x1c2a3e7c7d10f9d 0x31c155470b8d66 0x1e163dc87849373)) (q (w 0xaa24ddc9b509c1 0x1f3c3cf49bd839a 0x27062ec8667137f 0x18da4e1c40909a9) (w 0x1dca4e2c2df0882 0x271e38e87738eea 0x19524e4c5250c65 0x16244b649cb88ea))) (q (q (w 0x18c24e6c6530caa 0x56c07449cf8a6e 0x1cfa4e8c2c70596 0x1e41cf86c10f86) (w 0x1c0c3e886d693a7 0x27563e8879e8e07 0x46a4ebc40d0ca9 0x25dc37849d982b2)) (q (w 0x27764cc82ae93b7 0x18ea4efc7cf0ed5 0x18c24f0c2dd0a7e 0xb4c31a49e38a4a) (w 0x279e063841293cb 0x1dea4f4c7f10019 0xfdc257477b8f72 0x27b61aa84cc93d7)))) (q (q (q (w 0x18ea4f7c5030c3d 0x140c31249f18d16 0x27ce1fb83908c4b 0x18ea4fac4fd0c3d) (w 0xb7421e85490d12 0x27de1aa84d28c77 0x1f0c37e49f98a82 0x27ee3f4800c8dfb)) (q (w 0x187a4fec8130019 0x109431049ff8a1e 0x280e2ae83a69403 0x187c4b9c973067d) (w 0x1ed44fa4a058a1e 0x194a356c7790d5a 0x1abc3b74a078b26 0x1352504c4a30d5f))) (q (q (w 0x112431b4a0b86aa 0x11242a48636941b 0x28460da82a8941f 0x6de1aa81b709a5) (w 0x1e843e4c7c90ef1 0x1c0638087789427 0x1de61e883d30721 0x23250ac1eb0595)) (q (w 0x28661318a1782a2 0x92412583c300d5 0x12c427e84c69437 0xe3c1a883fc943b) (w 0x10f431b43fd8722 0x28860df82a8943f 0x19ea511c1970019 0x1ab450e44eb89d6)))))) (q (q (q (q (q (w 0x28964ae82ac8d5b 0x1cba513c6b10f75 0x164c328472f8f32 0x27c622389f09453) (w 0x28ae0df82950435 0x135a516c58b099d 0x28be0e383550b16 0xaa2518c6830c61)) (q (w 0x16642674a338372 0x28de0dc82ae946b 0x133251cc581074d 0xbaa51dc3550b32) (w 0x88c1254a3d8602 0x29060608112947f 0x2902521c67d0c61 0x27543c04a418882))) (q (q (w 0x27563e787c48f03 0x2732522c549143d 0x216c42e88410d02 0x164451c49cd90a2) (w 0x6de2a081b69473 0x1952523c3550825 0x3040874a4988de 0x19aa526c43f1497)) (q (w 0x157c1d34a4f8902 0xc9c194808c94a3 0x2956210862094a7 0x222a52bc1c70559) (w 0x296e4948a5985f2 0x195252ec2f1118d 0x16741d34a5f8cfa 0x1cfc1cf4a618b12)))) (q (q (q (w 0x28d60e18a3494c7 0x175a532c5650cb1 0xc8c1754a678b5a 0x1a345034a698232) (w 0x29b606382ae94d7 0xaea537c42510d9 0x19aa538c613062e 0x19b2539c5fd0c02)) (q (w 0x1382336c66f0bf2 0xcfa337c4b10c1e 0x257a53ac0930122 0x184c18785ad0a0e) (w 0x9b413382e894ef 0x177a53cc55d0b96 0x131253dc28907d6 0x12043364a7d8962))) (q (q (w 0x182c4274a7f8b5a 0x1a6c39e839e9503 0x1cf6303861e8d37 0x187a541c429109d) (w 0x10944274a859502 0x1332543ca810c42 0xa440464a898afe 0x2a361aa83889517)) (q (w 0x215c42983f706de 0x1f8442a850309fa 0x108442884f9109a 0x16342bf83a6951f) (w 0x13ba548c355099a 0x341d381ed0b7a 0x16c1c9835106ae 0x2a444298517107e))))) (q (q (q (q (w 0x13e442687e107ee 0x2074547842110a2 0x7242694a8f885a 0x214c41f8355036e) (w 0x2a3c42b850f0a3a 0x13b20dbc4f90fc2 0x6dc4274a8f8b7a 0x2a463038620836f)) (q (w 0x1882549c5810bdd 0x2a1454381b71502 0x2a062c58650836f 0x21742e0836b09d9) (w 0x21343f08a831522 0x215428d885709f2 0x2a140db88490a12 0x7241ae84d2836f))) (q (q (w 0x2a0e29389f68393 0x1352542c3551091 0x1c42543c84d1342 0x1e418f86c50f32) (w 0x29461e08a50952b 0x8123a8c7d10ea1 0x80a54bc1df0a1a 0xaf254cc50103be)) (q (w 0x188a54dc0310066 0x77c15c4a9d885e 0x10d43134a9f8c2e 0x147c1f283809543) (w 0x2a9621786269547 0x1b62553c227049d 0x1dd436e4aa992e2 0x189c07c87bd0dbb)))) (q (q (q (w 0x2ab60aa811c9557 0xc560ed83150571 0x1a961cf86a50e85 0x142431147438ec2) (w 0x2ac629484ce955f 0x24f2559c11d0269 0x111c31a4ab58c12 0x2ae602680fe956f)) (q (w 0x80a55dc53d0c61 0x1f243794abd83aa 0x1bdc3d386da957f 0x13410480ff1583) (w 0x1d041cf4ac3850a 0x2b1630688b08e83 0x82419f89710de9 0x2b1e345892a92e3))) (q (q (w 0x1bd2564c1cd055d 0x7bc16346f58f72 0x26064c086229597 0x1e43a487c10d7d) (w 0x1ac635886f6959b 0x18c237bca270ded 0x56408e4a278a62 0x2b4606682aa959f)) (q (w 0x137a569c2e11309 0x2b5e1b18ad58962 0x1b7a360c6c100f1 0x1ee436c46b38d66) (w 0x1b7e1b184e28db3 0x2b6606e86190575 0x13520f5c1eb13a1 0x1a824e8c3470aca))))))) (q (q (q (q (q (q (w 0x18e256dc0d901aa 0x3fa56ec5430886 0x28243db4adf816a 0x285a504c3e50c4e) (w 0x285e16582c904d2 0x104a570c3e70701 0x247a571c469086e 0xc0c56c4ae58c16)) (q (w 0x2ba62298a6495cf 0x140454c8abf0989 0x8bc1774abf8962 0x2bae16982c885df) (w 0x1a4a576c1d50599 0x2bbe31b86350a86 0x104a3a3c747073d 0x2bce23a8af18896))) (q (q (w 0x3f24a9c953123d 0x186448f4af58e06 0x41402e4af79162 0x194a00ec0a5003a) (w 0x1d4a082c65514a2 0x1d4439946af8d5e 0x1d4e1bd84170e67 0x1aea528c5c109d9)) (q (w 0x1ee43d146bb8f62 0x2be62ee87b78f6e 0x143c30e4afb8c3a 0x1ec43934afd8c16) (w 0x1f0434c80048e4f 0x2bfe305861c8d33 0x105a580c63d0cd5 0x88c0ce4b0388f6)))) (q (q (q (w 0x2c1e2b0822e960b 0x1332584c7f10119 0x147430f4b0b8a72 0x2c3e1f285de961b) (w 0x2c461eb83d10be9 0x232589c7510f65 0x1fd258ac32b065a 0x2ad258bc7e50a42)) (q (w 0x169c3344ab58c0e 0x17dc1e08a029633 0xf4c27a45f78bea 0x70c26844f587ae) (w 0x16fc2c185f289a3 0x14b42e085f48be7 0x232424088ba9407 0x18344514b1b917a))) (q (q (w 0x181c5624b1d8c16 0x2c7e20a84e2958b 0x12b2362c7990d89 0x1772590c3d507a2) (w 0x163c2684b238b4e 0x1afc3e086e2964b 0x2c9e2d384f68dc7 0x274a371c6e300f1)) (q (w 0xbaa594c489090e 0x14543114b2b8236 0x18963048624965b 0xba24b2c9650c99) (w 0x147439e4b2f844e 0x2c2645c8b089663 0x2cce01c803b0589 0x2cd601c803b0599))))) (q (q (q (q (w 0x1e5259bc7cf0f65 0xe7c2db873f0f86 0xcc4043832e8e7f 0xcc6112819c865f) (w 0x23259cc22305d1 0x188a147c297051e 0x13ac16642978a42 0x2ae0558a1889d7)) (q (w 0x24ba50cc4790cf5 0x81259dc5170a3a 0x1a740024b3d83be 0x2cfe2d3867a8d3b) (w 0x1062362c6c500f1 0x12c42704b4181ba 0x46a5a2c5ad1687 0xdc00e412d825a))) (q (q (w 0x2c1e1338b06803b 0x1242247c3d5091d 0xf5c2e5449187aa 0x7d601d81f48b97) (w 0x7da2e4c3d70b91 0xec0fc41f78076 0x3ae01c80ea83f3 0x17a074c03901d1)) (q (w 0xdc02e405f806e 0x2b763478adc80bb 0x3925a3c3250cf5 0xc407340e58062) (w 0xfb61e483ec81cf 0xd9a1b2c03506c9 0xd41b44367806a 0x13e017804e86d3)))) (q (q (q (w 0x14a028c02f00a1 0xd041a74053805e 0x122e1e6848a869f 0x16da2ddc3cf0b75) (w 0xf241f745b7879e 0x16e61e785b887df 0x38a0f3c03303cd 0xcc0f240e38062)) (q (w 0x7a601981e883cb 0x29f2538c29f14e1 0x16245534a7d89fa 0x256630b8958954f) (w 0x2bfa4fac60913e9 0xbc4cb4aff884a 0x29e61eb8a78932f 0x1cfa504c51b1411))) (q (q (w 0x18644ab473f879e 0x2b0e28f8ac292af 0x17da56dc03115b5 0x17842e545f79622) (w 0x125a4c6710aba 0x1a9c00246a38d46 0x1a9e3618078800b 0x1e235fc6bf00f1)) (q (w 0x1b2c04e40798d8e 0x52e370814a813b 0x156a1cfc745073d 0x1e3c2ad46c38f1a) (w 0x1b0e3e886c28ab7 0x1e1a363c7a70e6d 0x1e9c3d246cb8f4e 0x1cde3ba87388dc3)))))) (q (q (q (q (q (w 0x27239cc7750ead 0x1ee439a409d8eea 0x1bfe39086fe8e6b 0x52a37dc7210df5) (w 0x1f0435f414b8e42 0x1b363e186cc8d7f 0x1c92386c7c30e19 0x1f0c3ae47218f86)) (q (w 0x1d163e187908e4b 0x298a34ec7c30d39 0x1ec439647578f86 0x1b4e3d886d28e5b) (w 0x1a8a375c7b10dd5 0x1d9c39446a38f32 0x163b380048e53 0xe7a03cc76700f1))) (q (q (w 0x1c4c35e439f8ece 0x1bbe38986ee8d7b 0xd92387c7130e1d 0xd0c1b343658686) (w 0xda61a1836886cf 0xd9a1b2c3cb06c9 0xf2c1b443678796 0x1c4e3fd800c86d3)) (q (w 0xdaa1b6c3d306d9 0xf4c1b7436b87a6 0x1d761368b4886df 0x323b3c7f30019) (w 0xb40064775807a 0x1e363fc800c8f0f 0x323c7c7fb074d 0x1f9400647918fea)))) (q (q (q (w 0x1e9640d800c8f33 0x323d3c8070019 0x202c00647b18fc2 0x1f063ff800c8f73) (w 0x323e1c7ed0019 0x205c00647d18fba 0x298e401800c8fc3 0x28225a4c80f0019)) (q (w 0x21344e64a09885e 0x2d2e013806a939b 0x88411187130119 0x2d3e25985e6969b) (w 0xf125a8c32505d1 0x2d4e1a883f108ca 0x2d562148435105d 0x1eb65aa87ad1051))) (q (q (w 0x20c25aac42511e9 0x2d5e4a88913085a 0x2d663e8842d0f81 0x20b25aacb5511f1) (w 0x1a825adc8f90866 0x3aa3b3c7670f1a 0x145c4374b5d82aa 0x184c15c4b5f9242)) (q (w 0x2d8e0d4820896c3 0x1a245b2c52b0c61 0xbcc17b887e96cf 0x2104178884496d3) (w 0xa042ef4b6b96d2 0xf2c364836896db 0x75c0d0820496df 0x2dc637a87a28343))))) (q (q (q (q (w 0x9f42ef4b738bbe 0x76c0eb8ada96eb 0x1342188aa296ef 0x24ec29888ee96f3) (w 0x1a24295863296f7 0x2dfe1ef89d296fb 0x2e0603c879b0b6d 0x22425c1c0c913f9)) (q (w 0x8225c2c88712de 0x3fa5c3c04d0a3e 0x274a5c4c04702ea 0x13ba5c5c47d090a) (w 0x12c42714b8d8a62 0x185c0ef8501171f 0x1a9c39683669723 0x183c2d686689727))) (q (q (w 0x2e5e2988636972b 0x1d5a527c611149d 0x269420b4b998b56 0x172a5cec6671737) (w 0x172e27684f304d6 0xaa25cfca4f1145 0x191c5ca4ba185a6 0x2e9616986369747)) (q (w 0x293a5d3c525099d 0x1dcc3d44ba98c8e 0x2eb60cb81f69757 0x1b5a5d7c7c90989) (w 0x1dcc24f4bb18ea2 0x2ed645083a69767 0x2ede0bb816910a1 0xb1c165815b01d1)))) (q (q (q (w 0x3ea5dcc1d502b7 0xab416580b501a2 0x824103819f03aa 0x2eee0d484c481f7) (w 0x2ef63238309149d 0x2efe37d86b301f5 0x2f061f7869b0e91 0x2f0e18883130d4d)) (q (w 0x2f1638a87cf0cd9 0xd845e3c5a709d9 0x2f2e1ec838c9793 0xb325e6c4f71201) (w 0x2f460ea8bcf81a2 0x17625e9c5850cb1 0x7542774bd5937e 0x184448d4bd78406))) (q (q (w 0x2f6e01281d297b3 0x270628385ad1381 0x17621a9c3531615 0x19b25eec5ab0ace) (w 0x13125efc5dd092e 0x199a5f0c5670966 0x1f825f1c5ad0c1e 0x2e8444a81cb0372)) (q (w 0x2e5e2218b9697cb 0x2e8a5d5cbab0bb9 0x15c43a04be78612 0x2fae0e582a697d3) (w 0x19625f6c1d5164d 0x169c2774bef8b32 0x2fce43583a697e3 0x19a25fac1590921)))))))) (q (q (q (q (q (q (q (w 0x191c18c8bf78b62 0x17641ef8b988633 0xfac04e4b998bbe 0x199a5fcc047050e) (w 0x19aa5fdc3cf079a 0x2fe25fec13d027e 0x5cc19f4bf982ea 0x1a344814bff8506)) (q (w 0xf342504c0191ee 0x25cc3134c038792 0x16ea4b9c51d050a 0xf3c2ee4c058f36) (w 0x19fc4924c078792 0x1a344954c098d02 0x3f2605cc091286 0x812606c031005e))) (q (q (w 0x3243e84c0f809a 0x80c00982069823 0x2e641f586c08027 0x67c1014b998bbe) (w 0x30560b784a29827 0x305e023817301fd 0x27a260cc6450cd5 0x68c2624c1b8192)) (q (w 0xc7418d86c08347 0x307e1808674983b 0x25be49788fd12dd 0x165c610c905074d) (w 0x16746104c238b16 0x9ec1044c258b26 0x25be611896e984f 0xfb2614c90d074d)))) (q (q (q (w 0x67c1044acd959a 0x30b60f482069857 0x64e1048193040d 0x30be02081ab0411) (w 0x30c615c8b770575 0x2fca619c7510835 0x20144e94c358b22 0x68a469c8fb11a6)) (q (w 0xf3c2eb41a3896a 0x2a6c3f54c378792 0xf241e6849a9873 0x30f60de89fa9877) (w 0x117a61fc1d1039a 0x16ac33447438e86 0x310e04b80fe9883 0x19ea622c39f0f25))) (q (q (w 0x7c42774c478b8e 0x274a625c52d1893 0x2fde3ab8c1d17ee 0x274a15ac2b5040d) (w 0x1a7a626c7df108e 0xb1a627c741096a 0x16fc3394c5183aa 0xc5614f831498a7)) (q (w 0x80a62ac4b30985 0x19aa62bc25d04ae 0xa8c2f34c59966e 0x31762598bba98b7) (w 0xc5c54f89a71745 0x269c56c4ba3853e 0x2ea618b829f1752 0xab22abc5570bcd))))) (q (q (q (q (w 0x3243e14c5f85a6 0x3243dc4c619086 0x74461e4c6390aa 0x319639c8708987b) (w 0x1a3c1fb8443095d 0x31a613581f498cf 0x802635c5791775 0xb2c62f81d5033e)) (q (w 0x3f407f80d1016a 0x2f24333420185a6 0x18443a887cf082e 0x184424086669793) (w 0xaac0dc8c1a98db 0x6e44f44c1b9742 0x77c1034c6f8396 0x105c399838098e3))) (q (q (w 0x199c4df85d68e67 0x1e2439c841698e7 0x185c0ef84e318eb 0x2a7c632841698ef) (w 0x185c2868c770c06 0x1c2439c841898cb 0x31de0d48abe8e13 0x1ae61a787210d71)) (q (w 0x31e615082a30d39 0x6a413e8573157d 0x36c06b86a098f7 0x31f6116819c81b7) (w 0x317263fc2d10595 0x18043344c5d8ada 0x10405c80fe9903 0x77436483648173)))) (q (q (q (w 0x1d02364c4e109be 0x32161b28c838e5a 0xcfc27086cb0e35 0x321e30781df061e) (w 0x18c4295854306d9 0xa64545436d8d1e 0x2a2e0cd822e8533 0x2a2a644cb390fc1)) (q (w 0x1cac1b24a8b84ca 0x19d2646c69d1917 0x2882647c26904d6 0x1b8438d4c9185ba) (w 0x258e2a489629927 0x194a516c53b1459 0x22e44d04c958b16 0x32661428b86992f))) (q (q (w 0x18d2363c6c70ee1 0xb4c1554c9b8cfa 0x327e1698898993b 0x2b061048ac101f9) (w 0x1952650c519009a 0x2ada651c4670d16 0x1ce43c44ab785be 0xa142d68c86994b)) (q (w 0x25e419f4c878a0e 0xd8c6324979953e 0x329e3e78a4e98cb 0x25b2654c16b01f1) (w 0xb3c0f5496d9172 0x32b64ac8ada9957 0x22d2657c43d0c61 0x2ec407c4cb1887a)))))) (q (q (q (q (q (w 0x19942504bb18832 0x1c643b785dd067e 0x3fc36d86d90dc2 0xa1402683e50a3e) (w 0x28e43294cb382ee 0x16244b64cb59172 0x22fa4b6c6530caa 0x10c46594c97992e)) (q (w 0x32de1b188ba9967 0x18d265cc4390c69 0x54c2484cbb8886 0x1dfc37d8b86997b) (w 0x33062c483a6997f 0x327a661c3631865 0x331e19f8cc5861e 0x1722664c27918ed))) (q (q (w 0x65c157426d84da 0x330666086529997 0x21fa666c4411049 0x67c1544ccf92da) (w 0x137a669c4c519a3 0x1e0426f4c7598ea 0x335e4c3882499ab 0x1eac35986fb0401)) (q (w 0xf94218804d0bbe 0x2e8266cc177050a 0x1f242628cdb833e 0x1c5a66fc7a119bb) (w 0x19d4180899b19ba 0x17642d385ad1192 0x22fc46084b119be 0x336445a853d0a62)))) (q (q (q (w 0x335c1428ca3117a 0x209466c8cb099af 0x335c318863305b2 0xb664cf8ca3117a) (w 0x13e428f8cb10c61 0x10f451342d985b2 0x32644c4882499af 0xf942ef87ab0df6)) (q (w 0x31ec4608cd7116a 0x21fc14285130352 0x25b43298565192e 0xb6444c8ca3117a) (w 0x25b60a9848e85b3 0x177264bc5730bb1 0x32ba66cc3e50a3e 0x337616c88630a92))) (q (q (w 0x1284670c9c7067d 0x19cc33a84790602 0x339666a85dc99c7 0x123a673c5330c65) (w 0x33a6339867502be 0x33ae16c8ad310c5 0x1dc4370899f0bbd 0x232433984790942)) (q (w 0x14141f285a70b5a 0x337445a8ce71182 0x218c16e86350842 0x33ac412817705b2) (w 0x9b24cfcca3117a 0x19cc33b86510aba 0x196c58d426d9192 0x128c23c845304da))))) (q (q (q (q (w 0x17743d487730942 0x33ac4128177133e 0xf942e686350842 0x23042828ca3117a) (w 0xb6443182dd19ce 0x105a136ccdd116a 0x267e3b582d98ea2 0x9b61368281199d)) (q (w 0x9b61368cb51185 0x32ba65ac97b09bd 0x109c20c4cdd8a86 0x26ec53f4ceb81ba) (w 0x16b4308830f03be 0xcfc24c85dc9377 0x1f643ea871f0dc2 0x138224cc5ad14fe))) (q (q (w 0x33b63658c5198a2 0x33be2d684b10c22 0x31425bfc3eb16fd 0x2dfc2ee879f12f6) (w 0x1f5463686430c8a 0xc04189831119de 0xa144dd88990932 0x230443184b10b5a)) (q (w 0x14f42988549117e 0x22ec3088423116a 0x22f43f788b3116e 0x199a24cc4f91192) (w 0x126431b49bb8c8a 0x1a2433e88c30842 0x2e6a24ccca304da 0x22ec58d8a7f06c6)))) (q (q (q (w 0x218a5cdc8c9117a 0x14fc38586cb14ee 0x2e5445f87d90faa 0x314618785ff0962) (w 0x328c24c8b9b1169 0x2324460830f0c26 0x9b434488c30cfa 0x2a7c3008b9499df)) (q (w 0x1e2c3c2870b0fa6 0x152443181df09c2 0x23042d68c5119de 0x1a2431b84f91186) (w 0x19f4464830f0c26 0x2c6c3364c5184da 0x33c6464830f19df 0x5c408880bf1089))) (q (q (w 0x266c19f882502c2 0x15c44e941118e3e 0x177c0b3817919e7 0x4443bb87ab0942) (w 0x197432282bb01a2 0x1fbc45988b70c02 0x16c4142830f0c26 0xda455141118b56)) (q (w 0x2a8e3a0804b0e5a 0x1eac2ef857117ee 0x2fde1f286130e76 0x211467ac0bf0555) (w 0x266c19f882502e2 0x121423e8bf70e3e 0x22dc088866b149e 0xc3c30987ef1166))))))) (q (q (q (q (q (q (w 0x4462d5828507ca 0x5e45c58c1913a5 0x177c19f857102ce 0x1c1c4bb86e10e2a) (w 0x33c42d885ab0222 0x184c3f788b3116e 0xf9445f88c9061e 0x44614288bd116a)) (q (w 0x15cc360870d05fd 0x59c0b881790b62 0x1b8419f85dd0bbe 0x4443ec87d50e3e) (w 0x22d443183e5050a 0x14942988533117e 0x22dc1878c5109b2 0x230c45e86490fde))) (q (q (w 0x18dc27c84991192 0x9b433e8ca30d12 0x177c2b982fe8223 0x14c438688b507ca) (w 0x16b42d888c10d82 0x1c3627c87ef116e 0x17642b98c1b10fd 0x5c40bc88450e1a)) (q (w 0x1c7c370833f02ce 0xa1427c87d90faa 0x2fde67788c88e1b 0x2e2c5b7834906f5) (w 0x30408b4b6f8902 0x130a60cc381007e 0x274c2b28c1b8692 0x293c2ff86450cb2)))) (q (q (q (w 0x126c2298c1906d2 0x1f2439a877316de 0x22cc3d087a30f52 0x230c1f2867d1192) (w 0x20940b0826d0d12 0x1cb40b8884502ee 0x1fbc45b81790d4e 0x314665188bd02ce)) (q (w 0x274c3228a4f1175 0x22cc62885df0ae2 0xf942d5828509f2 0x16b44608531116a) (w 0x2fdc2d887ef02f2 0x44444c86490e1a 0x1a2446184990c6e 0x59c136867d1192))) (q (q (w 0x314645b8ca3117a 0x2dba677c64513a5 0x113424084851546 0x177c25184a10ae2) (w 0x1c7439a86e10ee6 0x314419f87190e36 0x230429888b507ca 0x2fdc2d685b10b56)) (q (w 0x1fbc45988b70e1a 0x126446488bd0c92 0x19f4651863709f2 0x230c14281111132) (w 0x2e6a386c26d0d12 0x2a8e46088b50c1e 0x1c3445f85250a7a 0x18dc24c88c91186))))) (q (q (q (q (w 0x9b433e8ca30d12 0x299c50984c28e1b 0xf9425885710692 0x19b43218b8a9427) (w 0x2a8a5cdc5ad172a 0x1c3443185330a92 0x18dc24c88c91186 0x9b433e8ca30d12)) (q (w 0x128419d85dc8e1b 0x1f5c3ea87730dc2 0xa245d584a09547 0x32dc6724bab82f2) (w 0x22fc29f8863050a 0x2eac2ff89d31426 0x2a8c33386430c8a 0x13e43f788b3116e))) (q (q (w 0x16b41f283110626 0x230c45e8b1b0c1e 0x328c34486370932 0x9b433e88c90e1a) (w 0x1b0c0d1821c9427 0x1bf42598c5d0ace 0x2dbe1f286c116de 0x2dbc0258cdb0411)) (q (w 0x1e8c37d87c90e6a 0x33643cf87ab0f42 0x22cc45b86610cca 0xa1418883130fde) (w 0x274c2b88c1a8cc3 0x31b42ff86430c8a 0x20944228c1906d2 0x12840b0817702e2)))) (q (q (q (w 0x1f2439a87730e5a 0x1e843d187a91786 0x22dc66c8aa31756 0xc4418987ef1166) (w 0x38a5b7c28507ca 0x38e3d784190166 0x344103803f0229 0x38c25a841903d2)) (q (w 0x20944228c1906d2 0x12840b0817702e2 0x1d4437d87350ee6 0x1e7c3d587a30f52) (w 0xa141f283110626 0x19845b786630cbe 0x14cc43181111132 0x284c4608525117e))) (q (q (w 0x230c24c863709f2 0x1cb465188bd0d12 0x22dc5e186eb0da6 0x19f446487ef0e1a) (w 0x34408a40e384da 0x1340b08419104a 0xe0c2508369007e 0x1d4439b877306f6)) (q (w 0x7a410186f10df2 0x1cb425a84bd097e 0xce438643698dd6 0xdd458188ba897b) (w 0x1bec66d84c70412 0x12843b587770ea2 0x15c44e98369097a 0x22cc3e480e30bbe)))))) (q (q (q (q (q (w 0xa141f283110626 0x19845b786630b56 0x14cc43181111132 0x284c4608525117e) (w 0x230c24c863709f2 0x2f0c65188bd0d12 0x23243f7870d116e 0x177a071c26d0cfa)) (q (w 0x1db43d0849b15d2 0x198414283e501c6 0x14cc43181111132 0x284c4608525117e) (w 0x126431b84f90e1a 0x1a244618ca3117a 0x38e136867d1192 0x8241c184c10bbd))) (q (q (w 0x1dc437d87350dc2 0x12c25087770ede 0xa1433080e302f2 0x149429988bf10c6) (w 0x22f41f28a131182 0x13e424c88c91186 0x19f465186890c6e 0x1c34088889904da)) (q (w 0xda61f58baa81c7 0x190c3228cf319a5 0x2a8c3d086670f92 0x1fbc45988b70bba) (w 0x19f446483110626 0x1a244618369050a 0x12f665188bd04da 0x19143338ced0fa9)))) (q (q (q (w 0x159c4e044bf8c1e 0x12f425f8b7f0c86 0x22f43f788b3116e 0x44444c84f90932) (w 0x1c3418883130602 0x16b429e88bf0962 0x232429888c10c1e 0x22d42a48863050a)) (q (w 0x19f4651863701c6 0x12f613686891186 0x1e7c6728bdd16fd 0x1b24396897b06ca) (w 0x12c418883131786 0x12fe142860f0b5a 0x337c396856717d1 0xfac67285dd06ca))) (q (q (w 0x12f4240847d097e 0x12c42d6860f050a 0x152445f88c110c6 0x38c45a853d0a62) (w 0x13e408888990e1a 0x1fbc45988b70c6e 0x19f446488c3117a 0x38e651826d0d12)) (q (w 0x4461888277067d 0x21fa25ec1c3174d 0x175c140856509a2 0x19f458d44bf8bba) (w 0x22fa268c26d1946 0x7bc0e188c10cde 0x86610c821b03aa 0x22ec4e9864518d9))))) (q (q (q (q (w 0xecc25f88bf0ace 0x22cc45b8383068e 0xa1443185d70fde 0x86401f8cb10bba) (w 0xa0444c886310fe 0xc3c189826f050a 0x25ec1b4866d0bba 0x1dbc39a876b0f9e)) (q (w 0x1c7c08887710dc2 0xae210cc4a10eee 0x2264309830f14e6 0x226210dc1d503de) (w 0xcfc0cf830f1742 0x86c43182850406 0x16b446084ef03aa 0x1c7c37d82190b4e))) (q (q (w 0x1dac3bb89770f9e 0x190c67742198942 0x12fe1f28cb086d3 0x5dc66642198432) (w 0x22f426882190cc3 0x1a2433e88c91186 0x38c31484991946 0x71c5d3421984da)) (q (w 0x1f5437085db0aca 0xc442d882770cda 0xdac27944d1917e 0x1dac4bb87cf0436) (w 0x134436081790942 0x2c6c3f887ef116e 0x232445988b70eae 0x230445e83e506e2)))) (q (q (q (w 0x2e9c0e1887e89a3 0x12f22b4c5650ad2 0x31b445d44bd8b32 0xa042ed879f0f9e) (w 0x16ac2b484bd10fe 0x230443184d10c86 0x1444282851f117e 0x232446188bd07ca)) (q (w 0x126465186890cfa 0x86413680e30c52 0x230225ec0e31962 0x1f3c63685ad1792) (w 0x1282268c47d0c8a 0x134445d45698cc2 0x11f425f85690ed6 0x19f446488c3117a))) (q (q (w 0x18a424c8ca30d12 0x13ca268c26d01c6 0x147c46088630436 0x10f445a836b0a0a) (w 0x1fc43b589770f9e 0x1a2433e88c91186 0x86413680e30c52 0xf7c07184990ad2)) (q (w 0x22f413686891186 0x328c33e8b1b1946 0x174419f421b84da 0x1ddc3e7871f0cda) (w 0x12fc25045698ed6 0xc4c24281670ad2 0x864268821b097a 0x328c45e849901c6))))))))) (q (q (q (q (q (q (q (q (w 0x19f446486891186 0x271c25040e384da 0x8660bb8427198e 0x86410dc2df1049) (w 0x327a10cc87f0502 0xe4401f80fd01ba 0x1b643b984a107b2 0x209421387190e3a)) (q (w 0x22f44128177198e 0x12f616e88628933 0x230c24c84bf850a 0x2dfc1da849a8933) (w 0x16ac32289d31732 0x293c0b381790b62 0x1e8c3e9833f0cda 0x1262268c7190ede))) (q (q (w 0x18b4315868905be 0x22ec6518b1b01c6 0x1266136867d1192 0x22f421389c51049) (w 0x9b4071862b1946 0x13444d184168ad3 0x22f43f788b3116e 0x184434488c31946)) (q (w 0x3314136867d1192 0x15a41b088c901c6 0x9b433e8b1b0932 0x12fc45a88bb1946) (w 0x38c13686891186 0x2e542ff84de8933 0x2c6c51d8218897f 0x328c45e85cf1176)))) (q (q (q (w 0x38c315867d1192 0x126428988bf116a 0x86613686891186 0x38c58d8cc50cd9) (w 0x328c136867d1192 0x19f466388c88933 0x86a2b4c26d01c6 0x1f6438f856902ee)) (q (w 0x38c65188bd0932 0x9b434488c3050a 0x86607184bd0432 0x126633689bf19b1) (w 0x13444d18ceb0435 0x1fbc45988b7061e 0x218c28f82850c22 0x22ec58d842305ba))) (q (q (w 0x86464f88bd1192 0x1a2433e88c301c6 0x1282071cca304da 0x329420e421987ca) (w 0x9b62e084f68437 0x196225ec19f055d 0xb322b4c6550bd6 0x259430e45cf83e2)) (q (w 0x28322e8c5fb0bfe 0x16b456b45db85be 0x13ec5a246298c22 0x183c2d68ad48cc3) (w 0xd8c1c0466389f6 0x67c64c466f8a0a 0x1c360ea84e48da7 0x8ca3b6c43d12c5))))) (q (q (q (q (w 0x19412882490abe 0x16ac4e941c18382 0xc4c4e942338b62 0x17fc32647af8622) (w 0x14fc31947f18986 0xb5c4ba48b385ae 0x25961b1841a92c7 0x25d6241847b13a5)) (q (w 0x18da4e0c99f0935 0x114c20949c78a4a 0x18da509c347141b 0x1a1455b4a3b8a7e) (w 0x2b56341897c9547 0x104a56bc6830c65 0x1a0c66e4b458182 0x28c62a18a3096df))) (q (q (w 0x2e665ca85ad17a9 0x21125d5cc790579 0xad407e4bc985f6 0xafa15ac6b30df6) (w 0x19a24edc20713b6 0x269c15f4bd597aa 0x19ac4ef849e934f 0x2fde35987d897d3)) (q (w 0x30660bb8a4f01fa 0x29405385f718cd 0xe241c8802100ba 0x86221868f07ee) (w 0x269e0ef89a71729 0x21fa60dcc790d81 0x314617c82af18de 0x231c62880cd1791)))) (q (q (q (w 0x14ac52840e381c6 0xaf430184e29793 0x1d643aa870b0d96 0x10ac1b1841b0c2e) (w 0x1a82628c61701ba 0x1e7a350c1db03ae 0x26bc27246b58d6a 0x31be380862298cf)) (q (w 0x105a64fc60115b1 0x142c30f4ca586c6 0x2442504cb18c12 0x57c33a4091812a) (w 0x294265bc5c10ce6 0x2542ef4cc58a46 0x71c5164cc78126 0x82e105838c945b))) (q (q (w 0x333623b85910cb1 0x1332669c5231315 0x14bc5284cdb8a46 0x95c12984e099bf) (w 0x33b637586a699cb 0x44a677c67f0ca1 0x13ba678c117029e 0x1c042624cf38b82)) (q (w 0x1a64391834e99ef 0x33e637b86228e47 0x4942514cfb8406 0x22e451c4cfd8242) (w 0x313e2598c4e99ff 0x188a680c3e50935 0x340e2fe860319ee 0xaa24f5c43713d5)))))) (q (q (q (q (q (w 0x10c407f4d05837a 0x242451c4d07809a 0x268648489a09473 0x181c548830f18b1) (w 0x31d42ff8b9c98b3 0xd8c30884230902 0x31d62998636973b 0x1334684c02b0019)) (q (w 0x13b40f8855d174e 0x342e29284f30b96 0x85a686c84d074d 0x13da109c213014e) (w 0x10fc2094d0f8b7a 0x5540744d118182 0x344e0bb8d0682ab 0x174e5bf85d30d85))) (q (q (w 0x1b0e25884fb09c1 0x34561eb83d50ce5 0x19aa330c60f0cc1 0x184c60e86c1090a) (w 0x345e33e8632983b 0x223a68cc55f045d 0x19f444b4d1b8502 0x1d241f74d1d912a)) (q (w 0x24a434489248e93 0x6d40e28b489a3f 0xaac0da8c609a43 0x2c1c33d4d238552) (w 0x6d40e287a49a4b 0x34a60e287d09a4f 0x183c18885b50cd1 0x1e063c085d89a57)))) (q (q (q (w 0x1e863d085ff175d 0x32207c40f09a5 0xec1654baf819e 0x33542eb4d2d8072) (w 0x34be06787d099ab 0xd8c06e821b09bd 0x7143f0421b8c2e 0x1dbc24e4d31836a)) (q (w 0x34d619286749a67 0x34de42980c90f4d 0x25a269cc481082d 0x1b7a69dc349069a) (w 0x107236fc4ff0962 0xf9c2504d3d8d5e 0xf9c0bc84a29a7f 0x2e3e27f8b8e9a83))) (q (q (w 0x2e726a1c0cf0559 0x85a6a2c5050b5a 0xdaa02fc21300be 0x2c9c2eb4213807a) (w 0xdae2298658842f 0x2c9e240847d1909 0xcfa642c199045d 0x17542e94d478e32)) (q (w 0x175648883a68ba7 0x31460ef850d18a1 0x32a2554caa901f1 0x194a654c0dd084e) (w 0x89c1764d498b12 0x35362a286389a97 0x353e06181c50559 0x281a6a8c6fb0405))))) (q (q (q (q (w 0x10460d4a078d12 0xa141014c1b808e 0x66c0fb4d538a0e 0x231607188c49aab) (w 0x2d2a1b7c03d06dd 0x24241d34b4b877e 0x356645c83a69aaf 0x308a6adc887074d)) (q (w 0x16246124c238b0a 0x304605f8c10984b 0x2e1266dc58b19b5 0x16341a94b85984a) (w 0xdb601e836c86a7 0x2802010c5430041 0x183430f4d5d8c16 0x18a627d86289abf))) (q (q (w 0x285a0f5c00b03d5 0x212c6264a179a5a 0x70600481c0989b 0x2c9a391c3410e45) (w 0x1de41fe4b27879a 0x2e2e1e68b8a87fb 0x2ca23b3c7870ecd 0xc406d4787879a)) (q (w 0x257e30b895e81b7 0x1a82594c61919d5 0x186420c46a18066 0x25d61e6897499d7) (w 0x8ca5bfc3c916fd 0x184469c4233879e 0x86e215821a9ac3 0x306a69dc3411a75)))) (q (q (q (w 0xf242e94c1b805e 0x134624084d08ba7 0x358e01d803d09e1 0x2c9a655c00b1955) (w 0x16f42b14b278686 0x30a26b2c2270b06 0x2fc22c1c5950b06 0x1c0c15f459583aa)) (q (w 0x14645b1470381fa 0x2c160d98b0496c7 0x1f4c5f8ca73153d 0x138c3c587850e16) (w 0x12c430981df0a02 0x359e18086768f17 0x1f826b4c59b09a9 0x1b8c0bd4d6b832e))) (q (q (w 0x12c46378bba82f7 0x16342bf8c288dc7 0x35be2a18a1e9adb 0x5c4240842317d1) (w 0xc3c4534d7188ba 0x10cc5484d73926a 0x35de0e587c29aeb 0x16045da4d798372)) (q (w 0xba26bdc653199a 0x6643e14d7d8abe 0x36062bf84ce9aff 0x1e6a6c1c1d1055d) (w 0x11c07e4d8580f2 0x8b41764d8782ea 0x362e0e689949b13 0x2bc26c6c0cd0269))))))) (q (q (q (q (q (q (w 0x7143e14b0b9616 0x35e443e47c3836a 0xede1db84129af3 0x26c426285fb1619) (w 0x2e1a6c7c51d0ef6 0x364628e8aa10dee 0x2d826c9c4711769 0x2840364b61862e)) (q (w 0x21ea6cac135026e 0x2b826cbc8751a8a 0xa142dc4ae18096 0x1e434e879b0026) (w 0x19526ccc3cf0d82 0x19f46cdc6530782 0x339e16e8ce69b3b 0x23aa6cfc56f0991))) (q (q (w 0x239a6d0c92f0a32 0x36866d085130a3e 0x21c443a84fb10e5 0x140428989369b47) (w 0x24b4283892e9b4b 0x22926d1cda31b4a 0x365c4394b9f973e 0x365e437886710da)) (q (w 0x26522cdc59b074d 0x161c2cd4da58372 0x369e11182ec8b37 0x17346d0851110e1) (w 0x36ae31e8a4e9b53 0x36b65c383e516e5 0x36be43782851249 0x43c08b82c316b9)))) (q (q (q (w 0x2ac131808d014e 0x14c41b740a782ae 0x29f2161c3930716 0x2c126d8c61f0e02) (w 0x2f7c19f4b0583da 0x13da5efc7190f46 0x17ec15c4db3870e 0x17f415b4db58c06)) (q (w 0x2afc41142b7857e 0x17f60b08138857f 0x28426dbc14501f1 0x1a142474db985ba) (w 0x36f633e89ca9b77 0xf54488867d0ce5 0x1a2c5244dbf87ae 0x17642e985d69b83))) (q (q (w 0xf4c1eb84f68ba7 0x37164d8861e9b87 0x23d26e3c2f51171 0x26546864dc981ba) (w 0xe941d082fb1b97 0x373e68a89109b9b 0x37461218dcd1219 0x374e09c80c90e25)) (q (w 0x13b26eac42d11e9 0x13b26ebc3d707a6 0x35415e4dd98a56 0xd8c47a4ddb8546) (w 0xabc06787129bbb 0xe8417e8dca9bbf 0x14e44fb4dcb874a 0xf541eb867a9bc3))))) (q (q (q (q (w 0x8bc0cc8dca9bc7 0xe944868dd1110e 0x33408d4dd18116 0x25944704de58112) (w 0x23d41c680dd085a 0xcd433f8b110422 0x22844168de505d6 0xaa415782cf05b6)) (q (w 0x1d443e484c3068e 0x13f430f87b30f6a 0xf4c04580890c12 0x8461e884b10aca) (w 0x8461088db91211 0x1d4447a80dd12c9 0x228441687b3086a 0xaa416782db0c3e))) (q (q (w 0x151447089090c12 0x84610884f90a8e 0x844480852f09e9 0x1f243da8cb08423) (w 0x364a4b2c86b14fa 0x242432a8ba11992 0x17ac6e1890112ca 0x21ac0d48565074a)) (q (w 0x370e14d8b1092cb 0x20453e89090d12 0x32c44844de58116 0xf5c14d85f50d12) (w 0x21ac045808107a2 0x24046f287c90f6a 0x21ac0d4896509ea 0x2a2c0cc85650422)))) (q (q (q (w 0x2e144b78231045e 0x22c1d28dd1184a 0x19fc19a4211920a 0xaa409682cf0caa) (w 0x8c60458089055e 0xbb411881c50e25 0x13f46d8496585d2 0x8c40da89649b63)) (q (w 0x22e2118c2ed05d2 0x19fc68a496585e2 0x84411889649ba3 0xbe44434231920a) (w 0x8c46f2c90d12cb 0x37444884231910e 0x37a602d87789bcf 0x2652118c23110d5))) (q (q (w 0x46c1764deb837e 0x8446e380891bd6 0x24141188c250b06 0x10a447a421190d6) (w 0x371e16e82a88463 0x345648886831a29 0x129c59084690315 0xf543478ab70872)) (q (w 0x37b6044808107a2 0x260e3fd89831741 0x260c450830f0f15 0xd8c6f688f90902) (w 0x1723c5cd1511ea 0x10f41c4877906ae 0x176c1e9808107a2 0x7ec3c588e10a86)))))) (q (q (q (q (q (w 0x176c6ec89008bb7 0x84448283d307ae 0x22c0408dc28bb7 0xe842d2868903f6) (w 0x221a3bcc4bb074a 0x221c13c88a118ee 0xb323c5c52b1202 0x4040744d1583ee)) (q (w 0xa40e981970596 0x7ec0448ba10556 0x1e2c16986350976 0x176c2d286890ef2) (w 0x24141d283a10976 0x35b2080c2110aca 0x23f44b7858f12ca 0x40648283a50202))) (q (q (w 0x24142c78c231bc9 0x13d437d8abc8bb7 0x36c430f89010f7e 0x2c4433f89110c0e) (w 0x169414d81a904f2 0x2041d283a1110e 0x145c0fd85650116 0x67c4ca429b91fa)) (q (w 0x1e2e6eb89008ef3 0x1f243c5877914f9 0x187c17d87b51a1a 0x15941d283a10c0e) (w 0x30942c188fd0a2e 0x40448485db0536 0x37323c5c9050422 0x2af63048db1033e)))) (q (q (q (w 0x244455e8a511201 0xa6c61285830f16 0x23f42b2890507a6 0x40448482110bb6) (w 0x176e23384a68537 0x13da3c5cb550c39 0x181c6f34abd83aa 0x1bec55e82029623)) (q (w 0x187c6d887bf1202 0x8d413c85a51622 0xf4c1d283a107ae 0x242447e84f90aca) (w 0x6e40e587128b4b 0x23d26e1cdcd157b 0x370c2c14dcd8c16 0x16926ecc905184a))) (q (q (w 0x23f46ec88870352 0xa6c0808211120a 0x221c6e5890c8203 0x4042c78c230996) (w 0x188a080c9050536 0xa7c5b042119b9a 0x132e1688cf48537 0xbe44438abd1329)) (q (w 0xe941d082fb1a1a 0x2d860ef82b68b4b 0x2d326e5c1790d55 0x1c4a6ecc24b0192) (w 0xba26f2c0c91466 0xabc1688335190a 0x2241d280bf19ea 0x6641574c858116))))) (q (q (q (q (w 0xba4175822f025a 0x33d60458089074a 0x23d26f3c2d11371 0x26a26f6c49f0902) (w 0x5c46f7cd0d0202 0x1e2c3de8773093e 0xe844828b1109f2 0x23d42408b55074a)) (q (w 0x4041b5478b91f2 0x24146e889110f16 0x19fc329436b921a 0x24242d2836a8f17) (w 0x2414346896686d7 0x1694486836b0202 0xbdc6428d0c86d7 0x259e1d283a1110e))) (q (q (w 0xcfc1878de71141 0x1c7c6f788f902e2 0xe845aa8a910f7e 0x1a34488826f074a) (w 0xf5c2f885ef0cfe 0x2c46080890507a2 0x244432c84531bd9 0x5dc4848b5b0cfe)) (q (w 0x17bc34688f9105a 0xf5c1e88101120a 0x20b46ba87bd0ee6 0x1a3447c89111622) (w 0xf441eb85ef0cfe 0x24241b58101120a 0x2c4616882aa86d7 0xab25adc36311c1)))) (q (q (q (w 0x370c4864c8585a2 0xdac486896506d6 0x34140e8871286d7 0x329e653871492cb) (w 0x40448286890ca5 0x37946864d0586d6 0xe941d082fb0556 0xaa26e1c2f9110e)) (q (w 0x34144864dd1957a 0xbe44864d059b86 0x314416988a09b87 0x21ac48088e111ea) (w 0x17bc2a2852b0a86 0x40448283d107ae 0x266a6f2cd0506d6 0xb4c450830f194e))) (q (q (w 0x243431e868f11f2 0x9bc34189110d12 0x34146f2862b0be2 0x24141e883d706d6) (w 0x20b2080c8f50202 0xdac682810105be 0xdae2928dd68203 0x2c82482cc930bb9)) (q (w 0x66c0fa4b218872 0x329e05f82a69927 0x2b0a682c19702b5 0xaa4155819f016a) (w 0x40421581611587 0x379465d88e09bcb 0x23d45908185105a 0xf5423484a69977)))))))) (q (q (q (q (q (q (q (w 0x31444804de587a2 0x110c31788e11bae 0x20b416988a11bca 0x32ee47a8cbb05be) (w 0x10840808ac311c1 0x23e4416817705a6 0x37964c3843d1976 0x266c38a87511651)) (q (w 0xc3c220882d1bdb 0x37944508dcf0902 0x23e447a8101050a 0xb7c31a4de59976) (w 0xc3c6f6882d1bdf 0xa144508dcf0902 0x32ec47c88f50202 0x32ee6f289e51bca))) (q (q (w 0xb2c6f2c5311759 0x2e8456180e911c2 0x25fc0fd808b0112 0x5a416986350842) (w 0x34340808987105a 0x261e1d083a51976 0x20455b818b1641 0x20b20c5ccbb0112)) (q (w 0x23d42408ded1312 0x404142818b11f2 0x261c4508dcf061e 0x67c6ec82ae8317) (w 0x18ac6eb8901157e 0x231417d8dd11a1a 0x23f42cf856f05ea 0x1fec04483a50742)))) (q (q (q (w 0x1734045829d0c36 0x404142808103f6 0x62c4c188a10c92 0x1c4c5a6819c930f) (w 0x34344628ac90192 0xe941d082fb05ea 0x7343fd80890102 0x260c4c3836b03f2)) (q (w 0x261e30d81fb0116 0x18ac51981f509ed 0xf4c04583d71bae 0x2b22561c18b03f6) (w 0x2f7a590cbef025a 0x23f436187850fa6 0x16b446282eb1642 0x240428381df1746))) (q (q (w 0xcd418786131586 0x186c04580891142 0x1a2c47c8101050a 0x261c486867d1222) (w 0x1962361c9830316 0xb1c19982ed025a 0xa40e98199032e 0x2241698ba10556)) (q (w 0x4042e685a10116 0x20b24c1c3a50742 0x2ef44cd88c512ce 0x1eac3e7871f11ea) (w 0x23841f285df0f3e 0x31dc4808dd70a62 0x15cc4c188a1061e 0x186c0fd88fd0a26))))) (q (q (q (q (w 0x1b0c4438101050a 0x19f4488868b11f2 0x17fc5cc49838316 0x19640bb8565190e) (w 0x23144b38cf5105a 0x228419a830f1746 0xa1430d808b0112 0x244434588f90d86)) (q (w 0x2404283818b0cfa 0x62e080898306d6 0x62c16989651741 0x1b0c4438dc31306) (w 0xdae35d80508317 0x4e2361cddd11c1 0xb8a4b2c065017a 0x260e15782a9018e))) (q (q (w 0x261e158818b03f6 0x80c0ea81df1799 0x1efc37d8987033e 0x14741e983d70c3e) (w 0x24243068101050a 0x42415449878316 0x4b412182ae8213 0x22432a865319ea)) (q (w 0xc246ac82eb05d2 0xe84561c9110d2a 0x266c18085cd074a 0x20b431387bf0e3e) (w 0xa145aa851d11f2 0x19ec0c589090202 0xf5c416899b0602 0x1c7c47c828507aa)))) (q (q (q (w 0x14745aa86270f7e 0x2c860c589090202 0xe841808de31585 0x62c08085cd074a) (w 0x5c42658d0c9587 0x1c7c5908ac3067e 0x23e45aa86270f7e 0xa1428e83a50742)) (q (w 0x2b0e0c589090202 0x132c41687791931 0x11bc254843711c2 0x58437d82f31a1a) (w 0xe8431389730f7e 0x14741d283d107aa 0x2b0c0c589090202 0x22e448689871142))) (q (q (w 0x6141798d0c8ef3 0x375441684670952 0xe8445c87790842 0x24241d283d107aa) (w 0x261c4508ac30316 0x741c54779921a 0x281447e83550826 0x238423384a902c2)) (q (w 0xf5421088f50852 0xa140fd83d307a2 0x2b0c0c589090202 0xf5423384a8803b) (w 0x25cc21d816107a2 0x181c5618101003a 0xf5c1ea8b471222 0x7a200ec18b1212)))))) (q (q (q (q (q (w 0x16b42d88b2199da 0x1342ec82070326 0x10dc32c88e10aca 0x1efc37d87f7078e) (w 0x375431387bb0dc2 0x62c48481010a3a 0x5a4686846f0952 0x25cc0b0816302e6)) (q (w 0x244400e882d1baa 0xe841eb8779168e 0xa141d283d107aa 0x2b0c0c589090202) (w 0x7648689871142 0x11bc0c289651699 0x46c3fd80890102 0xbac6f1808912ce))) (q (q (w 0x3564561882d05d2 0x24441d283a10612 0x377a1e3c3011bc6 0x24042e7822f0486) (w 0x5542b285d90b5a 0x22c1d284670cb2 0xbac6f189110202 0x189c3dd86e105d2)) (q (w 0x35641e380ed1baa 0xe846f189110612 0xa145618301074a 0x4040c589090a3a) (w 0x24344c388a1003a 0x494090849e803b 0x221c55e824a8243 0xabc0958248878f)))) (q (q (q (w 0x221c0b48d0d157a 0xe941d082f9067e 0x4ae0808285003a 0x1c644d88dd50421) (w 0xc04173829d0256 0x7ec2e6808b0102 0x242441681010a3a 0x2b242cf412b8316)) (q (w 0x2d3403280c904a2 0x22404083a50742 0x62e08085cd0ff6 0xe940cc8abd045d) (w 0xba44ca82118116 0x47409580890236 0xb9408e412b8112 0x844174459f8112))) (q (q (w 0xe842cf8d59055e 0x84609580bf074a 0x20414e82f9078d 0x740fd85cd0116) (w 0xabc55e85a30202 0x356432485cd05ce 0x2fc1d283a10b3e 0x84400e81010256)) (q (w 0x177a095c0890236 0xbe400e421187c6 0x35640c582ec85cf 0x2af417d82f51a1a) (w 0x7432483a50742 0x1734045829d0256 0x221c04081fb0202 0x14a427a401d85ce))))) (q (q (q (q (w 0x7bc29984f48103 0x357a095c01d10d6 0x74435418b8a1e 0x1437381ae803b) (w 0x240429984ec800b 0x11042a48de8835f 0xd541058a8285cf 0x14a427a83d307a2)) (q (w 0x6d4006420b803a 0x150454643c7855a 0xf8e00e83d307a2 0x305227ac6a90e61) (w 0x82c47e459f87d6 0x404281850f1202 0x377c0968da68417 0x7404481bf055e))) (q (q (w 0x168c17b88868b47 0x16944868475109a 0x168c17988b88b47 0x16944868475109a) (w 0xaa40e385a08b47 0xb3c51086590d53 0x173400e83a50742 0x1b9e2d2890d0202)) (q (w 0xe941d08a210d51 0x1aa608085cd003a 0x26b2040c0810039 0x2a2c04089010a06) (w 0xe9432d833505d2 0x221c140808b0112 0x372407c40818202 0x1a045aa88f902ee)))) (q (q (q (w 0x2d404089110ef3 0xe942d081c7055e 0x1b843df86b30b9a 0xe8445081010f76) (w 0x20b42b285a5121a 0x20600e86a905b6 0x1acc2d287791219 0x374a1d0c82d0f7e)) (q (w 0x2ce4122811b024e 0xe8419a82e905d6 0x2040df82af016a 0x196432a86a905b6) (w 0x243400e808b0112 0x20637388a10b4a 0x584426811d1b19 0xc0c044833f05e6))) (q (q (w 0x1b9c45080811172 0x49e3df871f0b46 0x22c0e08da50e25 0xbcc42641c1803a) (w 0x221c093826f0382 0x168c04088b905e2 0x16946df890c8103 0xf5c5f381ae824f)) (q (w 0x1f3c00e810107a6 0x20448481270f66 0x152436186628383 0x74459863311fa) (w 0x40409387b312f6 0x2e2a122c0811212 0xa2413b85670ae2 0xf9410c85dd0bae))))))) (q (q (q (q (q (q (w 0x152447e88e10862 0x23343fb84f90a7e 0x5dc0938101003a 0x175c57484a28743) (w 0x2434080850507ca 0x291447043a58b4a 0xe8431b8421074a 0x91434588f902ee)) (q (w 0x1ef43b9801d105a 0x169448687bb0dc2 0x242409381010b5a 0x283c47042458102) (w 0x40400e88f91a8a 0x1a2c31a43a1824e 0x23d41d08447074b 0x24340408909048a))) (q (q (w 0x2d6c26f42458b4a 0x25ec00e84f90a92 0x242409385ad0f66 0x20b21d0c1010102) (w 0x17fc1d089f115b2 0x25dc18786690c02 0x49c2d687b30f9e 0x23d412288a10202)) (q (w 0x169448680811212 0x1f3c1878a7e8743 0x23e412288a10f66 0x242409381010742) (w 0x7416e88f50102 0x1962122c0811212 0xb7464886a919ea 0x740458089066a)))) (q (q (q (w 0x1694093865b121a 0x22e412289010256 0x20604089090382 0x72044c905067d) (w 0xb5c31b408b85ce 0x3f45fb8a7e8383 0xfc45080dd061e 0x109c21e83910382)) (q (w 0x1524045882d02ee 0xf4c1e88d4511c2 0x23d4093801d0202 0x91624087088117) (w 0xf4c1eb808b035d 0x10e42ed401d803a 0xf5400e88f90d16 0x762d2890d07a2))) (q (q (w 0x40428d80811541 0x20b4470801d1212 0x119c253843b086e 0x169448683d107aa) (w 0x112c10586268117 0x108400e89090102 0x146c31341af81da 0x20b421f82d791c2)) (q (w 0x4040408421035e 0xb5a0d7c01d1212 0x109457e88fd07c6 0x242408088f90102) (w 0x6be47a81af003a 0x7448480810c4d 0x2424080851b0462 0x82c39e4101803a))))) (q (q (q (q (w 0x1a04488810111c2 0x169448681af0116 0x7600e89090102 0x4ac45040819b9a) (w 0x49c30786131202 0x7600e80811212 0x24fc040c5930cb1 0x3432045c9451126)) (q (w 0x30a2080c47508e2 0x49e080885b08e6 0x4ae24f83ad0941 0x6be42c84751289) (w 0x82e45784751085 0x8c629683f70711 0x2eea16bc1870271 0x1312173c5730a26))) (q (q (w 0x17ec17343a18a26 0x184c30888a285cf 0xf4e01d84f287a3 0x355a02fc1c900bd) (w 0x741d341c988e2 0xd6e1ad8412874f 0x47409843d58196 0x194c2c485d487af)) (q (w 0x367466043e39b36 0x247a2a4c01d0cfa 0x5fa2d1c93d0c2a 0x74046417f803a) (w 0x41600e8104811b 0xa3a2d2c01d142d 0x74529428f803a 0x198e00e8b148bb7)))) (q (q (q (w 0xa62055c01d0155 0x740534299803a 0x166e00e859a814f 0xe9a00ec01d14c1) (w 0x113424546a986b2 0x1da424546c38946 0x1c2623c82188dcf 0xe9a389c6151145)) (q (w 0x102c266477988e2 0x1c4e30b87128fef 0x2de439a816b1a65 0x7d23fdc3e50862) (w 0x1a1449441f5832e 0x2b1c4a4482d8cfa 0xc04162482d905a 0x21360a280fc858b))) (q (q (w 0x194c435c5811709 0x15743c748878b9a 0x16742c48d569143 0x196445cc8931167) (w 0x238633f8a80919b 0x246a47ac67f1395 0x104a47cc9390c2a 0x182c48e48fd86ae)) (q (w 0x24160f8815a9203 0xf52484cd9b1aad 0x165c32843d588e6 0x16fc1d3490d88e2) (w 0x148428b88e69223 0x259e2e383a692cb 0x12ba031c0630271 0x11c42ea43b7876e)))))) (q (q (q (q (q (w 0x26b60aa82cc930f 0x14bc67949f185d6 0x285e35484d2941f 0x1614522c597074d) (w 0xe9a530c9ed14a7 0x7432c4a8d8b12 0x146c28788e69543 0x2b0e19282cc957b)) (q (w 0x2af4497851511d5 0x2b1e33f8654957b 0x23e4304860b122d 0x2ba62c284d491f3) (w 0x251a117c59d045d 0x171c27b4ac5958a 0x14bc2e084f095fb 0x167423b8658962b))) (q (q (w 0x183c3088916969b 0x184448e45a38b46 0x2d6e5ec894696ab 0x2e6641e86131045) (w 0x33621e8c3d115ed 0x123c33d4af7850a 0x2f3602b808c9747 0x19ea5eccda513f9)) (q (w 0x166426a4bdf8582 0x2d1623a8b4497cf 0x23205ec0bd13f9 0x2d544a44bf78306) (w 0xd740e784d496ab 0x305601489fc839f 0x1352552c5211549 0xcc59045878b0e)))) (q (q (q (w 0x31de0e5800c9643 0x321e00f802b0719 0x28441558c150551 0x6d40e289fc982b) (w 0x33060e587a49977 0x60c2d24ced8372 0xc8416645a58216 0x29a404641f383e6)) (q (w 0x28e432c41f383e6 0x11d4190c9cb0d2a 0x7bc29784f299eb 0x356631e8d709a67) (w 0x35c60de81d113f9 0x336c2c286950ca5 0x19e03381389b1b 0x369e2c085cd1709))) (q (q (w 0x36fe32c85930d29 0x30d26e1c4751396 0x272c32c86950b02 0x2ef443f4dc988ea) (w 0x36fc32a4dcd9112 0x36fa6e7c4531b7f 0x2ef44224dd187fe 0x35844674dd3909e)) (q (w 0x2e4a6eac7510686 0x190c5c04b938796 0x25cc336866b04ea 0x40c2d24dd7867e) (w 0x16960b78d3e8207 0x222269fc1450831 0x24743e082f90396 0x377617989e89bb3))))) (q (q (q (q (w 0x298a6efc2fb107d 0xbec4944de38396 0x37c628b861c9bd3 0xb34174826503ed) (w 0xb340cd82e89be7 0xa1428e84d08337 0x2f3601b8bcc89a3 0x4ac25082831781)) (q (w 0xd8c39f4df5867e 0xcfc0958df504ea 0x1ef43b987bf0e3e 0x16041d34df78796) (w 0x1a546fdcccd1bf3 0x37f623a86590caa 0x37fe01880350839 0x37ca700c3631091))) (q (q (w 0x162c34a4df38336 0x233a701c6590caa 0x82269cc3431a72 0x9946aa4e058122) (w 0x110442c42c7858e 0x6dc59b8dd29aab 0x381e0de8a629ba7 0x1382704c2d90f65)) (q (w 0x2fda32ec5ff0cba 0x16446fc4bf782fa 0x383606187c09c17 0x1f02707c7730f79) (w 0x298a708c1b5038a 0x1282709c1b5038a 0x36fc6e64e158136 0x14e44f64dcd88ea)))) (q (q (q (w 0xd5429c83889c2f 0x12c42808c6a9c33 0x386e530891498d7 0x38761a9857f074d) (w 0xbec48e4e179c2e 0x38860de800c9c3f 0x238c27c85171c35 0x386e5528d5d0c3e)) (q (w 0x19b2293c52714c1 0x120448b4a618b4e 0x27b670e89ec9c47 0x105a70ecc3f1741) (w 0x1aa2712c3630846 0x16244844e278b0a 0xdc08949098ca6 0xd542a0838e9c53))) (q (q (w 0x63408a4e2b80b6 0x13842ff8be29c5b 0x25725f1c97b0f9e 0x31c08982ad0072) (w 0xdc06383c68227 0xaba02ac11300aa 0xcfc38c86f51826 0xa0c009411383be)) (q (w 0x1b5463c83c78d8a 0xd0c24280e50da2 0x29cc01883cf0b6a 0x257c6da84e30546) (w 0x25dc0ef8a9f16c2 0x1bec3d987cf12f6 0xc2444c4c138f7e 0x6f43cc4e2f861e)))))))))) (q (w 0xc3c6094e3183a2 0x1f3c5f84c138a16 0x76c39f4bf192ee 0x17fc25e84c69c67) (w 0xf3c5c04e358cd6 0x29cc33686431872 0x7542784b8198b2 0xc398b4e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163421384845592134983488684036),(9,10920940892388331929605),(14,16980484269),(16,75264524615074624495222936),(39,9740061028098951421956),(40,9740205143287027277828),(41,9740205152083120300036),(42,118759605215385),(46,756688309946753156),(47,574473396611115769808576348312),(49,8117490718327281189009),(51,8117490718327281188997),(60,14942214005766452543494),(64,139104395952301),(68,34156213156227836159590432),(69,9150575920655734013996),(70,95668115996806),(72,12986944728738331500553),(78,129660245848911147956273160),(83,65289041712648488947449990),(85,105015240040582),(92,84628054184646193965113349),(94,9150314730021503279224),(109,1764762774112797123438590556241924),(113,16711630906),(114,10256777031044749778962),(115,10256777044239291965458),(116,10604445847),(117,12215107735),(125,49187115374348156415745987398179430408),(128,139103926198300),(129,977381735259152537),(130,17181941931),(132,119308018720917),(136,1441221707330609184),(137,366461687500091074329539059744),(144,12986944728738331598869),(147,128657692524572),(149,12986944728738331992096),(150,121506639339669),(165,130869688240410236721250326),(170,10403119255),(173,101167352037528),(189,1947304454500553425822304321011718),(191,1013405584475791494),(197,1693419987928916023),(201,10920940892388331905032),(205,855786745819848854),(208,89464347821972611783745544),(209,13134568226422339739683),(215,1117014211945234460),(219,206718655995932),(224,1121523865061089449),(228,1139547060871864440),(231,129757741424773),(242,10846928735012546469922),(243,10847144907794660253730),(244,10847144912193109418018),(245,828762948092846232),(249,69822365989273455750676614),(250,819750800968704165),(251,1035923583082487970),(252,1035927981531660455),(256,49187115535280360932369464942370430984),(261,995395581528948764),(264,111225344855152481960067089),(265,1638599),(267,911193691685780940017376231504),(268,106389641527148872540430368),(269,2231322579063310946032723608133657),(279,76473302901271258052518050),(280,72846304040972138493558980),(281,2576145827663652890332513010057222),(290,93998668479510228809474070),(294,71333670855769177309012108),(310,1148550411634393254),(325,2271823009066154195719340926566406),(327,1085464828586475654),(331,13872496543861586862121),(332,1085464828318040198),(333,1396185707433091110),(346,71946574860353840919886549875855400968),(347,1396149973036613654),(351,3691774914281344386526094347763736),(353,9187451440589568508040),(354,828762947891413055),(355,8486358059002946216104),(363,8302025711408915816588),(364,15237542081323072151622),(371,13134617770966043172905),(375,70729171052472615723876506),(394,11437512782895236112425),(396,14093884494345543311407),(400,76776124715046117282390136),(407,139650796044470),(408,1058441031329284259),(423,1459208065542299652),(425,132506520756425),(429,990910679035838597),(434,179226167279687),(435,179227241021511),(436,2576170576490284032236265043787782),(437,14647039066893768007684),(438,1121528813467664583),(439,1884359),(463,14942340130748496445506),(464,107598567396306946577735716),(466,1139547610023657656),(467,1917132),(475,77379554481080115515359380),(483,66633557139476692945875522989592723461),(488,17047142519),(489,127558852591751),(490,118761014403205),(491,6862909458232288379020),(497,1153061159563534462),(502,12396644407632368042000),(503,12396716465226405969936),(510,594281344819634413499311063176),(514,129757741818020),(519,1044961022195302549),(581,12913288357382577635358),(583,15034212510),(584,17047478430),(588,2576145827361679770914531381215273),(606,1212453),(607,63477898215840277688793395428265082942),(613,12282208409),(616,4683329375240692285180972647464800137358155782),(629,77077544396103195135762582),(634,12064467880474358890500),(659,139103724937417),(676,140204713124013),(683,15237560108917264834610),(685,126941712560545388294848554),(692,139104396058844),(705,1135039613154730108),(707,1058471819668201636),(714,127558851878951),(717,15906676909),(719,106389641527147773028442129),(721,17047535735),(722,106389051217824415410790417),(731,13503521126143666995246),(732,13503584177088541573166),(733,13503584176538450182190),(740,1080995317913796782),(741,9372026982013452738758),(743,1040435979809480854),(744,37783396461468940426248280),(745,2531958014948157859906265418613630095478175319913260105734),(746,139653681873022),(749,1148522920890466438),(753,732933349856151993009649819686),(755,1860053724232958002),(761,77380661380310575825158317),(763,9445818460807668302000),(766,990878239617548321),(770,12349374617),(786,1693419987928932440),(788,108203546837467422882717769),(797,1139547611097276585),(814,886403456061535565374166917158),(816,13208440776058035019814),(817,1148522920622030982),(822,1720444884026638398),(823,812122821726039217393512292360),(844,14351864145614343290884),(845,14352044320389790793794),(846,14499438098204019703812),(847,14647012050793696116740),(848,1582191373794258791636246970105860),(849,14794586003383372529668),(850,14794766178158820032578),(851,14610172612439680614406),(852,15705350341),(853,15089787958356128956422),(854,4464643547225368592420),(855,2892119),(856,3481897),(857,3547417),(858,13614228602836631609366),(860,1193495687527440388),(861,3252489),(862,3350793),(863,14351918195407746891782),(864,14462598659850004201478),(865,58493130969887786348735114278743572510),(866,14794640053176776130566),(867,2892105),(868,32702415028987189600061777988242621852080230498310),(869,3481959),(870,3219733),(873,10921215647701876940825),(876,3449113),(878,3514649),(879,108203214751036999385817126),(880,3481969),(881,2454463748535957987331105765040169),(883,15053110669932885622814),(885,3252519),(887,3350823),(890,3449129),(891,3088681),(893,3547433),(894,3219755),(895,3547437),(896,3088741),(897,2393542229418190853983397860261896),(898,3449143),(900,106393699882904331947155488),(901,3547447),(902,108205022599515166275854406),(903,3350845),(905,12214788199),(911,3547457),(912,3219781),(913,22972247214591635689095172),(914,3219805),(915,3252549),(916,3318085),(918,3252551),(919,3285319),(921,2393581853172072248880866102132744),(922,3449161),(923,3514697),(924,3514711),(926,206716709838952),(927,277332120402588647808542720046),(928,14610298737421724516418),(929,262472305979671133941301526556),(930,3219821),(931,15053020595190753755202),(932,14315177848892199338000),(936,3383639),(937,2393581853172072248880866102132804),(939,14499618272979467206722),(942,141303285129407),(947,401132468977764085492573405188),(950,16711753897),(953,3514721),(954,13355991172),(956,16980459741),(957,3449189),(958,3481957),(960,13245271212161739063344),(962,3449191),(963,2576128491667288936085706539925510),(965,140204713058540),(966,10872717391),(967,15705145479),(968,109962035494984),(972,92369849450536),(976,13614251128532423712804),(978,139648849444990),(979,125355198283876),(982,109961364316249),(983,2576128490155799620174094440464390),(984,89070911914012),(987,3088753),(988,126454709911654),(992,10872717398),(993,100066900877366),(995,3416445),(996,3416421),(999,3383679),(1000,89070643478552),(1008,138549337817212),(1016,940942028867007175288410570820),(1019,1062977070777999577),(1021,2292152473993411412333976445231129),(1046,1157562001888608352),(1062,84628054283725385901481992),(1077,1139543212781600812),(1091,140754468872236),(1104,131407545991303),(1113,1139547061072797816),(1116,1139547061072363564),(1122,12483231802),(1126,1139547059931512876),(1129,564532698138107373520033136656),(1136,1148557009375502556),(1146,140204713058461),(1148,16644882551),(1150,990910678767403141),(1152,138546787590263),(1154,1040432681274597528),(1156,1153060609472176248),(1158,140754468774093),(1160,140203907735756),(1189,136351925502072),(1190,1080990369707925609),(1191,1008906380210020406),(1192,83571004678233),(1193,871586559095469648253924147229),(1194,106389641527145573267013661),(1195,12618009843965538787359),(1196,108203030288100962167349295),(1197,12618009843414642122777),(1198,11342749830),(1199,886458763938104537795170590761),(1200,94019318235268),(1201,1153058409979240617),(1202,1026930674324283433),(1203,140203773452492),(1204,2150158270771006118228631549427716),(1205,1343509),(1206,15034212513),(1207,1139541013557018724),(1208,31434358922440823045095432),(1209,4464621020978277064736),(1210,2150175607069896720337866078683142),(1211,3383607),(1212,31132127499067311750717472),(1213,3383655),(1214,140754200436905),(1215,140754200363191),(1216,1400686012485402712),(1217,136351657033892),(1218,140754199969945),(1219,1144053409278304382),(1220,17181909145),(1221,132506722279597),(1222,226507516461160),(1223,170982179258472),(1224,106390084249006641569333277),(1225,886458763938104537794700689430),(1226,1343645),(1227,193140408490553001469529890820),(1228,15369281670),(1229,1441205211233648665),(1230,886400735498763035597200613417),(1231,13023932792477925957702),(1232,1139547061073256568),(1233,3449175),(1234,3137879),(1235,2576168112700828883325445483077654),(1236,16980476061),(1237,106390158035981836896362528),(1238,855784545655677080),(1239,3088743),(1240,3449209),(1241,90720582148230),(1242,3137895),(1243,1441214007326613536),(1244,1507481),(1245,14093884494345342271579),(1246,15369437357),(1247,3137905),(1248,292183169190877665041144479814),(1249,129757741351061),(1250,16712007833),(1251,1121523316177961144),(1252,1153058409308528824),(1253,17181941917),(1254,5755951672726592520220),(1255,1153058409979617496),(1256,125905088127045),(1257,2150158270771006118235229424582662),(1258,3137917),(1259,140754468675733),(1260,14966554779),(1261,2393581843499448031193139580682248),(1262,15369142406),(1263,3137889),(1264,1153058409174204585),(1265,1153058409308528856),(1266,140754200232119),(1267,120960776175769),(1268,102265454100538),(1269,9445818456959310438560),(1270,132506722279625),(1271,1693419988264558695),(1272,855786745819873432),(1273,72846340934460285912662152),(1274,206716307038309),(1275,127558718398628),(1276,125907571646628),(1277,94568872706092),(1278,136350314561656),(1279,1693419988264558693),(1280,1693419988264427607),(1281,77380661380308376802107568),(1282,36574359983906215380254752),(1283,139104932995245),(1284,4464621025928092917792),(1285,129757741654180),(1286,118760410349661),(1287,1148550411634155686),(1288,12349415587),(1289,118757188673605),(1290,828762948092846230),(1291,128658431582372),(1292,140203706007647),(1293,53199119402195294268555396),(1294,13134626772667739963428),(1295,136904768561336),(1296,12349448361),(1297,91820294979716),(1298,101166412365958),(1299,1153058409308422345),(1300,1153060609002799277),(1301,8892375579808234807432),(1302,139104396026025),(1303,9335137996365947805865),(1304,1148554810352140489),(1305,12349448355),(1306,1139538264442904745),(1307,11611168916),(1308,1139547061341757560),(1309,1121522215793655977),(1310,12550619199),(1311,8707705472689861066915),(1312,9187307297360724541576),(1313,1148557009912398040),(1314,139104127631589),(1315,1031445275444060308),(1316,140754468741277),(1317,7969714102104837243016),(1318,7416311779893550694536),(1319,14093884496543493054526),(1320,1148550411701772486),(1321,16980484325),(1322,206722749636726),(1323,125906430795924),(1324,123156846059616),(1325,138553498894432),(1326,138550948364333),(1327,140204713124060),(1328,1720506457818644542),(1329,123156175028320),(1330,16980344941),(1331,111225861386506744800010320),(1332,102816619421853),(1333,139104395993261),(1334,1343641),(1335,756671264362012712),(1336,1396185707433091094),(1337,1720444882952634419),(1338,175926021333001),(1339,108210298408854293053890601),(1340,1144046262788399291),(1341,13577312604388730871825),(1342,13134626775416653520932),(1343,115457101755155197662519358),(1344,1153060609002873052),(1345,127008962584740),(1346,1031432627032752156),(1347,9335083933374847615004),(1348,1085496718383685828),(1349,128654404575399),(1350,139104127385773),(1351,1085496718383702214),(1352,206716709838936),(1353,77380587593335932066791632),(1354,2555776747748960717202868393869318),(1355,89464311009554755215458312),(1356,89464311135655545251635236),(1357,1396180759362289671),(1358,13872496543862660800585),(1359,11437445230550093021225),(1360,16980345005),(1361,140204444491929),(1362,1693419986854944809),(1363,9335110950025413558412),(1364,11843206029682604687380),(1365,36573843362444225194147860),(1366,12483518615),(1367,13872496543862593617993),(1368,1062976521021759652),(1369,8117405149934428332180),(1370,139653412757623),(1371,140754200305817),(1372,84628054328766330044620820),(1373,1153058409174204617),(1374,1080989268317249641),(1375,32644797613767974040444964),(1376,2109588490735310581555671108599816),(1377,1148520721598955670),(1378,1144050657008795767),(1379,140204713058524),(1380,15369347220),(1381,1040435979876753577),(1382,1947311891813782304172406491709446),(1383,14966800539),(1384,1507485),(1385,140754199847065),(1386,140204444623017),(1387,1148554810352271544),(1388,11437373172956055093273),(1389,1582191373794443236556237485244420),(1390,1121528813467541688),(1391,10330847766002486419464),(1392,812120101421584147896101838865),(1393,1013420430231576724),(1394,139646433435767),(1395,11437373171306787651609),(1396,1139539913710534820),(1397,136901949841558),(1398,104465886789671),(1399,76776087826061569222582456),(1400,74961665948353913049776276),(1401,626472621544260698817818722452),(1402,11474271148208413655048),(1403,13577312605487772540969),(1404,13909353998815014289456),(1405,299617156988200271884122193968),(1406,1148547113099509926),(1407,1693419987324903511),(1408,14093884498194169839678),(1409,103367511445551387431854150),(1410,1040434329870999715),(1411,131403183644834),(1412,837765198806908986),(1413,5030634340139622793407575943741588),(1414,1693419988264558633),(1415,111225344855152483302449200),(1416,12282175636),(1417,3088727),(1418,9408924972108949561510),(1419,900812293511520361),(1420,14094388902452215595070),(1421,1144037463137443898),(1422,12214804599),(1423,7261394823392441142182530987114519),(1424,252563344060155608334577418256),(1425,13577880060690558484528),(1426,8892375604548789969065),(1427,38387305919409498479984711),(1428,12618009847264073670681),(1429,104466155290780),(1430,13872496543862459400265),(1431,129205368479917),(1432,1693423287000768553),(1433,104465954168967),(1434,12752183431),(1435,3137913),(1436,104466155413667),(1437,1080989263015518249),(1438,89464348038150891455676424),(1439,140202632265839),(1440,103367511432038939214929945),(1441,108203214782563847118823462),(1442,1139529466135158937),(1443,1148548761762881719),(1444,131952268050544),(1445,108312365498509),(1446,139101979648157),(1447,15237560108916996350002),(1448,140200283398314),(1449,1062973220876525708),(1450,139654889177207),(1451,123155503849561),(1452,729666711377092697),(1453,139654620708983),(1454,12215083159),(1455,8412724196295184293984),(1456,11437445230550092947478),(1457,89464237222574612355031048),(1458,1153058409979633880),(1459,1139547611097522392),(1460,12483657757),(1461,12483657884),(1462,13577312604388730732589),(1463,140204444623049),(1464,3023145),(1465,10957874945921974403120),(1466,111225344855152482161369129),(1467,1582191373794258791633498526580740),(1468,99136086609449551411879961),(1469,9298280537558256238664),(1470,1139547611097522360),(1471,2292174757820739162940200003551238),(1472,2341885172608952723158132910033211266671959051313183178768),(1473,1116981778567045240),(1474,1139541013557018668),(1475,89464679944432381115793433),(1476,84628386437713650757304337),(1477,2576128492272046993798200480104454),(1478,1121527164602753190),(1479,108203214751036998446268454),(1480,13208332683067693391913),(1481,30830265051100522454581254),(1482,14093884496544566927422),(1483,1121523315909402808),(1484,1144014371111755800),(1485,4259615215139179625607818890244983145778774022),(1486,38387453524891685003911241),(1487,115460680734267067421147190),(1488,16711606436),(1489,1148548761897123998),(1490,136904768684215),(1491,1121526065091354788),(1492,4685909891718796730393),(1493,7971754532725210308949869229817860),(1494,1035923583082487973),(1495,10872856710),(1496,292182262275129476396125175828),(1497,15827743316089871466528),(1498,128656552149046),(1499,123155771564057),(1500,101167351922727),(1501,107598382910851810972770345),(1502,1720444883154165819),(1503,8782738975627823879990097253441544),(1504,2271892346101135253292025345753104),(1505,14610393306415822405638),(1506,1445725306757038142),(1507,127558852591727),(1508,1148554810352263366),(1509,8560194582591139020881),(1510,905319193217540233),(1511,104465886920727),(1512,104465885880343),(1513,139103993372892),(1514,2576168112700828914875934930616368),(1515,732932442903541832069157298212),(1516,1116987825880858744),(1517,8412490009117514285197),(1518,111225861386506195044180016),(1519,9408911456361392824487),(1520,13134590746069945851940),(1521,8376949638745599509925398699556902),(1522,1135044007576961068),(1523,1139536612960870564),(1524,2576168112700238546999185020272672),(1525,101166680801413),(1526,127006881472551),(1527,139103590645933),(1528,124826276812127627341389865),(1529,128656552034344),(1530,17047478427),(1531,783714856385847430),(1532,129661463554701342867070988),(1533,1720444884832141391),(1534,14093884496544901898271),(1535,1441185968370688017),(1536,1157564199972110415),(1537,1585320401054588960),(1538,14905536726140376105006),(1539,1657386792259280944),(1540,1157565308946219104),(1541,1157564200911765600),(1542,1261056276323049479),(1543,89464347903035205851840537),(1544,89070979162136),(1545,62642445467000980891942582733580345368),(1546,136351791259768),(1547,10330573020586223763473),(1548,2576168106353045921087360786939912),(1549,1582191373794627758048966672064521),(1550,65139919988403118505392991128179048454),(1551,140754603065407),(1552,131957100478576),(1553,139104127590512),(1554,139104127131760),(1555,89464347776934416151093256),(1556,138554170245244),(1557,10921215642752396894216),(1558,49187399129987718660769329979488223240),(1559,89464348029139843910148101),(1560,421969742677092898114105378711087295365124),(1561,15237542078024470020118),(1562,9335137999115062149160),(1563,1657386792527921231),(1564,1044962120431427623),(1565,1585320401323098191),(1566,125905625456684),(1567,15369281580),(1568,115457101795695841719967806),(1569,84628054220671142089334792),(1570,13466600604851732316226),(1571,1148547113099706558),(1572,1071984270166646947),(1573,8892402627246401446051),(1574,386269332112014665571836854288),(1575,2048768509300306193827614299308036),(1576,3800421132487614603289),(1577,1153061708514549982),(1578,13134568228071808999492),(1579,10920972448372451778596),(1580,4686022500403527745591),(1581,15237560108916391993363),(1582,13134563722822712401961),(1583,136901479923860),(1584,819744202622943260),(1585,1035916984737120284),(1586,255044061096568090691623116841),(1587,113945612425733335698423846),(1588,1076460377775333538),(1589,13134644787066249257001),(1590,14093884496544365551703),(1591,1607851595344445528),(1592,89464348038150891925479432),(1593,2576168112700828914875934930878544),(1594,1121523315305283753),(1595,95118830092422),(1596,14499438109751106387972),(1597,4169428086949006385193),(1598,1058448727910678691),(1599,100616455266454),(1600,14093884494345342009395),(1601,12064648055249806393410),(1602,100616321048724),(1603,8560226109437932511365),(1604,9298014799894762520700),(1605,215510050996295),(1606,212947450041573385342862540804),(1607,140754602549415),(1608,16711524521),(1609,819750801170038951),(1610,140754468872421),(1611,111225344864159682825420845),(1612,10920981438528873594905),(1613,1148557009912266936),(1614,16711606420),(1615,11437535316287005581337),(1616,2048741269480400219812491260272662),(1617,16980582625),(1618,103367511472574634463518793),(1619,101166076895385),(1620,84628386433217747979804692),(1621,100616656674968),(1622,32702359268957250212440356246034249900080356261892),(1623,140754200363209),(1624,206716307038249),(1625,38387564173814433436606484),(1626,124825944802264998271008838),(1627,1153061708514517151),(1628,140754200305848),(1629,136350784594040),(1630,17047478433),(1631,107900798693555476030062617),(1632,1144009424182198398),(1633,124825944770731003712446486),(1634,1148550411634647238),(1635,13577312604388730216457),(1636,3984960646211910869033),(1637,11208515732),(1638,139104395829405),(1639,1153060605310484524),(1640,1507365),(1641,132506655170733),(1642,2393604140929220610521119094079558),(1643,140754200355017),(1644,111225344864155832655675433),(1645,1139543212379906244),(1646,140754200436937),(1647,1148550411634393257),(1648,194067963445280),(1649,633902377916202209991721353248),(1650,108203214755541699262816303),(1651,140754200354985),(1652,140754603065568),(1653,12617996333166656675862),(1654,139649587912830),(1655,1148557009375559900),(1656,7969822189595405746312),(1657,1148550411701772454),(1658,9372085536504652472440),(1659,13909331477518141374500),(1660,1337635617702215768),(1661,299617156656059768576068075556),(1662,12986944725439259844629),(1663,1139543212782207034),(1664,106389641527148872808988745),(1665,36573991008492346287743012),(1666,828762947824410776),(1667,84628386370159656816549908),(1668,108312969625734),(1669,628948804444721803116758360198),(1670,128656551936028),(1671,1085496718316322982),(1672,990902432094724249),(1673,10330613570576129925140),(1674,69520245214843587771252886),(1675,1148557009912398008),(1676,1067448780742549666),(1677,1035922479879340081),(1678,9482747944760381505580),(1679,9482747973347549511776),(1680,131952738082928),(1681,828762398336139292),(1682,9408839381174296338594),(1683,139649319477374),(1684,761199057607786520),(1685,1720444884832018479),(1686,12349530247),(1687,89070643617816),(1688,138549807849596),(1689,1085494517078352041),(1690,1153061708312830135),(1691,1026909785482362908),(1692,12618144968447705677891),(1693,2150185509078721673959301611405318),(1694,106692057435979169445494806),(1695,103367511432038939214995487),(1696,12986944727638820331537),(1697,12349374597),(1698,4685981958111478079561),(1699,230901602975776),(1700,140754468823213),(1701,129205167038618),(1702,9445854494552153850025),(1703,101166412406917),(1704,15975348768584749072420),(1705,10920981455021548027940),(1706,977366891315003420),(1707,136355146989688),(1708,314474553264218045379051503645),(1709,128656552067116),(1710,206716306989143),(1711,206716307046455),(1712,12618144956902229598278),(1713,130857454854279),(1714,1085496718316232877),(1715,140754602934335),(1716,1031437027764445348),(1717,1134998926392328316),(1718,1135039613155188860),(1719,136905372541112),(1720,136354811125880),(1721,1144039661892304959),(1722,1693423287000637465),(1723,819750251011522614),(1724,100066631532588),(1725,9445872508948381409334),(1726,130307900031163),(1727,819749151499649078),(1728,1085496718383685796),(1729,15369142405),(1730,13540261456164526620678),(1731,84628386437713650757320721),(1732,129205166956698),(1733,15369347229),(1734,628950013665707338425387712708),(1735,127243907135471696648413220),(1736,36574175336292354722398233),(1737,1139539363417735222),(1738,66498447125092136012382340),(1739,76775645018635406199291944),(1740,221505006704002635443412458190240463898406837653995526),(1741,17181941965),(1742,140204713124045),(1743,107599010140684363212816420),(1744,1080989268317118505),(1745,1080990369708310633),(1746,11611168925),(1747,139104396091436),(1748,8412616109903590531145),(1749,14093884498192760496190),(1750,2292179711696774707165239630397465),(1751,1080987067146305585),(1752,4464643549974282149924),(1753,8781699644806007398566),(1754,1396170314471628838),(1755,84628054283725385901482004),(1756,16711491747),(1757,1157565308678693022),(1758,140204713123997),(1759,9372085536504652988589),(1760,139104932864157),(1761,9372085536504652603549),(1762,231455318786152),(1763,16711491748),(1764,76776124715046113792729128),(1765,123616244075252194683895814),(1766,63475789157241681999642096710758178860),(1767,9372085536504652603485),(1768,9372085536504652964013),(1769,6862891426788932329500),(1770,1860056471602659395),(1771,2341892650473357072734452515544092137625013943899311439878),(1772,138549539389526),(1773,11437512780695071825939),(1774,102265454100509),(1775,92369446740008),(1776,132506520723620),(1777,1008901435361083488),(1778,75264229359068208665256101),(1779,1499289),(1780,138553498271773),(1781,11611218077),(1782,29319919505387871015403545),(1783,140754200232089),(1784,13872496543862459400233),(1785,8486358060652213633174),(1786,263426902368057292548790561073276944091577150444216352),(1787,282115123793457175564595767458452527964483106262818848),(1788,139104396091596),(1789,139104396091549),(1790,1144053410217853085),(1791,12618104422856315822087),(1792,7379400247656378327068),(1793,9372085536504988565724),(1794,58492035665299827393081979990855417873),(1795,1031447471044198496),(1796,13909376508015984435270),(1797,16980517101),(1798,89070710726742),(1799,3088737),(1800,11342749782),(1801,123156645060704),(1802,106389051217824413800202257),(1803,16175112393),(1804,8892362086603887812806),(1805,13873091020663680671785),(1806,136904567087148),(1807,16912138269),(1808,125905155440772),(1809,1035897740129476703),(1810,103367511472576284133613641),(1811,139104127590597),(1812,7969822186296669536391),(1813,8449581673792694198425),(1814,4543794596931363035288839541358728),(1815,102266796236863),(1816,125905357021224),(1817,18611443550928946813727391438361403431),(1818,63477857703017272302973069484628672574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457348,get4 s2457348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e432c83c300d9 0x385604b8e149c6f 0x1a7271cc58117e5 0x39436886d5078e) (w 0xa8415181470b6a 0x2a7c5f88b6112be 0x25ec4bb830f03be 0x2d846da8b1e878f)) (q (w 0x25dc0ef850b17e2 0x65c63446d592f6 0xd9a58fc4f309da 0x5e45c044f589ea) (w 0x38ee31e8c5898d3 0x38f601882451535 0x1a52013c02706bd 0x4e44e583c31bf2))) (q (q (w 0x304220810b0cb2 0x17fc67b4e3f88ea 0x38fc5684cf78c42 0x2e040bc8df69c7f) (w 0x390e2688e4183b6 0x391643e8da51aed 0x391e457899505f2 0xabc6d281cb0f81)) (q (w 0x30448e82f91112 0x191472182b89c93 0x29cc336890b0c86 0x255c6d58a4f1ac2) (w 0x1f3c6ea86d51bfe 0x1ecc4d889770ea2 0x1204187842114aa 0x37fe17a88c494ab)))) (q (q (q (w 0xabc5ecc1cb17b1 0x224c06084411c87 0x392452a894505f2 0x38ea723c4411c8e) (w 0x21dc43688790902 0x38fc7238e3b90c2 0x391e22084211bce 0x29b4724cda51bc5)) (q (w 0x38fc49482f91116 0xcc15b4e3f9c8e 0x1dcc6fa4e478062 0x1ef432186450e3e) (w 0x25cc3108c590f7e 0x7340844df5861e 0x59c6e541099592 0xae41ed8e329b97))) (q (q (w 0x126c68086430c8a 0x19ac5f88a730cda 0xaaa5f8c7cf12ee 0x5b419f4d0185be) (w 0x390415c416d8506 0x29cc33686430c8a 0x13444ab8d61149e 0x26c44bb87510f9e)) (q (w 0x12045528c650f66 0x211c4278849061e 0x355441f87df1096 0x21f2719c4211086) (w 0x114c4578dbf05ee 0x1ef43b9849f1322 0x228c44e8481154a 0x19b24c8c171115a))))) (q (q (q (q (w 0x37d2720c4171bee 0x237c47688e30902 0x374444448cb9196 0x37547204dd185ee) (w 0x190c32287510f9e 0x25cc5528c590f66 0x862552c481061e 0x22a670c28519c2)) (q (w 0x338432482f707fe 0x10840b8830f0902 0x10840b88dd1154a 0x38cc4c881711196) (w 0x1084220843f1c7e 0x35644a248cb9bce 0x232c70f8a5511da 0x38cc2108991061e))) (q (q (w 0x379c71f843f0882 0x4ac12983689197 0xae44ab833f0b4a 0x25dc3a8871f0ee6) (w 0x18043d987bf0f7a 0xc3c0b88c590c42 0x21dc43688670902 0x21a443287e310c2)) (q (w 0x10846f38e331196 0x232e220843f1c7e 0xae412e845b06d1 0x29cc3368bf101c2) (w 0x1d444bb8ceb149e 0x169624085a50f9e 0x35944c8c2f31179 0x29562c486530d2a)))) (q (q (q (w 0x295652a87791b7d 0x37a417b888b1246 0x148431387b30daa 0x249c48988e5061e) (w 0x232c452886f10a2 0x108471f8441087e 0x31142be48cb9bce 0x304e6098cb0954b)) (q (w 0xae2072c6d101c9 0x7443dc4c4584ba 0x72c1574d59837a 0x37a60e587b89ba3) (w 0x27f2028c01300a1 0x224a6faca370396 0x1b270fc2f91c86 0xecc39f4e3380fa))) (q (q (w 0xece26284c718ae 0xae251fc1b9147d 0x94c12b8e3f9902 0x390e0ef829a9c83) (w 0x32525a1c1df1685 0x1a246bd4c958d12 0x392e05f8d009af7 0x1f5438586cb14ed)) (q (w 0xc3c2d6866d0fb2 0x141c32e8b948fb3 0x1f4c38386cb03be 0x26d44af47058e0a) (w 0x16b42838b950e0a 0x39360dc87b094ef 0x2a7a727c689139d 0x1c163828a770c02)))))) (q (q (q (q (q (w 0xa142d68bc5067d 0x2a7e0ab811a94ef 0x2f165198de90551 0x394611983690cd1) (w 0x2e9a5f1c5ad17c5 0x149458f85cb0b0a 0x395628b861e9ca7 0x304c65886d50f65)) (q (w 0x17fc2634c13861e 0x21b42128e3a9caf 0xebc5524e3b90ee 0x44e13c8112954b) (w 0x29b272cc07f0669 0x21fa6fac0c71bea 0x397644a8e5b85ea 0x82a52ec2f914b9))) (q (q (w 0x2b24701887d05ee 0x5c41054e5f8c92 0x19141a38df70826 0x2e7c6b08e350c86) (w 0x226c3f5866d09a2 0x26c4240894f113e 0x1f3c3da87c90ea2 0x145c4518d5d0f66)) (q (w 0x210c6848b448417 0x1fae17481990fda 0xbdc24f8dcf10f9 0x82c18087eb02e2) (w 0x22641578e5f114e 0x1ef43e78773177a 0x253c3248d5d0f66 0x379c4518481115a)))) (q (q (q (w 0x232c6f38861018e 0x36345f88a848417 0x21544238481084a 0x11d4229884f0202) (w 0x255c5c047eb9c06 0x9d41428481084a 0x5b417b833f1112 0xc3c56487eb02e2)) (q (w 0x1ecc3e7875112ee 0x1ef43b987bf0e3e 0x255c6eb42759c36 0x22ec45b8b1b084a) (w 0x374c0b882f302da 0x190c32283b282db 0x145c33684d10bfe 0x211c2408425149e))) (q (q (w 0xece42788531096 0x22241d38d651231 0x109424f47eb922e 0x114c23887eb0902) (w 0x196443586948fd7 0xcfc14287eb0caa 0x37f41d9817105ee 0xece06382af033e)) (q (w 0x19641788cff0d29 0x5b423a8dcd0caa 0x1dcc72382750766 0x1f3c38f86fb0f92) (w 0x1ef44d889770ea2 0x386c3d987bf0f6a 0xc3c0768c13018e 0x224a0b6cde70416))))) (q (q (q (q (w 0x9d642c82f71bea 0x1cfc3ce83e10d55 0x9d21d9cb7f0b6e 0xeca0b6c16d19ea) (w 0x19b4250825d09ba 0x1dcc15c8957082e 0x19144bb87510f9e 0x1ecc3de86010c86)) (q (w 0x12041878d5d18b2 0x20fc0b88275884a 0x1f8c43b886d1b92 0x82c0b6886910ca) (w 0xabc17c8d7882db 0x3762105c8af018e 0xbe44448a6d0372 0x134463443e1923a))) (q (q (w 0x242c4ab81db04ea 0x1f3c6ea82b91c7a 0x180431e89770ea2 0x357462c87b31362) (w 0xf841878481084a 0x82e10580ed1826 0x29b213acbd91329 0x9d444943e197b2)) (q (w 0xbec42c44d185f2 0x82c268c94509a2 0x5b66f3816d1c76 0x22aa105c01d1351) (w 0x2a7c176473f940e 0x31c68047eb85d2 0xe9a0b6c16d10cb 0x3417483d5044e)))) (q (q (q (w 0x2834326486b9b4a 0x93412485650056 0xe9c11382ed014e 0x21ac00683d500ca) (w 0x1faa053cda50182 0x159426442498446 0x1bec1e3424d868e 0x32c43d987bf0daa)) (q (w 0xaba1e3c30f0a16 0x1c143ec486b9bc6 0x392c4284705861e 0x3b41e347d985f6) (w 0x229440088d111ee 0x5b4493886f1bce 0xbdc4e58850916f 0x19624a7c5cd0d2a))) (q (q (w 0x2142503c4751bf6 0x24945038a0d85ee 0x281e0b6894f929e 0x222c6e18a5510a1) (w 0x5b445b8923140e 0x30ac53648b790ca 0x16c417d817b14ea 0x2c04334833f027e)) (q (w 0x1efc3e7871f0df6 0xa1428e8b0d0f66 0xc3c40088f701da 0x29c45e413f8c7a) (w 0x18f4401885105ea 0xbec3da87c71116 0x24946698b5f0c3e 0xf1c491888b027e))))))) (q (q (q (q (q (q (w 0x23dc468880110de 0x249a053c2f901da 0x22dc49480a70fb2 0x379c465816d114a) (w 0xf3c1e6866c814f 0x5b670882a6827f 0x14442b983e516d9 0x1f6613482e8878f)) (q (w 0x224a45bcd7d1769 0x2272465c1af1b7e 0x22a445588a31a8a 0x295616d89b8940f) (w 0x29a02ac2db00a9 0xa4c03540a794aa 0x16241138aa70496 0x2a1629484d280d7))) (q (q (w 0x12fa54fc4d906dd 0x12fe2d6897b0f9e 0x164458dc5810ba9 0x272c32c8695168b) (w 0x1a8602586a096bf 0x1e925b6c1df1aa5 0x11d45af4b7f8186 0xabc51b8cc096bf)) (q (w 0x2d7c42e82f7112e 0x26645414b5f818e 0x21940538b5e9703 0x29b46d28cc096bf) (w 0xbec17c885d112e 0x29e0538b5f1292 0x21725afcced194d 0x11f43354bd985f6)))) (q (q (q (w 0x167432c4bf18c8a 0x33346fc86529827 0x89c1254c2b8d12 0x1c9c1a74c598b12) (w 0x85601f821498d3 0x1382653c5970cb1 0xb741554cc184b6 0x33b60da8d2899a7)) (q (w 0x1d1a67ac27916c5 0x190c32282ff0e1e 0xb3c51042ff8c8e 0x33fe1678c148e1f) (w 0x30c2680c2cf0555 0x1cfc43e4d2998f2 0x369406487988e7f 0x2d226aec83f10be))) (q (q (w 0x1b646a34d798192 0x34b401489609a8f 0x210a6c6c2d31742 0x30726bdc8ab1af6) (w 0x4fc6188d290c02 0x36366c68c9c9863 0xcfa6e1c1db1835 0x11dc6534aa99552)) (q (w 0x38c6c682e888ef 0xc3c18488a501c7 0x14841044ca78602 0x27543264d8d809a) (w 0x37266d28c1093ab 0x20825c1cda51705 0x207417c82ab1b92 0x26945394dc985f6))))) (q (q (q (q (w 0x288450889fa9b9b 0xaa46ae80291b9f 0x374e17c82fb0556 0x2e0e4498b8310b1) (w 0x375645782cf10f1 0x19a24efc9df0431 0x25dc3e7829b0b2a 0x16560b986c08537)) (q (w 0x217c0e581b90f31 0x6d40e289fa9baf 0x375e6eb8df5837e 0x37de25885011775) (w 0x1ec26fdc1c71c61 0x137a6fec83f038a 0x27ca708c343068a 0x6e44fe4e1b8a8e))) (q (q (w 0xa0464b4e318396 0x38ee51c86529c6b 0x4e271ec1970f61 0x31841574e5f88da) (w 0x318c6f482ae98c3 0x26fc6034c639b4a 0x13456649bf97f6 0x72c5a44acd808e)) (q (w 0x81a6bccd79055e 0x72c3e84de9809a 0x5cc69486c09cc3 0x1bec19f8c2f02c6) (w 0x1f143e689770e3e 0xd041a284c28f9b 0x72c3d347cd8f9a 0x22346d28d37055e)))) (q (q (q (w 0x35741574d2990a6 0x35766d28d789a6f 0x3ee36c86f501f5 0x1c620c9c1931859) (w 0x318c4474c2d81f6 0x35dc6304c6390aa 0x3186421887d1b4a 0x826bbcdd71a6d)) (q (w 0x20d2010c44306da 0xdb641b88230e0a 0x37e26bcc5891a19 0x2ed26fcc6531b36) (w 0xba43298d9b0abe 0x195a5dac3011c5e 0x194a235c46b0b3a 0x11ae5b5846b1af2))) (q (q (w 0x1faa2cbc5971ab5 0xe9232bc5a10abe 0x26d43144d7985a6 0x58c2ca49b5972a) (w 0x398e2218a268b2b 0x14fc16e81c700bd 0x30c726884080bf 0x372458884cb0552)) (q (w 0x34da726c2fb05f2 0x35744484d37839a 0x1944fe4d5d85f2 0x2f4407e4e658272) (w 0xbec6ae885697a3 0x355c0328e5e9ccf 0x88411389fd02fe 0x397e6d2881305d2)))))) (q (q (q (q (q (w 0x5ce0b98289067d 0x355a734cc790575 0x8ac05e89fd00ce 0x30c4b040678452) (w 0x2c441748b330552 0x1474103496185a2 0xcc3f182851aaf 0x9946494e6b805e)) (q (w 0x9e1df802684cb 0x160a649c58b1ad9 0xdc46d445838b26 0x36a616d8d4e9adb) (w 0x2e4a36fc6150dbd 0x18246d84b93806a 0xede23283b69b63 0x19725a1c5011685))) (q (q (w 0x1a3471d465d8bf2 0x330e30a8cc29c77 0x12fa1a2c345189d 0xe8c03544bf8c1e) (w 0x2f8e3078be280d7 0x37e2552c3c91549 0x14043714c4f8d1a 0x329e653892a8dc7)) (q (w 0xbfa712c6151c49 0xbc56642ff8c7a 0x269e30789a6805f 0xeca36ac6110da9) (w 0x109c60c43b3879e 0x306609f8e50959b 0x2f9a2d2c6110b49 0x185c5a141bb8376)))) (q (q (q (w 0x1c1630787049687 0x1b8a5f3c56f1b1d 0xf2401746e38c12 0x169621185a4805f) (w 0x28d26c7ca111bf9 0x132c42c4a358a52 0xb6c6d48dce8997 0x2a9c011806a9b53)) (q (w 0x50453982ba8047 0x1ae3e789770286 0x25dc2d881db1c7d 0xb6c51041418f9e) (w 0xbdc412886310fe 0x396471b414385e6 0x4d401282470232 0x2fc32c8139055e))) (q (q (w 0x19c0cc8d189443 0xba432c82af1cbe 0x11bc0c280bf1442 0x2f605e8e6480cf) (w 0x4ec5fe86010575 0x2fc51b80bc8277 0xa46bf40bd9296 0x38bc15482ab05d2)) (q (w 0x38a05fc301061e 0x2b62071c3010612 0x184c4bb87cf1902 0x28860df82ae9297) (w 0xaac5088b331365 0x1e724d9c2cf0552 0xcc2714aa78dde 0x13f44734033806a))))) (q (q (q (q (w 0x2b4440e4b338a12 0x346617c89fa9903 0x17842de86a90999 0x35e621c8d789aff) (w 0x10f44178d451051 0x1b2c5dc86609b9f 0x38c4178a7f0faa 0x20cc29e88288fab)) (q (w 0x2e9441787d51a8a 0x1f566bc88311b9e 0x1a2431a84030555 0xaaa201c7d5106e) (w 0x100c41a89051a5e 0x26e472688391076 0x20a42408c648807 0xc3c210843d105e))) (q (q (w 0x1a2431a84391062 0x196c5cc84d906da 0x1f566e4883b1046 0x120467081711901) (w 0x10f4418882f1052 0x208c18784210872 0x1f5441a8b7d106e 0x20ba53fcdc91076)) (q (w 0x1c5438e87730b4a 0x2b4440e8171067e 0xe9429888311052 0x20dc1428a7f0c6e) (w 0x20ec3ea883516fa 0x20ac41387db1b92 0xaa21d2c823061e 0x20e41d2881f19da)))) (q (q (q (w 0x177a1d2c9b90806 0x1b84264820906f2 0x1c6438d87c90dea 0x100e2b981a90e2e) (w 0x20722d2c2f31189 0xb7c38bc0cd05f6 0xabc0dc8e608fab 0xbe441087d50fb7)) (q (w 0x2b2441047d585be 0x328c41d482785f2 0x2e3253fc2df0faa 0x20a45bec5a703aa) (w 0x6a42018e350406 0x1c6437a8513050a 0x2a82201c71b0dc2 0xcfc2018821080e))) (q (q (w 0x2e642e6828506da 0x5c4411830f0cb6 0x31963448df89773 0x20745dc8c81906e) (w 0xb7440f82d3019a 0x29fc41887d51076 0x2f1c24c4bb985be 0x20bc41482130902)) (q (w 0x208c187862f087a 0x207c2e6836d050a 0xb4c32d8b9905ba 0x1f6c410449985be) (w 0xc3c0b8833f0806 0x17341b682851046 0x196c5cc82dd103e 0x2ee453f883105a6)))))))) (q (q (q (q (q (q (q (w 0x65c5c6440385be 0x1f441af862f8aba 0x26541de802b074e 0x207423a84130cb2) (w 0x17341b684990806 0x207c169865b1732 0x20c43ea883b05ba 0xb7c4198bb914fe)) (q (w 0xb7c3ea883b1902 0x126620484d28807 0x394c01e8b810425 0x196c5cc85cd06da) (w 0x20ec16e881f05a6 0x320420182df0faa 0xdb616f87d51076 0xbec44983e110b1))) (q (q (w 0x38c415743e185f2 0x61403380bc8807 0x100c44982f710b2 0x31c1f0894508ce) (w 0x196c4568613014e 0x119c4d0865880cf 0x158c13581f8817b 0x19a0fcc22d18fa)) (q (w 0xe941b6883905a2 0x9ae0a780e880cf 0xe9a1b6c3d31a15 0x2d921d2cbd308ee) (w 0x11435043d38d1e 0x2c7c2ae8ba687c3 0x104a23bc5cb09da 0x23f22e5c35d018a)))) (q (q (q (w 0x360450b468f818a 0x252c61c82b68d43 0x2b323eac0dd12ee 0x244a3edc30f01ba) (w 0x2b4250bc4310856 0x10e41e94a7f85a6 0x226c3ed88d087a7 0x33c5a44acd919e)) (q (w 0x56c0678e3c9733 0xb4c1558ba115a2 0x1b1c1c04ba785f6 0x3b45d346c78942) (w 0x37644ca4ba780ce 0x2ee6444884f1b4a 0x21246d28c771329 0x276a5e3c7f51106))) (q (q (w 0x15bc1428bd517da 0x2fb6187863d10ae 0xa1401385fd1581 0x11a46ae8413033e) (w 0xf4c5f680cd132a 0x1464628842b18c6 0x318406e8bc7009a 0xbec17c84391772)) (q (w 0x17f632d83d10426 0x2124428804d0fb5 0x392452d4bed9086 0x1f6c7224a5b932a) (w 0x31de4ca863d009a 0x9146f681fd056d 0x227418780dd0fb6 0x296c2408c77084e))))) (q (q (q (q (w 0x18f42fe8bb917da 0x196c1e882fb05f2 0x35da2fec067174e 0xbec17c8dd305ba) (w 0x26964d28b28974f 0x34a22fec5fd174d 0x17f62fe82f905f6 0x56a5d3c0cf0fc1)) (q (w 0xaac15480cf1ad6 0x17f403380ed05a6 0x31f66a380fc98ef 0x4e4640c0270825) (w 0x5a442d80cd08d2 0x25041428c7d02c2 0x134215843907a6 0x314449d80dd061e))) (q (q (w 0x327a685c8ef123a 0x24a464fc7db048a 0x22bc18780dd1a16 0x196c5aa804d18ee) (w 0x23bc033891d0856 0xbdc44a4c778bfa 0xaac6dc8ba69a17 0x17f463b887905ba)) (q (w 0x2e9e17b8be48bfb 0x3872065c0cb0271 0x217a5f2c5fd05f2 0x12645644c779a6e) (w 0x31445dc4499839a 0x26541098b1e9a5f 0x126629284991082 0x12646318d2f18ed)))) (q (q (q (w 0xbe417d8c61178e 0x12662fe806717ca 0x2aa214dc6130535 0x28ea5e3c0dd02d2) (w 0x30ca51dc43905ba 0x14941b64be581ba 0x30ce25b84de86db 0x244c4528c511245)) (q (w 0x109c4714c7791ca 0x285e50b88e5142e 0x278c2768d7f0d25 0x33c53146938a4a) (w 0x71c2078c5e9a5f 0x371a0e0c53f0382 0x2694527440f838e 0x103c24c49a58902))) (q (q (w 0x2e9c42d440f8bfa 0x11da24cc40f14fe 0x314449d852507a6 0x21e44778213123a) (w 0x19c32d8499115e 0x17f451d840f0bfa 0x1bc413c820087a7 0x26f416c88950dae)) (q (w 0xd8c62888af05a6 0x23bc026843102ee 0x2474240865b16aa 0x100464984cc88ef) (w 0xdb6292869306da 0x22bc18780dd0e05 0x149427981d506da 0x10c40bb84771276)))))) (q (q (q (q (q (w 0x247410988ef009a 0x17f432d8b551252 0x21e4033840f07a6 0x75415b436d881e) (w 0xc3c06e824500be 0x2d5448e81c1115e 0x24a421880ed0cb6 0x103c1e9836d11de)) (q (w 0x216202fc0670bfa 0x9d6449816904ea 0xbec42c8b831c3d 0x17e02f84d086db) (w 0x27f21e9c2cf15a1 0x24e2207c0cf1672 0x184c5f287d506c6 0x13cc50344778856))) (q (q (w 0x1a243158265194e 0x2ed405f82e90d16 0xc3c180865b01c6 0x38c05f44998426) (w 0xc24462849905ba 0x65c5d740bf80be 0x2e8464e8d2d02b6 0xbdc39f40e385a6)) (q (w 0x5dc2408ce11af6 0x218444e88a3114a 0x388c6704499942e 0x365c63b870502ee) (w 0x12f22feca170cb6 0xa146598971016a 0x862349c177009a 0x21b42408b290d5e)))) (q (q (q (w 0x1a4e0bb8d6d0d26 0x246402680dd193d 0x3202349c69310ea 0x33456881390c5a) (w 0x31f40b08bb708ea 0x36bc489804d01ba 0xf4450b869310de 0x196c07680e30932)) (q (w 0x16243bc462d9946 0x366c32986550cae 0x37b2316c62d1396 0x239414286938902) (w 0x18b443388e311d6 0x328c07680e30932 0xbcc42b449998ca 0x1abe179884e8c5b))) (q (q (w 0x11ae34582f308d5 0x213c4218c5110a9 0x370424c846a8e07 0x5a457a8a7088d7) (w 0x215c026842b01ba 0x28ee43a89191156 0x18b257acc2d067d 0x48c2514b55850a)) (q (w 0xfa404e8913109e 0x28ec5cf8b7701ba 0x8041038017159a 0x1bd43b9813f01fe) (w 0x1c6438e87cf0db2 0x25c419f8c7d0e2a 0x1343238bb716aa 0x1cfc5d489188247))))) (q (q (q (q (w 0x80613c82851b5e 0x22944bb829f15b1 0x8240bb86f11226 0x26540cf820112e2) (w 0x368409180cd193a 0x48e2358a17009a 0x12045de817713bd 0x48c436887510de)) (q (w 0x3272091c46b142e 0xb4c31a8a29081a 0xbcc42042018d12 0x13e457a82790402) (w 0x2edc34482d312fe 0x1abc1798bec8403 0x13450b86470402 0xbc442f42019856))) (q (q (w 0x12045f484531452 0x21b4437861102ee 0x285c09186890402 0x2122091c64708d6) (w 0x2122100cdc105e6 0x2ea4179889d14fe 0x48c471820111ca 0x17c0338499118a)) (q (w 0x314449b4123817e 0x31dc50385fd1232 0x3b432d80e31ca6 0x80664a8ca30426) (w 0x38c1428ded1139 0x238c47588e50902 0x3b464a8ca30402 0x80623a83a481c7)))) (q (q (q (w 0x13b43b587cf14c1 0x21d46cb82190a4a 0x120443382130cb6 0x5dc64a886d10de) (w 0x21b42158ca310de 0x19c09180e310ce 0x27ea05fc0bf00be 0xaa40e28dfd05ee)) (q (w 0x7ec6488db915a2 0x33466940e385ba 0x2fe07180be8247 0x1e02071c9d70555) (w 0x24e21f4c6290b5a 0x159414283e909da 0x196453c893f0aa2 0x1464109891b1c76))) (q (q (w 0x119c49888ed10ee 0xfa602f865b017e 0x1bd43348c39040d 0x103638a87190f9e) (w 0x10341788275067d 0x154414289b51272 0x134109891b127e 0x23b443b851900ce)) (q (w 0x196c05f8b5b1262 0xfa446286470612 0x9d602f80bf1c76 0x1ddc15786fb0da5) (w 0x23b46598219016a 0x19c0bb80bf10ee 0x1be42298bb287d3 0x67c51c82050cb2))))))) (q (q (q (q (q (q (w 0xb345d781d5055e 0x22b40aa8df30b9e 0x3b4180830f05d6 0xfa449f804d1026) (w 0x246c476842b0902 0x2fc43b806702ee 0x6a44b8440d80be 0xc8c147446b84f2)) (q (w 0x169c1ec85f1165e 0xd8c5ce88ad0d8e 0x204c49c854d18a2 0x21dc28c804d0856) (w 0x3594240893111da 0x224c04585930392 0x134324840d08d6 0xfa449f89310a32))) (q (q (w 0x246c476842b0902 0x249c02f806702ee 0x22e05f887704ea 0x231417982f11195) (w 0x17c32d86490116 0xaba045c0bf04ea 0x1c5405a8477041e 0x10ac109833f1552)) (q (w 0x22b406e830f11da 0x2fc48d8067059e 0x9d665d8994841f 0xa04107816910b2) (w 0x305432c88b31126 0x19c71d893f08ce 0x83e02f808b017e 0x91456c8dcd1651)))) (q (q (q (w 0xfa618780dd0647 0x12040338cff115a 0x196c5ad820f124e 0x23b4033891b0856) (w 0x2f4045c08b017e 0x224a05ec0bf00be 0x83e1808b2f05ee 0x9bc44981cd18b1)) (q (w 0x1c7c107833f05ee 0x7240d7849f0eee 0x5dc2408e0308a6 0x17c32480bd124e) (w 0x19c48d842b0cb6 0x83e04580bf11da 0x2f417981af1c05 0x196c05f805f0c92))) (q (q (w 0x17e10788c50116 0x8656e82dd0041 0x21e449d8705115d 0x2f629e8cae8117) (w 0x337205fc28110e9 0x16b471a420f8d12 0x9a40748aea881b 0x9a6169815b010e)) (q (w 0xb4c5cb815b175a 0x22c4a044779742 0x399c4d38d768117 0x318c5dc830f01ba) (w 0x19c17c82fb18c2 0x11dc010808b0c7a 0x22e03380ed00be 0x25dc4a58b7d056d))))) (q (q (q (q (w 0x84224cc71501ba 0x122435387410ae2 0x29cc151869f090e 0x2b642d58c2f0542) (w 0x252c0a086f50dc2 0x1c6438d89770f9e 0x58c01742118e2a 0x1c542ef833f075a)) (q (w 0x276c38389770dc2 0xa145c681d5056e 0x1dec72387cc805f 0x19343e287cb12ee) (w 0x2f542d385b1005e 0x144c2b789bf01ba 0x34a41428bb9061e 0xbe417d8e6718c2))) (q (q (w 0x17c01084930c7a 0x196c1e8806701da 0x58e2898210805f 0x2c7c1c28bf50951) (w 0x11a4066813515c6 0x5840b4885b132a 0xa141878163067e 0x24744a08933115e)) (q (w 0xbc48588db102a 0x11dc1e88021087a 0x14c432d806701da 0x35da010c05f0116) (w 0xbe43c82f905f6 0xf45c040218042 0x845418b1f0423 0x3b423b808b0a62)))) (q (q (q (w 0x2bba010c05f00ce 0x296c428408b85a6 0xeb60fe8dec870b 0x318418789a50709) (w 0x18f417c82fb1772 0x378c4ca438580ce 0x18043ed44779b4a 0x91415b82bb075a)) (q (w 0x109c240830f075b 0x21e448e88af01ba 0x22c1e883851252 0x19c32d843d0042) (w 0x29a4074402180be 0x7c4fb408b9be6 0xe3c1c480a900ba 0x1d2425040a986aa))) (q (q (w 0x6e444843858256 0x328c01043899692 0x56c1348de48a9b 0x56e1698ba1174a) (w 0x347c49187051149 0x10f429e80a884d3 0xc3c45b8e2e8b63 0x58c19f45cf8602)) (q (w 0x24946d78921114a 0x200446888f7194e 0x17c632d83d11226 0x2ebc0068d9311f9) (w 0xbdc43e8b39044e 0x38bc3f6884305d2 0x10f40108301061e 0x120453b45fd80be)))))) (q (q (q (q (q (w 0x184645188ab1152 0x235440481631259 0x1c144cd88ff122e 0x9145b04163850a) (w 0x246449b842701ba 0x17c42fe861102c6 0x56c1e8854d176e 0xdbc2d8865b087a)) (q (w 0x91603380ed00be 0x58c49b81130711 0x9a40bb85cf0c22 0xd441ab89cb0cb2) (w 0x11d406689950826 0x843248da3048a 0x10f40ad83d10a9a 0x17c1b785b10cb6))) (q (q (w 0x17c107806701da 0x12041f441138042 0x21bc4368861084e 0x2e320b1c65b07a2) (w 0x10f45b3865914f2 0x364c2b08b8c841f 0x38bc1748265041e 0x17c32d8301061e)) (q (w 0x18bc1d3420f8042 0x941a8865914c6 0x3344ca81390826 0xcfc0b08bb708ea) (w 0x244c6d788a50932 0x44c107802116ce 0x10f40ad854d02c6 0x91603380ed00be)))) (q (q (q (w 0xd9c2d586451905 0x35843368a4f0256 0x1c743a887cf0ee6 0x1204142899b0e2a) (w 0x227c44d88ab084e 0x5dc02f83711146 0x98414e426980ce 0x22240cf824f04a2)) (q (w 0x11ac4b880610aca 0x23c0238bf914f6 0x5dc2898c2f1862 0x24543fe88cf050a) (w 0x5043e789770e3a 0x1b8438c86f50e2a 0x1a4c142899b0e36 0x3741d6424f850a))) (q (q (w 0x93a128c4270902 0x9a412889190a4e 0x13645b3820f048a 0x56c1e881630226) (w 0x8403380ed0cb6 0x8602f843d0a9a 0x2a32089c4810645 0x1db4010415b969a)) (q (w 0x109c089402180be 0xbe44a2411381ba 0x2512107c02102c7 0x83e010820f06da) (w 0x246a122c1bf05c5 0xbdc466424f8226 0x946010820f08ce 0x1faa130c4271355))))) (q (q (q (q (w 0x16944498227844e 0xbdc4498dbf0392 0x8408f820f0cb6 0x36cc62441c984a2) (w 0x15743d1840d1272 0x168444981970ef6 0x100c4fe85130992 0x15941a3835106ae)) (q (w 0x24fc5718877033e 0x33467f89950cb2 0x6bc42c89311c76 0x8410786490392) (w 0x196c190425180be 0x9441078649035e 0x6be01081c910b2 0xd544d08d7109a9))) (q (q (w 0x8402f820f035e 0x72627d840c835f 0x2b444ca8cbb05c5 0x216417b88b884a3) (w 0x6bc03380ed04a2 0x94610780210cb2 0x2b6a127c24f124d 0xae415d81e303c2)) (q (w 0x944233824e84d3 0x22b4309830f041e 0x93e0108067035e 0x184c187811300cd) (w 0x8601081af115a 0x28aa033ccb50f65 0x1c3e841af80b6 0xa762c08d0c84a3)))) (q (q (q (w 0x1872190cc790bcd 0x6ba191c5150852 0x209a0d7c2db0a8e 0x39721b6c83b0e2e) (w 0x292414e438994ba 0xeb634686531b36 0x242a1a2c345098d 0x210a1e8cbfb0c7a)) (q (w 0x13442443e9859e 0x233c3fe89d28807 0x12660648d8288d7 0x3742293c9d9168d) (w 0x11b403140c98192 0x8b41d3817f011a 0x35443bf40638452 0x8a62808c6b0352))) (q (q (w 0x36da235c8f308d5 0x63c1eb446d827a 0x144c0d4820287af 0x158413385c88a9b) (w 0x194c2ae83a684cf 0x169633a85619b36 0x38d22e7c0b51555 0x91415545f18f46)) (q (w 0x19f42d24245855e 0x12842d38a188b4b 0x140c27045fd8bba 0x18be69382a88c23) (w 0x1a4e69682cf0fc9 0x16362c685390bdd 0x24ba357c61917c9 0x1b1e611896f0b02))))))))) (q (q (q (q (q (q (q (q (w 0x1b4e1d385811249 0x19ec27584e90719 0x26bc31144e9859a 0x2e142c088908df3) (w 0x346440b4705984a 0x12383c0070016 0xbe46eb40058546 0x4d238bc1fb1a62)) (q (w 0x131238dc1370142 0x211238ec2390476 0x218a39fc2fb05ea 0x224a3a4c87f0e1e) (w 0x37420d416382c6 0x21e417c885e8f03 0x32e2091c1630246 0x2c1c5d141638d0a))) (q (q (w 0x36f413a88768f8b 0xbe443c41238246 0xaf430184e684eb 0x1d643aa870b0d96) (w 0xbdc42c44e78c2e 0x2102385c1231126 0x342a3acc85b05f2 0x1d66091875905f6)) (q (w 0x1f362c587f711c1 0x19f416e80e31935 0x338a071c7590e16 0x1c2e1f284311646) (w 0xca424785610ce5 0x158633e8ca30b4a 0x38c41f82f710bd 0x7bc58a40e38246)))) (q (q (q (w 0x169617d88568247 0xaba3acc2fb1129 0xc0418188c5081e 0x38c48484d0881f) (w 0x1fde21389268fb7 0x137451f85650ba5 0x8740f389fd09b6 0x231437e86ed019e)) (q (w 0xa843608079048a 0x11ec3008603053e 0x2ca456c82b712ae 0x25dc3a88be50dc2) (w 0x1b6c13782770512 0x109c07c8aa90dae 0x3b448d861901ba 0x23644838811046a))) (q (q (w 0x249c0bb867f127e 0x6fc20787db0d02 0x134443b870f115a 0x2d4122421d81c6) (w 0x38c076870f043a 0x3244071421d90ee 0xbcc42d440f843a 0x8d408f8d7689b7)) (q (w 0x103c43c80e31bbe 0x166e2cd89c2881f 0x103a2e9cc250ca5 0x38e071821d0a92) (w 0x265210ec29f15cd 0xbec420829f8e2e 0xd0c20d440f85f2 0xa7e14f885a8687))))) (q (q (q (q (w 0x103e207889505ee 0x15261e78d850b71 0x10a430486f90dbd 0x10c1a583828df3) (w 0x1f6e09e884c8697 0x182c1b1850909c5 0x20466dd867a9013 0x272a413c189014d)) (q (w 0x1fdc41c484d8d02 0x34523fbcb571236 0x226e043832d029e 0x22ce0fb8ac30711) (w 0x22cc57e85c717bd 0x72c1ea83a715e6 0x3424780e90056 0x33403d807f00fa))) (q (q (w 0x2b44225821307a6 0x19ec1ea89669167 0xcb40a9889b001a 0x22cc0c743d58106) (w 0x22ce1e9844b07aa 0x7de1608c4703ed 0x1c004817f1165 0x22de19582d105a6)) (q (w 0x2c0bf8af30711 0xb4c1e980cd03a6 0x22dc195832505a2 0xb4416988b29173) (w 0x205a459c8b91b4a 0x5fc4268b0905ea 0xcac19288b3030e 0x47409b417f865a)))) (q (q (q (w 0x9c1af84730657 0xc9406688b702fe 0x145c48a417f865a 0x3694064877486bf) (w 0xe2423a832a8eeb 0x54419286630142 0x2863ba803d019a 0xdbc050896d09d5)) (q (w 0x40c13580cd15c6 0x2b405284e88143 0x19ec2f2867682a3 0x123c1e981510a96) (w 0x63c05280ad071a 0x9ac21e80cd15c6 0x1a5a0a8c0a10206 0xcae23a84731222))) (q (q (w 0x226c1c6800900b9 0x1f42e085e90bca 0x65c1238bda8013 0x1a5c4ca8659026e) (w 0xcac20980a10012 0x2bac166867b0cee 0x53c0be814d02a6 0x261e980cd15c6)) (q (w 0x17633d832b0ced 0x544209848f193a 0x260668ae30012 0xe4c1c5852d06dd) (w 0x1a5c05280ad00fb 0x4bc64e8b1107ae 0x334571841308ea 0x29608e871a8143)))))) (q (q (q (q (q (w 0x284081818f07fe 0x334571832d064a 0x5640fb82cc8143 0x29a41ea8131155a) (w 0x172056c087065a 0xc941c4405d88d2 0xffc056848f00ba 0x11d40e583a7004a)) (q (w 0x265464e847308d2 0x2b656880cd1a02 0x2b43f082f513d1 0x36941c440ad88ea) (w 0x1741928475015a 0x33464e8469091e 0xb340128a22815b 0x54c0ac815d0262))) (q (q (w 0x2b4041832d00ba 0x1764ca80cd193a 0x1e9a056c4331069 0x37ea081c7b909fa) (w 0x6643e2412f8a16 0xe2419282e914d2 0x2b0c0c78ab28263 0xe401d807b0106)) (q (w 0x4c46d280c9001a 0xb4402e80cd132a 0x2fe13c80be8193 0x4d2098c14d0239) (w 0x20c59a811d02fe 0x4de02e80cd001a 0x1df43dd88f90c45 0x1ee40818a1d16b2)))) (q (q (q (w 0x1dd401d8afd0f4e 0xd441a3800d074e 0x67c0e5813715c6 0x3341c48da5132a) (w 0x4de06482d105a6 0x340f9802505ad 0x2cd4045806302aa 0x265417482eb14d2)) (q (w 0x3340648137064a 0x18e16882cf00ba 0x265424c8b351c41 0x18c6c58389064a) (w 0x26050800880c7 0xef41e18af10272 0x196416882d3019a 0x1741d286550d02))) (q (q (w 0x4740128e328117 0x2bc2050c1350272 0x195434082d30012 0x157c5a880a1074a) (w 0x196416883a70b12 0x33402e89950116 0xcb405286628013 0x74c0058197059a)) (q (w 0x28413580090056 0xe9c2c4855f16a2 0x265432c83a50116 0xb44167805d019a) (w 0x2403184d08013 0x17606682ab05a6 0x13cc27b85c10aa1 0x22e01c8e2880c7))))) (q (q (q (q (w 0xddc1b381df00a5 0x4463c82bd12b6 0x37407c80fd0686 0x122c30582f5063e) (w 0x128c3d9875112ee 0x1a9c35d872d0d82 0x303436287110eca 0x52460187bf0d66)) (q (w 0x1dcc0bb8433093e 0x2c42f340a58f7a 0x3e407e80110176 0x3262198df08163) (w 0x2e4a08ec27d0a99 0x4de20c841701c2 0x1dec4d882e70c3d 0x12045a0414d8a26))) (q (q (w 0x54621a8b2c829f 0xe9a0aec7010991 0x143c6cf417d86a2 0x7de1678a5682ff) (w 0x2072123c5a91865 0xc7e17b82d7932a 0xb5e17b819f05ad 0x2bea195c7b70c39)) (q (w 0xe341c783d90842 0xd0e0688ac2865b 0x1a344f58cbd094d 0x20721e9c46707ee) (w 0xf5617d88211bd6 0x35415085a91b31 0x36d44ac895f01b2 0x25ec37a8b610572)))) (q (q (q (w 0x141c38a871912ee 0xffe0bb870a87af 0x134617482670ce9 0x1932274c7270e99) (w 0x3742275c63f0ad6 0x97c60d454d819e 0x77c5b08b43057a 0x16a60ac82ea8ad7)) (q (w 0x12722f2c50d1bd1 0x278a24ec74b07de 0x1f344e746638802 0x170469a470b8a6e) (w 0x1c6e14382068e23 0x16be2d781dd09c9 0x7a41a787290dd9 0x1d3617b885c8e97))) (q (q (w 0x2a8444b4775819a 0x1dd623387750f8b 0x19523e6c7010985 0x119c3ba884d8d02) (w 0x189c3db85de8eeb 0x57430f489b8502 0x1a2c731415d8a1e 0x6740f6887a9167)) (q (w 0x182c0ae819f0352 0x187a0aec8b3128e 0x328c4a347cd8f9a 0x24f425884fb0f9a) (w 0x24d448f815d0b46 0x15942c4855f112e 0x313c4a183570f4a 0xd1c1aa8351074e))))))) (q (q (q (q (q (q (w 0x10dc3ba84670826 0x119c42684670cb2 0x168e06e891482bb 0xf6c34e80450701) (w 0x37c57089d30d82 0x12dc6da82bd04be 0x139424186030972 0xd8c71288091606)) (q (w 0x116290860b03be 0x34421edc19703a5 0x1e5a3bac47306a2 0x14134436b86d6) (w 0x25dc3e484c30036 0x36c430f87b30f6a 0x1627e84b10c1a 0x106420b80d709e9))) (q (q (w 0x15bc28884c284d3 0x7600e888e89eb 0x2ad449180a70159 0x88c34685a0815b) (w 0x196417686551b12 0x1f363d9862685db 0x1ee2032c0650195 0xabc065c1cb0372)) (q (w 0x2136065888e9013 0xa40638d050f71 0xa616982a90556 0x215438782f7111d) (w 0x2ebc1118b509167 0xbcc157888f1182 0x17442a880b05ee 0x213617b884c916f)))) (q (q (q (w 0x22de45b805d10aa 0x24f245cc2f9111d 0x2b4445948cb916e 0x104432c48b3859e) (w 0xbdc44785990376 0x33c06687b910aa 0x1ee20ddcd59055e 0x32c15780cf0492)) (q (w 0xbdc179888f1182 0x33341d34249823e 0x195432c8d7d0d2a 0xbc44cd88c10602) (w 0x11d4404888f04f2 0x1c7c1248855019a 0x6ec4968df10f7e 0x181c0538835015a))) (q (q (w 0x196c24980291272 0x2b645988731196 0x3340ddc8091171 0x24ec124c2fb10aa) (w 0xaba056c0ad1167 0x2a4449c48b9909a 0xd1c26448cb8052 0x19641268ae2919f)) (q (w 0x24b46c6851711d2 0x67c6ac887304f2 0x20241578d01111e 0x1bec3e488b910aa) (w 0x10b446587bf0f6a 0x6ec49d8467122e 0x24e449e80ad1246 0x2c4441a41bb8052))))) (q (q (q (q (w 0x26dc49b41bb8376 0x223c59c8a6b0602 0x1c7c17982f71182 0x145c49d861f0f7e) (w 0x5a455a892d05f6 0x67416082e8849b 0x230444789bd0446 0x213412682f305ee)) (q (w 0x1ee4056892310e6 0x20d40668855019e 0xa449c81bb018e 0xa41678a108053) (w 0x22dc0dd80cf0f72 0xba44d982c68053 0x6ee06782aa815b 0x2e4c39581db1755))) (q (q (w 0x11541d9424d86ce 0x19942d5849f0942 0x50618d81408583 0xb1e32084550c99) (w 0x223a2d5c7790cb1 0x56c42a464185e2 0x1964320815b9276 0xbd442a893b08ea)) (q (w 0x190646082f31182 0x1ed43e484bd0991 0x15443985170c3e 0x183421d8413068e) (w 0x202623380291152 0x24f432085611165 0x29b22b0c61b049e 0x340c56c40cb8196)))) (q (q (q (w 0x1ecc41a8977085a 0x24b44a6818b1012 0x15941878917074a 0x19640cf8937127a) (w 0x11bc4ca83ad0d02 0x22a408f80cd1492 0x24ec01485611272 0x98c50d43ad8492)) (q (w 0x88c0ab833500fe 0x1a042ce82ed1672 0x195432c8bef0f72 0x2f1423380cf054a) (w 0x24ec2b08029048a 0x32c1d686410492 0xeb442a82f7111e 0x32e06182ae80ff))) (q (q (w 0x24ec32c82f70039 0x2f2c474401d8492 0x177c1b7803f068e 0x1b8410484c9078e) (w 0x21cc2a586fb0f92 0x6d43df87b50f76 0x24dc3dc818b1a36 0x2f4c2c0892d129a)) (q (w 0x24e403f8923074e 0x67c44785650ac2 0x56c01488a9132a 0x24ec00e88550cb2) (w 0x42c17141578492 0xef409c841312ba 0xc9c5fb415b8786 0x9434a82e30272)))))) (q (q (q (q (q (w 0x55c6be8581038a 0x2654568815b074e 0x196400e8855019a 0x1584014880b0caa) (w 0x1fc32082491276 0xbdc113888e803b 0x11c423a83a710aa 0x1904124893b003a)) (q (w 0xa633e80a6803b 0x33a203fc43f1c55 0x3141ad41578cfa 0x56e55385ba818b) (w 0xba46be822f0f1d 0x89e042800b1352 0x36c2117c2f70fd1 0x67c40387870aee))) (q (q (w 0x1a4c4ca8d8b17fe 0xc043f9802d0e0e 0x1924561881b049e 0x1c7c01c803b059a) (w 0x16cc695866b0f7e 0x2a443d987cf0cd2 0xc0431e824f0c0e 0xec561881b059a)) (q (w 0x13dc40542498072 0x169c17d87b10492 0x2a443d987cf0cd2 0xc0401e825116b2) (w 0x93c31e87ff0c0e 0x206c0058007059a 0x92601c803b1586 0x2c5c21089f3101d)))) (q (q (q (w 0x187c3108b3109f2 0x1f94303803d006e 0xec63f824884c7 0xec63f42498072) (w 0x82c0e942ed8072 0x7ec1adc995074a 0x1a4c005800708ea 0x721b7c249102e)) (q (w 0x358c40387e90dc6 0x15943ae858b0b26 0xe9632c86550ad2 0x11c41d38d4b045d) (w 0x25cc40783a50236 0xdbc3d881690d26 0x205c176825116b2 0x93c18080830492))) (q (q (w 0x206c0058007059a 0x2c2401c803b1586 0x1fb4042808300f6 0x92619982cc845f) (w 0xbb640b82f5045d 0x1fb400482f30f61 0x1c3d282ed045e 0xec01c82cb0016)) (q (w 0x196c12440098fda 0x20c01d80390012 0x8bc17287ed010a 0x1ffc21487f48013) (w 0x135c097801c845f 0x4be27c858b19b6 0x187c131815d162d 0x22a124c0090c1a))))) (q (q (q (q (w 0x203a131c0c705b6 0xd5470d88070a1e 0x13e401e8037071e 0x1084124822f05db) (w 0x926004860d0c3e 0x9245318a010ffd 0x24306800b000e 0x298c21287fe8493)) (q (w 0xdbe00580070667 0xf4c1ec8a67101d 0x159426183470716 0xf401b84b10cb2) (w 0x196c23387bb0dc2 0x10843da87c902ba 0x203c1ec8216874b 0xec01b82310716))) (q (q (w 0x228427b4217807a 0x85c1a8803d0076 0xe9440586590aca 0x119c3dd86e10842) (w 0x1e3a10bc24906de 0xd541c583f117a6 0x119c210803d006e 0xbb428b87e48463)) (q (w 0x10841188807042e 0x1ec210bc22f06de 0x43c0c2822f85f6 0xdc01c8421018e) (w 0x85c40b80070016 0xccc005800716b2 0xd6a10bc00b000e 0x203a118c00b000e)))) (q (q (q (w 0x1ab40bf880b04da 0x26540cf8ac9100e 0x1ed43e4803d0076 0x2430682170c42) (w 0xd1c11888170e0e 0x352c58442498826 0x205c383878f05ea 0x92423a84730252)) (q (w 0x98c08780a7031a 0x1ec01b8039018e 0x2430680850106 0x3e424a84188253) (w 0x1d44004860d01ba 0x9263df86b30f66 0x63a136c56f0bad 0x63e094808300f6))) (q (q (w 0x2c003830313d1 0xefc3c742ed8012 0x19ec34b85bf0272 0x104c18787a50cee) (w 0x186c40b845d0f62 0x20c247818f0602 0x114c3ff8249016a 0x94430682170c42)) (q (w 0x1c53180090252 0x20c59543338016 0x1e3c2c4806c86b7 0xd6c09c86590786) (w 0x1ec0c782ed0666 0x1ffc12480b508a6 0x2430682170c42 0x1c531812904a2)))))))) (q (q (q (q (q (q (w 0x2ea0c7c3010016 0x4435186cf024a 0xa84151849501fa 0x1fcc0168ad91652) (w 0x298c3ff800901ba 0x9240c7800b000e 0x25dc0038a630ffe 0x1efc35987b30ea2)) (q (w 0x2c09482510c42 0x63e004860d042e 0x29440b822706b5 0xc04181830b1612) (w 0x24042808300f6 0xcfc12986c0814b 0x25405282b71cd2 0x127c251801108f6))) (q (q (w 0x255c13080f901fa 0x1fe401680dd02ee 0x25dc0038a630fe6 0x1acc38f87b30ea2) (w 0x18843de87730f7e 0x85c005812904a2 0x1ffc0c780090c1a 0x4a606687b0814b)) (q (w 0x130a0a7c14f0011 0x3e20c7cdb10036 0x1acc008824982ee 0x183410b86210f7e) (w 0x143c2ee42538012 0x2c94097840e85db 0x40c3f2880f06aa 0x1c27c850b0a06)))) (q (q (q (w 0x264a081c4d90016 0x1c3d28009167e 0x1e3a097c3010016 0x203c585857f07e6) (w 0x254251832d08a6 0x265c1c681750126 0x77c3f282530a82 0xd54097825b09ba)) (q (w 0x25ec01e80370ff2 0x11e41b887bd0ee6 0x256c08184190906 0x1c5318751029e) (w 0x37430d80a50896 0x85c31087b312ee 0x2c12880090c1a 0x19dc2f4867a825f))) (q (q (w 0xcb601e8037071a 0x15943258cef102d 0x151c19683470986 0x128c2ee8453101e) (w 0x179c0ba8093012a 0x96c15984dd132e 0xc041b880090ff2 0x2c2049c7e50962)) (q (w 0x1b3c07c84a3024a 0x1d9c3518595012a 0xa841518c7904be 0x24c15e89930c02) (w 0x201c2b584b104a6 0x1fe40168103025e 0x1dcc3e4897b0fe6 0x1e943dd86e10f7a))))) (q (q (q (q (w 0x1ed43df86b3029e 0x120c23c895b12ee 0x186c052844b0832 0x18843d9875101ba) (w 0x24306821704a2 0x24e005800714c6 0xf401d853509e5 0x361c020824c8163)) (q (w 0x24c40580b10fca 0x1acc1b887f3005a 0x120c4ad89770f7e 0x186c052844b0832) (w 0x18843d9875101ba 0x24306821704a2 0x24e005800714c6 0x243f987f91b85))) (q (q (w 0x78c058880a8207 0x29d43b340b18012 0x40c3f280b104a6 0x2b6415b82a10546) (w 0x25dc3df871f0126 0x29422584190906 0x1ecc3a880dd0c36 0x183410b82510c42)) (q (w 0x2c0038a630012 0x24c0bb80fc8127 0x18843df86b301ba 0x183410b8a6304a2) (w 0x24e00580070012 0x37404980b50491 0x1efc359800714c6 0x85c00582510c42)))) (q (q (q (w 0x161a049c0090c1a 0x13459e40b1839a 0x24e04987fe8207 0x1c1a092c4730f1d) (w 0x4e43c7823100d2 0x4240314069824a 0x1a43d882f713f6 0x202c57e82ab0216)) (q (w 0x1fe401687e5008a 0x1fd401e803b0fe6 0x31c05287ff087e 0x1d444bb8093014e) (w 0x1ef439b87b312f6 0x1c53182170c42 0x24306861b0016 0x434568818c80d3))) (q (q (w 0xe4063806905b6 0x24c041807b006e 0xcd41138b2a80d3 0x20c23386550d02) (w 0x24e00482b1010a 0xac406682450e0d 0x2c11780ed0012 0x2c240038093102e)) (q (w 0x1ffc3d98977043a 0x20c004860d0c42 0x85c034807b010a 0x20c08d40938c36) (w 0xcd4031880a814b 0xbac356824316a6 0xd1c5a587eb0f1e 0xac401e803b0826)))))) (q (q (q (q (w 0x67c0528d4b0c36 0x27ec5648807055e 0x43c0c287b105ee 0x2430680370072) (w 0x1c034843b04c6 0x24c3ee80c70016 0x42603d80850106 0x352c08484650f1d)) (q (w 0x1c3d882f713f6 0x43c0c280a50016 0x10ec06380370072 0x377403480930fba) (w 0x31c08781850f62 0xe404987dd0876 0x1a401b800b000e 0x314455b87dc80d3))) (q (q (w 0x24e03488130012 0xf401b85430721 0x204a052c0691026 0x204a084c06915aa) (w 0x204a086c06915ae 0x1ffa08dc069130a 0x46c092c25118a2 0x1a0c08685430fea)) (q (w 0x4245e4801d0fca 0xf403488130012 0x2c092410d8016 0xb7c409411b8012) (w 0x743f2812500d2 0x204c00481091792 0x434005803d00d2 0x43466e87f4821b)))) (q (q (q (w 0x43603488130d06 0x206a092c52b09e5 0x434034812f849e 0x1434279880a821b) (w 0x53e27c803d0076 0x4260348109025d 0x4be03484411025 0x4540458c110319)) (q (w 0x1f740978aa305be 0x20c03d80370072 0x1a412787a51026 0x17f2045c00b000e) (w 0x1b6418086e10ede 0x5dc07e8c7d0db6 0x2c00387a507ca 0x2406e8069049e))) (q (q (w 0x1ad42ec412f8856 0x359c33a84790b4e 0x2c00387a50602 0x2430c8069049e) (w 0x5a409483b682eb 0x15bc0ba8c7d02c2 0x278c3288807102e 0x4bc401868508ca)) (q (w 0x314406e842b1016 0x1e9414280090ffe 0x434407851f049e 0x1c04587f5009a) (w 0x4a603488130016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,90552815720601945945127460015348690887495822235271174),(4,1105974),(9,10920940892388331929605),(14,1884262),(16,69827042222167),(17,626468691170166277785617924245),(19,125357748953229),(20,9482766001496665563254),(23,16912810024),(25,13208400238713586335751),(34,2194789559266896381096805518462250216257772711245125066758),(39,9740061028098951421956),(40,49186790657690541945617043362045624329),(41,9740205152083120300036),(42,14496899225),(46,17114259613),(47,13422813304),(49,631424381959782739940690165926),(50,990887036516016261),(51,113945612425733335698653254),(52,1106041),(53,124826276879664029095944219),(60,14942214005766452543494),(62,8892303535410215682184),(63,1031434828875374745),(64,139104395952301),(68,34156213156227836159590432),(69,1105944),(70,95668115996806),(72,12986944728738331500553),(73,77379554098212016862339113),(78,129660245848911147956273160),(80,544755279365331172319833596052),(82,1085486271412379783),(83,139653010366582),(84,70126147119322284827148440),(85,105015240040582),(86,1035932380450717879),(88,129207985799341),(92,84628054184646193965113349),(94,140754200338633),(95,131952670023725),(98,990910679035879557),(100,113643491687321268010688537),(101,11007107205),(109,1764762774112797123438590556241924),(113,140195785932825),(114,14462634679850527547410),(115,10256777044239291965458),(116,10604445847),(117,12215107735),(125,8539350060384003834902730238009352),(128,139103926198300),(129,732891939128613175295111102489),(130,17181941931),(132,16174620807),(134,1974407),(136,1441221707330609184),(137,38387748641262868523048985),(141,684621367308001321),(142,10920981453922304860198),(144,12986944728738331598869),(145,9408924972108949676201),(146,1121528813870170278),(147,128657692524572),(148,8707836093023785115689),(149,12986944728738331992096),(150,121506639339669),(151,2738405102377504373358967298138120),(152,12483567771),(155,56826890396706565481745107194235699216),(157,945879886451055117350778183711),(159,210015244378174),(160,124826276879692066642583593),(161,102257265975320),(165,130869688240410236721250326),(166,15532703507747539623977),(167,74224081903657),(168,13872496543862459277337),(170,10403119255),(171,1148557009912447200),(173,10884146518071693852718),(174,139103322054782),(177,140204444491960),(182,101166412365910),(185,1441214007326482449),(189,1947304454500553425822304321011718),(190,15705120965),(191,107599010176718108034105380),(197,1693419987928916023),(199,881449881962199249174848618501),(201,6004321182859828938082193601011720),(205,855786745819848854),(208,89464347821972611783745544),(209,13134568226422339739683),(215,1085478022726099097),(219,206718655995932),(221,1507461),(224,136904567087273),(228,13577375657532226052141),(231,129757741424773),(242,10846928735012546469922),(243,10847144907794660253730),(244,10847144912193109418018),(245,828762948092846232),(249,69822365989273455750676614),(250,819750800968704165),(251,125906363687060),(252,584378731420946396319946408099),(256,16980418717),(261,16979959965),(263,16912474232),(264,127008962584775),(265,1638599),(266,8560081976655523119113),(268,106389641527148872540430368),(269,2231322579063310946032723608133657),(270,1396163717200535577),(276,37782732347126299540922406),(279,89070911914109),(281,2576145827663652890332513010057222),(290,1116992774757089428),(291,108203214796076295335501894),(295,1040504),(296,89070643503128),(304,106390158035981836828803097),(306,100067035119783),(307,131957436235947),(308,3813588059175486950821526881412918122066788356),(309,10805772439),(310,111225787599531549473415248),(314,138549739757608),(325,2271823009066154195719340926566406),(327,1085464828586475654),(331,13872496543861586862121),(332,1085464828318040198),(333,1022608598670229541839668994103),(334,9335137999113048784924),(335,138549807513628),(346,71946574860353840919886549875855400968),(347,1396149973036613654),(351,3691774914281344386526094347763736),(352,263409273149521362555373835053533545366851609340133382),(353,9187451440589568508040),(354,828762947891413055),(355,1711436585126076507),(363,83565903912984),(364,15237542081323072151622),(371,13134617770966043172905),(374,111225640025578959595503664),(375,70729171052472615723876506),(383,38387933023129165652918300),(394,11437512782895236112425),(396,14093884494345543311407),(399,90170154393624),(400,8377608224055609565222921832546308),(401,13872496543862459392073),(405,1661894790872891480),(407,139650796044470),(408,1058441031329284259),(417,1148520721598955543),(418,484579372508107798630940965591815636959236),(421,812120101089506727971535396869),(423,1459208065542299652),(425,132506520756425),(431,1026887242541088809),(434,179226167279687),(435,179227241021511),(436,2576170576490284032236265043787782),(437,13540234422471194910724),(438,138553834274840),(450,7870446469858007073151727343763472),(452,16912957612),(463,14942340130748496445506),(464,107598567396306946577735716),(467,1917132),(473,18445188629502782599727253331441336326),(483,13577312600539970215981),(488,1720513604644421711),(490,761191908298293272),(491,29322781706530801847094376399726440317334025535494),(493,8412490009117648527492),(496,1582208708279871308746537518120969),(497,1153061159563534462),(500,833258850265514012),(502,12396644407632368042000),(503,12396716465226405969936),(510,594281344819634413499311063176),(511,7464560636517119263734297530859545),(513,7379400213567558066185),(514,129757741818020),(518,111225861386504545709629485),(519,16912842921),(565,32039855021072293331976208),(566,10330573032681254363156),(571,123156913430624),(581,12913288357382577635358),(583,15034212510),(584,17047478430),(588,15369216133),(590,533621239635716111398738961430989110509584),(606,1212453),(607,124826276857169123924820030),(613,1116993323170463772),(616,9445881515601101832379),(621,138548935098427),(627,103669447779559916049842198),(628,2761029),(629,1711436585059000412),(634,107599010140682713744089156),(659,9408911437119804899483),(676,311994743918519630106273644550),(678,1417349),(683,15237560108917264834610),(685,126941712560545388294848554),(705,132507057365116),(710,77380144857962414540955849),(714,14462598659850205601798),(715,9335119983066949713964),(717,125905692557461),(719,106389641527147773028442129),(721,1026875694313054231),(722,131951865340016),(724,122608298713247),(725,16980476138),(727,886400735609443500037578809385),(728,9187509983536232071320),(731,13503521126143666995246),(732,13503584177088541573166),(733,13503584176538450182190),(740,1080995317913796782),(741,1031445275443667077),(743,45036951361133516375138326),(744,37783396461468940426248280),(745,140754468315248),(746,139653681873022),(749,1148522920890466438),(753,732933349856151993009649819686),(754,89464311009550906924777497),(755,1860053724232958002),(760,15495773989154035900461),(761,77380661380310575825158317),(763,9445818460807668302000),(766,500954135311920854818591356039379395412000),(770,12349374617),(776,886401642488316187993707397158),(786,1693419987928932440),(788,108203546837467422882717769),(790,131951865233467),(791,139650326143102),(797,1139547611097276585),(811,72544293960501566587109532),(814,108203546882503969046519846),(816,13208440776058035019814),(817,1153058409308528837),(822,1720444884026638398),(823,812122821726039217393512292360),(839,990910678767444101),(844,14351864145614343290884),(845,14352044320389790793794),(846,14499438098204019703812),(847,14647012050793696116740),(848,132506722279588),(850,14794766178158820032578),(851,14610172612439680614406),(852,15705350341),(853,15089787958356128956422),(854,4464643547225368592420),(855,15237406969484752117785),(856,3481897),(857,3547417),(860,1193495687527440388),(861,3252489),(862,3350793),(863,14351918195407746891782),(864,14462598659850004201478),(865,58493130969887786348735114278743572510),(866,14794640053176776130566),(867,139104126632036),(868,32702415028987189600061777988242621852080230498310),(869,3481959),(870,3219733),(873,9335119977567713362016),(874,1022576860309072855975221190697),(878,3514649),(879,13208332683068834390054),(880,3481969),(881,36573991003988746660323369),(883,15053110669932885622814),(885,3252519),(887,3350823),(890,3449129),(891,3088681),(892,36573843430036156917030950),(893,3547433),(894,3219755),(895,3547437),(896,3088741),(897,69519949945285684618297369),(898,139104126631980),(900,106393699882904331947155488),(901,9445881522749202899173),(902,108205022599515166275854406),(903,12282339497),(904,9445881516150924730551),(905,12214788199),(907,16912818341),(909,89464680084040121072099336),(910,13134550210374361554989),(911,3547457),(912,3219781),(913,22972247214591635689095172),(914,3219805),(915,3252549),(916,3318085),(918,3252551),(919,3285319),(921,2393581853172072248880866102132744),(922,3449161),(923,3514697),(924,3514711),(926,206716709838952),(927,12483526781),(928,14610298737421724516418),(929,262472305979671133941301526556),(930,3219821),(931,15053020595190753755202),(932,837770139897528360),(933,2068993968221652408009572623859716),(934,139648446742573),(936,3383639),(937,2393581853172072248880866102132804),(939,14499618272979467206722),(940,138550008184861),(950,16711753897),(953,3514721),(954,112713432015001),(956,16980459741),(957,3449189),(958,3481957),(960,103367511405016790554042393),(962,3449191),(965,140204713058540),(966,10872717391),(967,15705145479),(968,109962035494984),(972,92369849450536),(976,13614251128532423712804),(978,139648849444990),(979,125355198283876),(982,109961364316249),(983,2576128490155799620174094440464390),(984,89070911914012),(987,3088753),(992,10872717398),(993,100066900877366),(994,1144053408338001964),(995,3416445),(996,3416421),(998,226507516346456),(999,3383679),(1000,89070643478552),(1002,8377209640309139866940777389547545),(1004,102816082641063),(1005,10330573032681254363144),(1008,138549337817212),(1013,12550750364),(1016,940942028867007175288410570820),(1019,136354475475033),(1021,2292152473993411412333976445231129),(1032,9482775008696860131486),(1043,1144002826306986102),(1046,1157562001888608352),(1074,2039961),(1077,1008901435159642208),(1091,140754468872236),(1101,36574175493949131160420397),(1122,12483231802),(1126,1139547059931512876),(1127,13134969048988400787492),(1129,564532698138107373520033136656),(1146,140204713058461),(1150,990910678767403141),(1152,138546787590263),(1154,1040432681274597528),(1158,140754468774093),(1189,124826276843648976442286105),(1191,9372085536504651972653),(1192,83571004678233),(1193,871586559095469648253924147229),(1194,106389641527145573267013661),(1195,12618009843965538787359),(1196,108203030288100962167349295),(1198,11342749830),(1199,886458763938104537795170590761),(1200,104466155495577),(1201,1153058409979240617),(1202,1026930674324283433),(1204,2150158270771006118228631549427716),(1205,1343509),(1209,4464621020978277064736),(1210,2150175607069896720337866078683142),(1211,3383607),(1212,31132127499067311750717472),(1213,3383655),(1214,140754200436905),(1215,140754200363191),(1216,1400686012485402712),(1217,136351657033892),(1218,140754199969945),(1219,1144053409278304382),(1220,17181909145),(1221,132506722279597),(1222,226507516461160),(1223,170982179258472),(1224,123157785346077),(1225,886458763938104537794700689430),(1226,1343645),(1227,193140408490553001469529890820),(1228,15369281670),(1229,1441205211233648665),(1230,886400735498763035597200613417),(1231,13023932792477925957702),(1233,3449175),(1236,16980476061),(1238,855784545655677080),(1240,3449209),(1244,1507481),(1245,14093884494345342271579),(1248,292183169190877665041144479814),(1250,16712007833),(1251,1121523316177961144),(1252,1153058409308528824),(1253,17181941917),(1254,5755951672726592520220),(1255,1153058409979617496),(1256,125905088127045),(1257,2150158270771006118235229424582662),(1258,1724947384947802204),(1260,14966554779),(1262,15369142406),(1264,1153058409174204585),(1265,1153058409308528856),(1266,140754200232119),(1267,120960776175769),(1270,132506722279625),(1271,1693419988264558695),(1272,855786745819873432),(1274,206716307038309),(1276,125907571646628),(1277,94568872706092),(1279,1693419988264558693),(1280,1693419988264427607),(1281,77380661380308376802107568),(1282,36574359983906215380254752),(1284,4464621025928092917792),(1285,129757741654180),(1286,123155772080173),(1287,1148550411634155686),(1288,12349415587),(1289,118757188673605),(1290,828762948092846230),(1291,123158724812825),(1294,13134626772667739963428),(1295,136904768561336),(1296,11611218068),(1298,101166412365958),(1299,1153058409308422345),(1300,1153060609002799277),(1302,139104396026025),(1303,9335137996365947805865),(1304,1148554810352140489),(1305,12349448355),(1306,1139537714687090857),(1307,11611168916),(1310,12550619199),(1311,1062952328209211555),(1312,9187307297360724541576),(1313,1148557009912398040),(1314,139104127631589),(1315,1031445275444060308),(1317,7969714102104837243016),(1318,7416311779893550694536),(1319,14093884496543493054526),(1320,1148550411701772486),(1321,16980484325),(1322,1384601),(1324,123156846059616),(1326,16912957485),(1327,140204713124060),(1329,123156175028320),(1330,16980344941),(1331,111225861386506744800010320),(1334,1343641),(1335,756671264362012712),(1336,1396185707433091094),(1337,1720444882952634419),(1338,175926021333001),(1340,1144046262788399291),(1341,13577312604388730871825),(1342,13134626775416653520932),(1344,1153060609002873052),(1345,127008962584740),(1346,1040457421158686884),(1347,9335083933374847615004),(1348,1085496718383685828),(1349,128654404575399),(1350,139104127385773),(1351,1085496718383702214),(1352,206716709838936),(1353,77380587593335932066791632),(1354,2555776747748960717202868393869318),(1355,89464311009554755215458312),(1356,89464311135655545251635236),(1357,1396180759362289671),(1358,13872496543862660800585),(1359,1630311),(1360,16980345005),(1361,140204444491929),(1362,307042983687591156904517713964),(1364,26598655643977357805666324),(1365,36573843362444225194147860),(1367,13872496543862593617993),(1368,1062976521021759652),(1372,84628054328766330044620820),(1373,1153058409174204617),(1374,1080989268317249641),(1375,32644797613767974040444964),(1376,2109588490735310581555671108599816),(1378,1144050657008795767),(1379,140204713058524),(1380,15369347220),(1381,1040435979876753577),(1383,14966800539),(1384,1507485),(1385,140754199847065),(1386,140204444623017),(1388,11437373172956055093273),(1389,1582191373794443236556237485244420),(1391,10330847766002486419464),(1394,139646433435767),(1396,1139539913710534820),(1398,104465886789671),(1403,13577312605487772540969),(1404,13909353998815014289456),(1406,1148547113099509926),(1407,1693419987324903511),(1408,14093884498194169839678),(1409,103367511445551387431854150),(1410,1040434329870999715),(1411,131403183644834),(1414,1693419988264558633),(1415,111225344855152483302449200),(1416,12282175636),(1417,3088727),(1420,14094388902452215595070),(1421,9372085532657234575486),(1422,12214804599),(1423,8560329690579020873893),(1424,252563344060155608334577418256),(1426,8892375604548789969065),(1427,38387305919409498479984711),(1431,129205368479917),(1432,1693423287000768553),(1433,1026930674324283495),(1435,3137913),(1436,104466155413667),(1437,1080989263015518249),(1441,13208364209366676987945),(1442,1144053409748197502),(1444,131952268050544),(1447,15237560108916996350002),(1448,140200283398314),(1454,12215083159),(1455,9371774746894181539966),(1457,89464237222574612355031048),(1458,1153058409979633880),(1460,12483657757),(1461,12483657884),(1462,10920981455022487576612),(1463,140204444623049),(1464,3023145),(1465,10957874945921974403120),(1466,111225344855152482161369129),(1468,99136086609449551411879961),(1469,9298280537558256238664),(1471,1144003376062832766),(1472,127008962584710),(1475,89464679944432381115793433),(1476,84628386437713650757304337),(1477,2576128492272046993798200480104454),(1479,108203214751036998446268454),(1480,13208332683067693391913),(1481,3763460089245669244944),(1482,14093884496544566927422),(1484,131952268189808),(1485,4259615215139179625607818890244983145778774022),(1490,136904768684215),(1495,10872856710),(1496,292182262275129476396125175828),(1501,107598382910851810972770345),(1502,1720444883154165819),(1503,8782738975627823879990097253441544),(1504,2271892346101135253292025345753104),(1505,14610393306415822405638),(1507,217903743338447536076510928916),(1508,1148554810352263366),(1510,905319193217540233),(1511,104465886920727),(1512,693303852728149318016837033992),(1513,139103993372892),(1515,732932442903541832069157298212),(1516,139648446742653),(1518,111225861386506195044180016),(1520,13134590746069945851940),(1521,124826276857169123925016614),(1522,124825944703176458405077017),(1523,127244054745455832122859556),(1525,101166680801413),(1527,139103590645933),(1528,14093884494344469831742),(1529,128656552034344),(1533,1720444884832141391),(1534,14093884496544901898271),(1535,1441185968370688017),(1536,1157564199972110415),(1537,1585320401054588960),(1538,14905536726140376105006),(1539,1657386792259280944),(1540,1157565308946219104),(1541,1157564200911765600),(1543,89464347903035205851840537),(1545,139102986543277),(1547,10330573020586223763473),(1548,4259615215970149929737662445656066197924478982),(1550,65139919988403118505392991128179048454),(1551,140754603065407),(1552,131957100478576),(1555,89464347776934416151093256),(1556,138554170245244),(1559,89464348029139843910148101),(1562,9335137999115062149160),(1563,1657386792527921231),(1565,1585320401323098191),(1566,125905625456684),(1567,15369281580),(1568,115457101795695841719967806),(1569,84628054220671142089334792),(1570,93696104951668803683893295),(1572,1071984270166646947),(1573,8892402627246401446051),(1574,386269332112014665571836854288),(1576,3800421132487614603289),(1577,1153061708514549982),(1578,13134568228071808999492),(1579,10920972448372451778596),(1581,15237560108916391993363),(1582,13134563722822712401961),(1583,136901479923860),(1587,113945612425733335698423846),(1588,1787970838340345860),(1589,13134644787066249257001),(1590,14093884496544365551703),(1591,1607851595344445528),(1592,89464348038150891925479432),(1593,2576168112700828914875934930878544),(1594,1121523315305283753),(1596,14499438109751106387972),(1597,4169428086949006385193),(1598,26598655643977357805666312),(1602,100616321048724),(1603,8560226109437932511365),(1604,9298014799894762520700),(1605,215510050996295),(1606,212947450041573385342862540804),(1607,140754602549415),(1611,111225344864159682825420845),(1612,10920981438528873594905),(1613,1148557009912266936),(1614,16711606420),(1616,2048741269480400219812491260272662),(1618,103367511472574634463518793),(1620,84628386433217747979804692),(1621,100616656674968),(1622,32702359268957250212440356246034249900080356261892),(1624,206716307038249),(1627,1153061708514517151),(1631,107900798693555476030062617),(1632,886400735498763035597200678959),(1633,15237474524030059487254),(1634,1148550411634647238),(1635,13577312604388730216457),(1636,3984960646211910869033),(1637,11208515732),(1638,139104395829405),(1639,1153060605310484524),(1640,1507365),(1642,2393604140929220610521119094079558),(1643,140754200355017),(1644,111225344864155832655675433),(1645,1139543212379906244),(1646,140754200436937),(1647,1148550411634393257),(1649,633902377916202209991721353248),(1650,108203214755541699262816303),(1651,140754200354985),(1653,12617996333166656675862),(1654,92919806754840),(1655,1148557009375559900),(1656,7969822189595405746312),(1657,1148550411701772454),(1658,10920927395333613625352),(1659,304569824024164937494312976420),(1660,1337635617702215768),(1661,299617156656059768576068075556),(1662,12986944725439259844629),(1664,12282306708),(1665,36573991008492346287743012),(1666,828762947824410776),(1667,84628386370159656816549908),(1668,108312969625734),(1670,128656551936028),(1671,1085496718316322982),(1672,990902432094724249),(1673,10330613570576129925140),(1675,1148557009912398008),(1678,9482747944760381505580),(1680,131952738082928),(1681,828762398336139292),(1682,9408839381174296338594),(1683,139649319477374),(1685,1720444884832018479),(1687,123156175167584),(1689,1085494517078352041),(1692,12618144968447705677891),(1693,2150185509078721673959301611405318),(1694,106692057435979169445494806),(1695,103367511432038939214995487),(1696,12986944727638820331537),(1697,12349374597),(1700,140754468823213),(1702,9445854494552153850025),(1703,101166412406917),(1705,10920981455021548027940),(1706,977366891315003420),(1707,89464975272481545563455496),(1709,128656552067116),(1711,206716307046455),(1712,12618144956902229598278),(1715,140754602934335),(1716,1031437027764445348),(1719,136905372541112),(1721,1144039661892304959),(1722,1693423287000637465),(1726,130307900031163),(1728,1085496718383685796),(1729,15369142405),(1734,89464975092337560468619289),(1735,6789163018182319210524),(1736,36574175336292354722398233),(1737,1139539363417735222),(1738,66498447125092136012382340),(1741,17181941965),(1742,140204713124045),(1743,107599010140684363212816420),(1744,1080989268317118505),(1745,1080990369708310633),(1746,11611168925),(1747,139104396091436),(1748,11342651436),(1749,14093884498192760496190),(1750,2292179711696774707165239630397465),(1752,544994935452770340),(1754,1396170314471628838),(1762,231455318786152),(1765,15089873544342308921350),(1769,12349055016),(1770,1135008819244875816),(1771,11073323048),(1773,11437512780695071825939),(1776,132506520723620),(1779,1499289),(1783,140754200232089),(1785,8486358060652213633174),(1786,11342749740),(1787,13134568225872583958569),(1791,12483272824),(1792,7379400247656378327068),(1794,58492035665299827393081979990855417873),(1795,1031447471044198496),(1796,13909376508015984435270),(1797,16980517101),(1798,89070710726742),(1799,3088737),(1800,13208400242012188368963),(1801,123156645060704),(1802,12986944728738331762705),(1803,16175112393),(1804,8892362086603887812806),(1811,139104127590597),(1814,4543794596931363035288839541358728),(1815,102266796236863),(1818,13577312605488242532397),(1820,9335137999113048883240),(1824,945879886451055117350778314799),(1825,11437553339481406758953),(1827,170428463505415),(1829,16711393433),(1831,1139547611097506008),(1834,1693419988264460329),(1835,13134635780416750518308),(1837,102266125131820),(1844,7971754532725210340484412470247428),(1845,1333157856799498247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e4531812f0ffd 0x1a4409800b000e 0x147c045804d0252 0x43440782850fea) (w 0x19ec1808aa88117 0x37421380b502ee 0x104c531848f0b92 0xee41f885310ffe)) (q (w 0xd4421e838b071e 0x214041803d006e 0x1c3d283a30012 0x1a4409824f0016) (w 0x45431586728253 0xdc01c8775031a 0x93c3d2808300f6 0x204c224800b000e))) (q (q (w 0x1724041848f00d2 0xf401b83fd0a62 0x11241d1808500f6 0x203c14281290fba) (w 0x1f7455180691026 0xa143d2808b0252 0x204c0058007049e 0x216086880f00d2)) (q (w 0x1a1456980e304a1 0x1c045c24f0f4a 0x1f9403488130016 0x10f41fe410d810a) (w 0x204c03d803d006e 0x38c3d2411580d2 0x2c0038069049e 0x11045208e2c8253)))) (q (q (q (w 0x20c03d80370072 0xb8403dc0691026 0x1f9408681290fba 0x2160348813010a) (w 0x1a4409844113cd 0x1f7404283bd0782 0x46c092880a821b 0xf401d81090fca)) (q (w 0x1a4409810d01da 0x1340a7812e8213 0x203c08dc129050a 0x1c53187ff0212) (w 0xe2a084c10d0016 0xdc08487f5087a 0xef40348813007a 0xe2a084c0850776))) (q (q (w 0x204c01e80370886 0x2141dd83bd00d2 0x58c3d2410d8212 0x204c0058007049e) (w 0x2ec2092c10900d2 0x41c12880dd0856 0xf040058413016a 0x4343fa8085077a)) (q (w 0x494004861902c2 0x12bc25387ff08f2 0x1c12787a50d0a 0xf0403488130016) (w 0x10e408480850776 0x21608480691026 0x153a083c9c90039 0x14ac00e410989b2))))) (q (q (q (q (w 0x496291801c821b 0x72097c4d90a95 0x13b400e41638b82 0x85e279801c82eb) (w 0x72113c4ef0039 0x13dc00e423189e2 0x936296801c8493 0x72128c5310039)) (q (w 0x14cc00e42538a6a 0xaf6294801c84c7 0x72196c52f0039 0x7bc00e43338a4a) (w 0xcd62de801c83df 0x721adc5c70039 0x7c400e436f8b86 0x7b60f6801c83e3))) (q (q (w 0x721c5c9e30039 0x294400e438d9506 0xe96501801c871f 0x721d6cbd70039) (w 0x312c00e43b79892 0xeee662801c8773 0x721dfcbc90039 0x32dc00e43c1938e)) (q (w 0xfc666d801c87a7 0x721feccd70039 0x339c00e44499a1e 0x135e582801c892b) (w 0x72276c4d91b45 0x2b2c00e44ef95fa 0x13ce482801c89e3 0x37ca27bcb1f0039)))) (q (q (q (w 0x7cc00e452389b2 0x1496699801c83e7 0x72294ca850039 0x28d400e452b9702) (w 0x14be63a801c8a5b 0x7e2298ca270039 0x1f5400e41f989b2 0x14d65b2801c8a67)) (q (w 0x722a5ca8f0039 0x1364381429b8536 0x48e091801c8a9f 0x722b0ccf30039) (w 0x84400e4569941e 0x18e031801c8423 0x72268c4d909a1 0x2ac400e456b8cc6))) (q (q (w 0x161e66f801c8aef 0x99a00ec7110039 0x1364056426789b2 0x1366303824e815b) (w 0x1e3a2c5c0691025 0xf401d809309de 0x1e943e0858b0d0a 0x1c0428069049e)) (q (w 0x334117403b8016 0x15bc55f819f055e 0xa14004800b000e 0x2140ae87e0810b) (w 0xec3c88abb0f4e 0x93c3d286850f32 0x1c005858b00d2 0x24e1fb80a4810b)))))) (q (q (q (q (q (w 0x24c5a4808507f9 0x1e94342803b0f22 0x1e642c58069049e 0x22a01dc0070016) (w 0x2c003803b03f6 0x162c21c858b00d2 0x1f4408d87c08077 0x162c17d87b11c96)) (q (w 0x2c003803b14c6 0x1f442208a4a810b 0x5840b881770f62 0x298c2c580370072) (w 0xde00580070076 0xec53184230f81 0x1e9201cc00b000e 0x1c5a48683049e))) (q (q (w 0x22e2c580690016 0x1f84014811b0fa1 0x298c2c5808b010a 0x1c3e086190076) (w 0x1c22014c0090016 0x2243d48d670ee6 0x1e9467185a715ee 0x1a41278285006e)) (q (w 0xa401c8799029e 0x1c01d8a6307ca 0x26243e840398016 0xf43d283bf18a2) (w 0x1f043cc80090b16 0x1c01c8b490052 0x1a412740298016 0xb7c03d40298052)))) (q (q (q (w 0x2afa01cc58b0076 0x15bc315825119a2 0x1a0c3f08115050a 0x1e643d2808b0cfa) (w 0x16c43d3803b0012 0x162c01487910072 0xf6003800b007a 0x266c63e804707ad)) (q (w 0x37430c87f3005a 0x1f0401c87d1084e 0xdc00483fd03be 0xec5318799050a) (w 0x162c01e8cdd1692 0x2c00380290f22 0x242478d668013 0x1e9401e803b0106))) (q (q (w 0x1a4127800b000e 0xe409487d08013 0x1c005800903f6 0xd2a004c00d000f) (w 0xb1425f400b87ba 0xd8c2848cc301a2 0xa619984d2801b 0x232016c429155d)) (q (w 0x1c1474037800e 0xee00385da8073 0xa6201ec0070155 0x1c4ae4069800e) (w 0x20e0038bae80f7 0x2892042c00703e5 0x1c4ee408b800e 0x24e003852a811b))))) (q (q (q (q (w 0x2662052c0071a11 0x36943f54007800e 0x348415440ab8446 0x46e0f782ca822b) (w 0x20dc12780e31285 0x4a60fd861b05c2 0x320a7cb3713dd 0x16b428183630e1a)) (q (w 0x754124400d92f6 0x19546be877882bb 0x384c6a141ef8ca6 0x1b4a0f9ca1114c6) (w 0x24a460586531b36 0x13741968230845f 0xadc1b085a703aa 0x1ecc4bb8be51296))) (q (q (w 0x374306830f1522 0x186c3fb8925045e 0x7cc16788a51226 0x389c26741f39062) (w 0x24a2117c92909a6 0x1de4522828f8cb2 0x1e0445242999252 0x1614147841103ee)) (q (w 0xd8c3a8829915d2 0x150431388e50f66 0x182c11784f9057a 0x186c49489130fee) (w 0xcfa117c1c71062 0x265214cc2770616 0x1215eca0d1c26 0xc0414781730aca)))) (q (q (q (w 0x64426b8b390ef2 0x23dc1578d2f0046 0x20c40fd880111a2 0x62c3df871f037e) (w 0xaf4445870f114a 0x7cc11789211252 0x222c23b88511322 0xb6c3024023857a)) (q (w 0x8e709802303e7 0x194a117c2e315a1 0xa3e2b285731812 0x9742dd801506d5) (w 0x3174264809506f2 0x177c71a82090406 0x1ed43d186fb0f92 0x302c6af814d0f7e))) (q (q (w 0x272c0d4851704f2 0xa3c32d80ed10de 0x8c158822f014e 0x2afc494860d0c36) (w 0x186c11780a7051e 0x8c43781a904f2 0x29e494860d0562 0x2832147c1630ce5)) (q (w 0x253c49440a7814e 0x17450642bd8c36 0x29e05388a5057a 0x8ba061c0c31b05) (w 0x186c0768a0d00ba 0x381c15740238046 0x8c41880c70186 0x8e15e80a71242))))))) (q (q (q (q (q (q (w 0x21aa053c1cb0195 0x30e011888b146e 0x222c06180ab1a5d 0xbcc42840238046) (w 0x8c45e80c3019a 0x30e0fd80e28047 0x194c3bc855d02ad 0x20b4494892b14be)) (q (w 0x8e0118927049e 0x2db2065c2dd0a5d 0x1f2463541578df6 0x94431b422f8de6) (w 0xb1616882c8857b 0xe9a164c0c70115 0x7c40ce42cb86a6 0xd2e2fc8cf685c3))) (q (q (w 0xeac1a784e907d9 0xdae0f6856886a7 0x8a1dfc2cf0559 0x192420743d794b2) (w 0xa4c146803687bb 0xbec23b8850851b 0x19ba011c3d70046 0x15ac01442938856)) (q (w 0x2a5c1ba8b908053 0xa6a1ebc6090d5a 0xf8c44b429b862e 0x102c54485d4862f) (w 0x393c540853708e2 0x127c04d897487c7 0xff410943ed8946 0xf2c1e784de8817)))) (q (q (q (w 0x22445b7888288ef 0x2be465844bf9126 0x142c1e783c9050a 0x13a620b88f289a7) (w 0x4fa277c4291949 0x5dc601452b861e 0x189229bc4330a5f 0x25ec4c64569885e)) (q (w 0x13bc589802c8ad7 0xf341e584e88b17 0x13428687328b27 0x16761e683cb0792) (w 0x23ca2dec631120d 0x139c20f442b8856 0x93c48745c183be 0x33522e1c9070d0a))) (q (q (w 0x23ec2e3c56f0962 0x13e42a2853f1206 0x15161e783cb0792 0xf2c06e84e70839) (w 0x14ba273c3cd079e 0x170c01187510ed6 0x46c44f45c98c36 0x172420e80d101ba)) (q (w 0xf2c50f88f3142e 0x186c2e18263079a 0xf2431e8c728237 0x8a2eac3cd079e) (w 0x178426644438886 0x2de41be8903068e 0xdf602683cb0792 0x8c39a876f0a5d))))) (q (q (q (q (w 0xe02266c61b0b86 0x10ae1e583c90856 0x30da297c42911e5 0xcae217851b0656) (w 0x18843d9875109d1 0x70e0e1857689d3 0x2a4a2bbc28505d9 0x10dc01145c3866a)) (q (w 0x176e3428022886f 0x8a2f4c68b0045 0x1a0401144398872 0x189634680228c03) (w 0x8a223c4470045 0x10ec011446788ce 0x11be23780228877 0x8a0c3c1870045))) (q (q (w 0x11a40114185830a 0x18de343802288d3 0x8a232c4650045 0x123401143f587ea) (w 0xfde1fb8022891b 0x8a1fdc3fb0045 0x12940114445888a 0x6060c08022894b)) (q (w 0x8a0c4c1890045 0x129c01144af895e 0x12ae2558022894f 0x8a254c4a90045) (w 0x124c2474023895a 0x12b62498694891f 0x632225c4930895 0x124c348418d8926)))) (q (q (q (w 0x190621f868e8927 0x1632325c53b1649 0x1a2438543f387e6 0x16be28385ae8b1b) (w 0xb2331c4ff0df1 0x1854652402d8c2a 0xf8e2c683e28ce7 0x1aa131c54504c5)) (q (w 0x1864089406b8c26 0x50630981408227 0x162a081c50d0205 0x4f409d45458c2a) (w 0x4de30c81368277 0xdf2006c60f0019 0x1094235413d8862 0x1dcc2298c3a86fb))) (q (q (w 0x163623386548b17 0x944487843d1485 0x267a307c907049e 0x20ac47985370c16) (w 0xf2c210843f086e 0x18042c64537879a 0xf2c70486208cef 0x19da340c60f079a)) (q (w 0x23cc3058681084a 0x2a42340c90f0c1e 0xf341e5842d1c12 0xc0416246858c0e) (w 0x14ac09f80d1113e 0x1ecc3a887cf083e 0x15443485170c3e 0x4fe30383cd0796)))))) (q (q (q (q (q (w 0x24c47d86851056 0x1a04479860f0a6e 0x107e305846a858b 0xfc4092854b0d51) (w 0x21a4296888487e3 0x1e8a295c2850502 0x14ac603852d9b8a 0x17c1f889030a36)) (q (w 0x84c16288df09b2 0xe541cc807511a6 0xb141cd807100ee 0xfc6191846a80bf) (w 0xf3c1e4852d0aed 0x175a295c5150c0e 0x22142b98c730f42 0xf242958869037e))) (q (q (w 0x181c0cf83cd079e 0x1c41f841bf8a2a 0xe641ca807700ea 0x10bc61d43f18736) (w 0x196432984530c4a 0x2fec2ff84c50aca 0x1ef43e787c90ee6 0x145430387b30f6a)) (q (w 0x240c303819f07e2 0xb1446f805f037e 0x181c2c941bf849e 0x31c41543f1849e) (w 0x1ecc3a883f1086a 0x181c0df82af0c3e 0xb1446f824f0a2a 0x1604481405f80be)))) (q (q (q (w 0x1ef42c58658837f 0x146c195861d0aca 0x19fc3008903085e 0x17c48782c511be) (w 0x1604195890287e3 0x19542b28467074e 0x237c1f88d9b0ca6 0x1fec0df432b858a)) (q (w 0x11d441583a7189a 0xf341e5886508ce 0xe5403b807500e2 0x21a4229839b0732) (w 0x297c33e84950ca6 0x243c16288df1b3a 0xa146c8405f80be 0x241c20f832a837f))) (q (q (w 0x1dc03a807100be 0x17e1cd8399072a 0xb62162c42908d5 0xb6630a83cd0796) (w 0x20ac06e85c101c5 0xfc60ef84e68657 0x23ea273c2d90f99 0x20ac0638a47027e)) (q (w 0x139c214842d11be 0x1084273413f80be 0x30044878503027e 0x4fe233805f0c02) (w 0x1632295c50909cd 0xcac44f413f827e 0x243c21c89e51bde 0x4fc483824f0bd2))))) (q (q (q (q (w 0x18541e683cf0796 0x111c31a413f80be 0x4fe09f88f28657 0x23cc21284e700bd) (w 0x28bc4694537827e 0x13f443488df1206 0x13e428585090a06 0x1dc03a80710a6e)) (q (w 0x17c1cd8399072a 0x23cc01083e28a6f 0x14dc4838689027e 0x237c31d886887c7) (w 0xf8c47d84ff0a02 0x140629b890700be 0x141c46f876d10d1 0x17c28089030a0a))) (q (q (w 0x105a280c537120e 0x1e2439c83cd0796 0x140447d84b108ee 0x1416479805f0c2a) (w 0x109c31c82df1055 0x4fc47985050842 0x15de29b89070d12 0x150c46f84230a09)) (q (w 0x241c09f88f30aee 0x243a1f1c3e30a6e 0xb7c010cd170042 0x14dc483813f11e6) (w 0x14dc01089068a0b 0x21a2010c8f3027e 0xb4c16e889f07e2 0x141441584270042)))) (q (q (q (w 0x4fc02f88f30c2a 0x2bda010c537120e 0x237c21182d90f3e 0xf3c29f853d10d2) (w 0x241c09f88f300be 0x841f189030a6e 0xf8e432882a8043 0x1e2439c8417084e)) (q (w 0x8447d84b108ee 0x4fc29b89070a02 0xf341e588f30c2a 0x11a4425402180be) (w 0x17e0b081690956 0xf3c1e48d670111 0x1f4c4d8873c8113 0x18f43038667027f))) (q (q (w 0xfc648583cd079e 0xf3c1e583c90b8d 0x241a280c0211216 0x147c28d8869092a) (w 0x278224ac09311be 0x141c48388690872 0x237a24ac4950a06 0x144427d890707fa)) (q (w 0x125624a88fb0a1e 0xa1402f8089121d 0x37bc30c882b0baa 0x2794065889f10d2) (w 0x15bc24a88f30872 0x240c010890b11f6 0x22629685d680bf 0x23cc1e783c90c16)))))))) (q (q (q (q (q (q (q (w 0x242c481856f092a 0x1c4c28040cb8042 0x241c21c89e500be 0x240c24a88fb0196) (w 0x1e7c1428c0680bf 0x21a40ef84e512f6 0x27841c5889f0e26 0xf3c1e5843913ca)) (q (w 0x10a446f40cb892a 0x70c26784e70a82 0xa144428869039a 0x175c60385650aea) (w 0xf2430f87bb0dc2 0x23cc3058495079e 0x240c02f80cb120e 0x21a202fc0211216))) (q (q (w 0x374290889f0a4a 0x1ce44d8841d0c3a 0x243c1e887d70fa6 0x841e683cb0776) (w 0x5420e1c52b0c16 0x13ee30582d90f66 0x21a2282c60b0645 0x243c026889f0246)) (q (w 0x10741e8838101ba 0x1ef43a887cf0e6e 0x145427d85050f66 0x84c30581c311f6) (w 0x241c479882b11be 0x108421c843b086e 0x841e683cb0792 0xf2c704412380be)))) (q (q (q (w 0x70e1918429079a 0x48c02f8535120e 0xfd423284a689f7 0x1c427d846a87eb) (w 0xe641ca807700ea 0x107c46f88fb0736 0x1d40388535120e 0xe6c1cc839500ee)) (q (w 0xf4227dc05f0246 0x1594487863d13aa 0x23cc2f786790c16 0xe9c2fb8335007a) (w 0x241c253802308a6 0x13ec1fe824d07ee 0x242c02f812307ea 0x31ac43444fb8042))) (q (q (w 0x17cc2fa88850a8e 0xe9c2df8679007a 0xfd448583f70046 0x1e0c3e4805f0246) (w 0x1e143e983d1121e 0x23ec27e84b108ee 0xf601084fb0c12 0x11dc4bd87b30645)) (q (w 0x11ac27e84b10c12 0x1d4038803d11be 0xe6c1cc839500ee 0x20aa01ec8fb09f6) (w 0x13fc479821b1312 0x12c41e683cf11be 0x86e4f2889f11f6 0x2dbc107c20f121d))))) (q (q (q (q (w 0x13ec01e89070436 0xf6091805f0042 0x237a10dc9cf120d 0x142c29084fb8126) (w 0x14e454483a68a0b 0x17c09183f506aa 0xb643d94525807a 0x14b629788de8a57)) (q (w 0x14146c081c710d1 0x1f4c4d8861d09f2 0x314c487860707a2 0x86c292852d0042) (w 0xe9c091803d00be 0xf602f812307ea 0x8420786a90c95 0x17e29d81c71b02))) (q (q (w 0x1dc03a8071083d 0x48e1cd8399072a 0x4fe010813f07a1 0x10a41dd852b0c45) (w 0x4fc48788f30426 0x1e321fac3710246 0xfd2292c1d1037a 0x17e02f88690a42)) (q (w 0x86a165ca890595 0x237c02f89070872 0x27442eb405f9c2e 0x1eec39b86e106f6) (w 0xf2c1e4861d0f7a 0x71c10dc2c5079e 0xe5403b807500e2 0x86a162c39b0732)))) (q (q (q (w 0xe5403b807500e2 0x1494091839b0732 0x240c06589068437 0x33c3c640cb80be) (w 0x21a403f882a86f7 0x2a7c27384d3085a 0x86c46f809311e6 0x17c48184950196)) (q (w 0xf242b7808880bf 0x242c02f88fb079e 0x11da03fc1230042 0x6a41d640898962) (w 0x1a401c8869110a 0x9341d2816304de 0x25ec37d848d0112 0x4fc3d987bf121e))) (q (q (w 0x17c47d83f70c3e 0x1fc481803d0246 0x1a40e188de80d3 0x23cc091805f11f6) (w 0xe9c23284ae80d3 0xf402c803702a6 0x5f41c9403d886e 0x10dc1b7803d807a)) (q (w 0xa4401e405987ee 0xfdc21b80590bea 0xa5417c8884807b 0xfdc01e83350bea) (w 0x13f4481886911be 0x13e424a85170a2a 0x23ec010890b00d2 0xb746a6403d80be)))))) (q (q (q (q (q (w 0x20ac62888f280b3 0x150c4c488df113e 0x279429a805910d2 0x237c026842a80b3) (w 0x20ac4348b4307fa 0x1cd431a8def05ba 0x175c3cf87a312f6 0x16427c89030ade)) (q (w 0x10e44f2889f0b7a 0x17c47d803d120e 0x8448583cf0792 0x241c2ed820e807b) (w 0xf41f880598042 0x10b4235405f8042 0x1d40388a551056 0xe6c1cc839500ee))) (q (q (w 0xf443e989b11522 0x8401e80590c0e 0x145c28288d280d3 0x1d4038806910d2) (w 0xe6c1cc839500ee 0x17e02f803d00b2 0xf242b7850f0bad 0x1a6010890b079e)) (q (w 0x164281851b09f5 0x282c46f407f807a 0x159443482c5038e 0x1fc60385d7050a) (w 0x1eec370806911a6 0x1d403883cf0792 0xe6c1cc839500ee 0x243c31b890300b2)))) (q (q (q (w 0x234a034c03d00be 0x1d4038850f00fe 0xe6c1cc839500ee 0x187a03fc03d00b2) (w 0x240c03f805900d2 0xf402f890f0c6e 0x1dc03a8071083e 0x1641cd8399072a)) (q (w 0xf2c274403d807a 0x1d4038837d079a 0xe6c1cc839500ee 0x1d4038841f007a) (w 0xe6c1cc839500ee 0x9445d2889e80b3 0x1c423586150c32 0xe641ca807700ea))) (q (q (w 0x164483843d0736 0x13e4280890280bf 0x241c21e8ba51ade 0x13e4044406980b2) (w 0x1d542e486cb0b7a 0x1a444f80dd083a 0x241c21e83cd0796 0x23cc213805f00b2)) (q (w 0x241c21e82bd007a 0x34f4601406980b2 0xb4c44f817701ba 0x16448383cd0796) (w 0x16c203fc03d084e 0xf043b68089953e 0x23cc03f806911a6 0x1d403880ed00be))))) (q (q (q (q (w 0xe6c1cc839500ee 0xf8c02c8907087a 0x11aa02fc059120e 0x1dc03a80710c2a) (w 0x1a61cd8399072a 0xb4c279837b1939 0x241c4328619113e 0x1c4034846b00b2)) (q (w 0xe641ca807700ea 0x284c4e040698736 0x31c4e284f90ea6 0xf341e583c90882) (w 0x108c0348059120e 0xf402f88df11e6 0x23ec3d1826c8197 0x43419987351206))) (q (q (w 0x21a4026859d0702 0xf2c1e484f904c6 0x241c010890b079e 0x23cc211806900b2) (w 0x20ac01e805f11be 0xb643b540218196 0x3cc4348c030236 0x13341e48381009a)) (q (w 0x8431985c9083a 0x241c065882b00fe 0x237c479842300b2 0xf2c034803d00be) (w 0x13fc47d40f3879a 0x37444f811b0382 0x16448385c9083a 0xf341e5803d0846)))) (q (q (q (w 0x5d208dc8f31056 0x167428c88d3027a 0x1334079811b10d2 0x20ac03f80210c66) (w 0x23cc10984230196 0x1dc03a807100d2 0xf41cd8399072a 0x17c46f8059120e)) (q (w 0xf6707849e8043 0x390a02cc7bd0c4d 0x265a02fc6071302 0x8454a40698042) (w 0x1d60108ada80e3 0x1d0203bc0210d4d 0x8435f407f8042 0x1e601080788197))) (q (q (w 0x1b12079c0210d81 0x84355411b8042 0x4f601087468247 0x1a9209fc0210ead) (w 0x8434d41538042 0x70e010839e8383 0x274a107c0210e85 0x845e1421b8042)) (q (w 0x98e01086c884a3 0x36a136c0211959 0x845cd40db8042 0xa560108c1c8523) (w 0x5ea162c0211a75 0x846e5417b8042 0xda6010836885b3 0xbfa145c0210515))))))) (q (q (q (q (q (q (w 0x842ca42ff8042 0xdee01083e086df 0xd121bec0210f5d 0x844b443458042) (w 0xe4e0108bc08703 0x1121cac0211641 0x8400240458042 0xa040718896800b)) (q (w 0x37ba010c24f050a 0x16241254399888e 0x31c51b4225844a 0x14e35c80528497) (w 0xe6e42187c31329 0xe7e1a7872700fd 0x26a21d2c72f0ec9 0x19421e0cccd1636))) (q (q (w 0x1cf21e4c467168a 0xd7e216891f06be 0x1eb41aa82cb1231 0x247c598873d09f2) (w 0xb2e1af842d01da 0xb2c5488ae50c41 0xd7e54f8e188597 0xf2e48f860b0c3d)) (q (w 0x23c21e6c9350a2e 0x1474290894313da 0xf361e683cb09f2 0x2e521e7c1990149) (w 0x16a433d414f829e 0x1d2146c28d0652 0x6840d3827104f6 0x77c02681030bca)))) (q (q (q (w 0x9c637a83ac8343 0x70623081c10eb5 0x279427c842101f5 0x189a07dc97f05a6) (w 0x1c041d0403d807a 0x19342fc85ff13fe 0x9ee2b78be70f96 0x331c00a837906a5)) (q (w 0x9f410484c90bbe 0x1bec3e485730352 0x5343df87b50f46 0xeb6287873d0743) (w 0xe8628783a10c3d 0xf462ec825f00e1 0x17fc1a787210529 0xf941ef83eb002a))) (q (q (w 0x177c1048bbb0992 0x1f4c0a086fb0f92 0x1ecc3df87b50f46 0x15cc1d6873d029a) (w 0x50613e81a90a1e 0x16ec1a787290f35 0x13241f283df002a 0x17641048c5718ba)) (q (w 0x1e8c37d87c90bbe 0x5341d087bf0f6a 0x183428785731abe 0xa5663d827d0352) (w 0x2a621f0c1df0cc5 0x6a413c89f50dee 0xa3c1e9848e87c7 0xfc62f18678851f))))) (q (q (q (q (w 0x1bd415b801304d9 0x1c5438c897712f6 0x266c04786030542 0x77c180803b12f2) (w 0x19a136c1770a0e 0x19e284802d06c6 0x1df426483530bbd 0x119c32842a18dc2)) (q (w 0x119c705865086a7 0x15bc2e884f487eb 0xbdc44b441d8a36 0x8b43f5441f90ba) (w 0xbdc0558896845b 0x217400482f31192 0x2172211c0cd019e 0x272c3a6442b88d2))) (q (q (w 0x288444b82f91292 0x349c4ca44478846 0x11ae17d846590ba 0x62c31084331815) (w 0x71c21182ae88ef 0x2d469382ae8847 0x11dc3df86b301f2 0x10b45628423126a)) (q (w 0xb744a3891f01ba 0x5dc45884470c5e 0x108e4a48a55107a 0x226c26483790541) (w 0x4444b819f0502 0x3f451082af198e 0x1acc3e486e1016a 0x1efc3da87bb1556)))) (q (q (q (w 0x10b456284770a1e 0x302c32c856501ba 0x18bc16e8947123e 0x295441e88b1088e) (w 0xa864a4842308ce 0x71c5f78995083d 0x108c23382a1126a 0x5a423242a19292)) (q (w 0x11ac52a883d0542 0x33c0f587a48543 0xa841678a55077e 0x32ac00442a19a4e) (w 0x107e1df82dd819e 0x2b22211c0470e35 0x19644c380b10822 0x1943d244478b32))) (q (q (w 0xb7c5af44659b4a 0x5dc0b8883d10ba 0x1e9416f8bea88d7 0x6e4302449596fe) (w 0x119224ac2df092a 0x20f40b4885d08d2 0x11960b0846b092a 0xae406a81d70d39)) (q (w 0x2ea06acc791cd2 0x2bc07386d10d9a 0x1bec64c883c815f 0xf1c0d487ab10ca) (w 0x33f420a80ae8177 0x2de425087db056a 0x266c68980fd185e 0x1acc37d87350ee6)))))) (q (q (q (q (q (w 0x1eac3d187a90e3e 0x13414283e50a22 0x317c45840af8862 0x326415a80b5033e) (w 0x1acc37d899b1a26 0x10c402682850e3e 0x328420a891e81cf 0x2de41c184a10982)) (q (w 0x177c073873b0eee 0x20f40268431015e 0xa141f2851110ca 0x250c05d889708ca) (w 0xa8443d40af8d12 0x2be4a4882d015e 0x2ee3d881cb1a85 0x2ea073c28318e1))) (q (q (w 0x120470a40bb9466 0xed42ef85b683af 0x1cac396813f0f2e 0x105c1d983670936) (w 0x19b40eb86450c86 0x1dcc3708d39149e 0x1ef43dd87510f9e 0x120421286270f66)) (q (w 0xec40e0406f80de 0x1bc048816f0706 0x8c427c87371b56 0x12840ea85a706c2) (w 0x105c26e83b30936 0x38453982b904ba 0x34e4336864319d6 0x19144bb8e470ea2)))) (q (q (q (w 0x293c31087bd0ee6 0x120430684250f9e 0x13c00081e680df 0x1bb41d8838306f6) (w 0x1e409b83690d6e 0x13e424d806f0196 0x1cdc3b982310766 0x9743de836109ba)) (q (w 0xae4310841703aa 0x37c32286430b4e 0x293c3368a7301c2 0x1f3c7238d3919d6) (w 0x109430689770ea2 0x22000c1130902 0x1ecc500406f838a 0x45a000c60d0002))) (q (q (w 0x20a070c05b087e 0xaba089c2ab1422 0x366c71c411780f6 0x75c70241378ca6) (w 0x19620b7c481084a 0xc3c00041c18d8e 0x716568883e8003 0x105a0ebcd8f0551)) (q (w 0x2ec42041e786c2 0x153412587b08463 0xd9e42d82f91082 0xdee51b81cb0011) (w 0xac21d84670825 0xe0e0cc87ea8057 0x211401583b58012 0xabc1bd884105e2))))) (q (q (q (q (w 0xae1b38001018e 0x8cc5c9800b1cd1 0x13e442b817301e6 0x121c32a85330c4a) (w 0xd8426e825d0912 0x252c15b8ceb08ce 0x4306830f0d5e 0x1d4421687df108e)) (q (w 0x1ef439b87bf0e3e 0x3740db87b312ee 0x22005c02b103a 0x2ec2a682e309ae) (w 0xadc26e82f91082 0x186c18786af1296 0x29c4422842d0562 0x3740db87b312ee))) (q (q (w 0x2c42d802b103a 0xae6d280088017 0x2ee21b83f7095d 0x22119c7050ca1) (w 0x60401b436786ae 0x304c54641818312 0xdee23386588313 0x12a2232c48f0cf5)) (q (w 0xfec257446b8922 0xb54063816c892b 0x15a43db83c682db 0x13060cf88ce85ab) (w 0x13360e581b90011 0x632269c2f91291 0xd1c356418d904e 0x104a274c41309cf)))) (q (q (q (w 0x13ce21d8467014a 0x93427dc2130491 0x14062b0816309ff 0x225a282c6010ca9) (w 0x14963418511849e 0x145c28580931119 0x14b622185308a57 0x14be12780c3112d)) (q (w 0x3472292c5251125 0x224a298c893049e 0x123a29ac82110ca 0xb4c43e415f82be) (w 0x220c29bc88918a2 0x217c44680bd0716 0x14d421c86350a5e 0x224c12788970bb6))) (q (q (w 0x225c2ed858c8717 0x220a29dc893049e 0xd1c1fe8d9f197e 0x3340cf8413157e) (w 0xbec420899508d2 0x13e431a82d310fa 0x225c2ed84390c62 0x217c1428893049e)) (q (w 0xe2c2b785350a5e 0x4321c5c53b112a 0xe2c44884bf0a6e 0x10e42ed86350c62) (w 0x93c297889710be 0x165a1c5c5351126 0x98444445378b0a 0x1c14329453b8ee6))))))))) (q (q (q (q (q (q (q (q (w 0x14fe06789fa8a7b 0x356c2c0865716d5 0x225c6ce86530a6e 0x14c412789cb1126) (w 0x102c1c745318c92 0x9b4268410d821a 0xbd416988c510fa 0x220c21e83fd0c6a)) (q (w 0x14c444a85cd1102 0x224c12788970716 0x14d4297885f050a 0x266c15a887c84db) (w 0x1eac3d1871f01f6 0x217c449838b02ee 0xffa07dc5350a5e 0x147c07d851f050a))) (q (q (w 0xa14136804d0862 0x93c297889710be 0x210207dc38b0a6a 0xffe02e826d85f6) (w 0x12fc0868c5110fa 0x14c444a824f112e 0x222444980fb1122 0x25f442f44318a6a)) (q (w 0x3ec44888930862 0xb4c568826c81f7 0x10c629888951126 0x1d6215ec43d0579) (w 0x1c4ca44bf8a62 0x12fc28fc84109a3 0x66458388108a83 0x150e17582e90232)))) (q (q (q (w 0x19c419f82710e31 0x67c55f85430602 0x231456889950c56 0x22342b782f50a26) (w 0x217c25f88410a82 0x144429781770042 0x1494448843110fa 0xe2c298889501f6)) (q (w 0x2932010c8930a6a 0x15e02b818301d6 0xec02b8df505c5 0x2b44010861b0652) (w 0x123c23440eb80ba 0x29458384130cf6 0xbac17481190332 0x349207dc0cd01d6))) (q (q (w 0xba408c8199091e 0x3ae075818385d6 0xb8a07dc0fb086e 0xca401d805707ba) (w 0x17456880210c36 0x104c1e782e884e3 0x188459b8daa8717 0x11d42348895084a)) (q (w 0x293a1e7c0210c0e 0x1ed43e787c91cae 0xf763038a010f66 0x15942ff8b190ac5) (w 0x1f3c3e484c9098e 0x8430387b30f6a 0x375c0cc852b0c3e 0x104c1a380a502fa))))) (q (q (q (q (w 0x3340cf8093111a 0x82218c0210c0e 0x4ac17f44bf8c42 0x1ef43e78773149e) (w 0x5dc25f82ff8f66 0x10dc21f84811042 0x22041e784310842 0x22240108607023e)) (q (w 0x2222218c0fb112e 0x8430484e9079e 0x15c17144bf911a 0xe2c03d83290076) (w 0x15e02e80cd15a2 0x11a444a82710305 0x12fc44b805708ea 0x3340cf861b011a))) (q (q (w 0x225a02bc0210862 0x189a075c43701d6 0x217c0bb850b05fe 0x4240887d1a02) (w 0x10fc410888901d6 0x10c402b8421086e 0x47c06680211102 0x9ac04282e280af)) (q (w 0xf7409c8185030e 0xf3c2098347004e 0x223428a861b097e 0x21644488830042) (w 0x18c13287d903e9 0x17443e83d700c7 0x25ec37d8085112e 0x182c19187b30f7e)))) (q (q (q (w 0x1ec6eb88890426 0x67c010861b111a 0x15c4418ad1019a 0xf840314085987a) (w 0x8430d805d10fa 0x84c444888d1106 0xb12031cdd700f6 0x7642f3841b0166)) (q (w 0x12c435683630b66 0x13410281d50492 0x19a424388210b4e 0x36ac31e8b010876) (w 0x1ecc3e787510fce 0x182c31187bf0df6 0x3ae01085150842 0x17342a88a7902e9))) (q (q (w 0x26a42b287051b62 0x18c44b80eb112a 0x8430d807b1bae 0x22340428883033e) (w 0x30f402b82131112 0x10dc1af809280af 0x10dc1c5408587ee 0x5bc1be40eb88d2)) (q (w 0x74a0b7c50b0b66 0xee46ad8c8707e6 0xecc4488553049a 0xf640f3816f0582) (w 0x169c09584a108aa 0x2224636848104c2 0xce407584930866 0x15c18083110626)))))) (q (q (q (q (q (w 0x1f3c37d87730712 0x1ecc3df87bd0ea2 0xb2c0cf86070c7a 0x1740668995112e) (w 0x208430d88810fce 0x217c01088951bce 0x3402075c89504da 0x5be1678a110a7e)) (q (w 0x3aa0c1c42d1111 0xb7404540eb82de 0x6ec4fd416f859e 0x60c01041879a0a) (w 0x61e0c382a88377 0x19b20e9c96b182d 0x7741888d2b0cba 0xfdc25341f58b6a))) (q (q (w 0x120423384370c4a 0x5a405c426b88f2 0x9c64ca884084db 0x9b406d896b1555) (w 0x1f3c35981d303ea 0x189c3d987bf12f6 0x142c41081691102 0x148a160c85f0042)) (q (w 0x3445b582dd864a 0x47c15780b501f2 0x1b7402c42ff82d2 0x84285882105fe) (w 0x9c4160889710be 0x2da202ccde702de 0xabc05a8aab0686 0x145c410827102d2)))) (q (q (q (w 0x5bc42f838d111a 0x36a17fc0211bce 0x196407c87050222 0x74c1578407016a) (w 0x1acc13682ff112e 0x145c31187bf0e3e 0x1641c681f1111a 0x217c01088811112)) (q (w 0x3ac138816902de 0x1660c88de71042 0x162088c67f0a79 0x379c41080210306) (w 0x60e04182ae80b3 0x444448405980b2 0xbac58385268223 0x25cc5b4830116a2))) (q (q (w 0x17442081690222 0x74e0dd885f0042 0xc045b58d7d1ab5 0x266c4e586531b36) (w 0x1734010861b095a 0xd9c209426d850a 0x9b217fc467086e 0x147431387bf0e3e)) (q (w 0x14ec3de426d8042 0x2232194c0210192 0x19642298329011a 0xbfc0bb826d0e0a) (w 0x20840dd81d3112e 0x164152816f10be 0x6ee6f380eb030e 0x21043f582f310fd))))) (q (q (q (q (w 0xd1c21b841283a7 0x159438284c904da 0x145c0e984751352 0x74e0108889085a) (w 0x74c02e8b5116d5 0x10b431187b50f92 0xa940cf88211112 0x223428b8199030e)) (q (w 0x217c02c81bb037a 0x846f380eb02de 0x3ae305888880b3 0x8202cc02100b2) (w 0x11c46ad40eb81d6 0x19fc160889682df 0x246f381090322 0x10241ae865103ee))) (q (q (w 0x210426a84cf080a 0x186c10080070a6e 0x16444188890852 0xc045ff41098042) (w 0x3441a682cd01b6 0x1c7c39b841b06fe 0x7540ee81d90ea2 0x1ecc3df87bd009a)) (q (w 0x379c14b88210cc6 0x1424214888110be 0x20a06dc02106c6 0x1ec15680c703d6) (w 0x36c4464187859e 0x16444180eb0212 0x196206dc1871112 0x4260038537080a)))) (q (q (q (w 0x9c40b4896b1571 0x5ba0ddc82110be 0x1c140ea86590892 0x67c0df82051122) (w 0x1efc35986fb0376 0x36c084888d02a2 0x379c2908821009a 0x84c214818710be)) (q (w 0x220c01080eb1112 0xffc44b40db80b2 0x2652075c0db112a 0xbec420810980ae) (w 0xcec5e780fc82df 0x67c1028d8d03aa 0x1acc17d8841132a 0x5bc02685210df6))) (q (q (w 0x8421a8a910f7e 0x3ac1c4816f0602 0x379c41080db112a 0x374a02cc0591106) (w 0x225402c885f059e 0x21c177405981b6 0x792043c0e902aa 0x36e26f84e304ba)) (q (w 0x303a074c5370cb1 0x142c4ce40eb8a42 0x5c10241bb8c1a 0x10a444440118022) (w 0x7e443f40178042 0x13e4092885f00be 0x356c35080550afe 0x104c4fd8c3d06b2))))))) (q (q (q (q (q (q (w 0x84000843b0b96 0x17e063805910fa 0x1f9c16d804510bd 0x16443e80211102) (w 0x25ec39b82ab024b 0x1ecc3de89770ea2 0x6fe010850915fe 0x356c62984790a89)) (q (w 0x10ec31b841306b2 0x17c44b83bb037e 0x84c4448017018e 0xda02fc02106e2) (w 0x14046478181092a 0x15442f83e107a6 0x21f4010843b0c6e 0x27ea0dfc88900b2))) (q (q (w 0x158c6ad80c51996 0x1404132828f0bd6 0x31c02c8587071e 0x941ed40c582c6) (w 0x158c6ad83c5055e 0x14042f685eb04ca 0x1642008587071e 0x84c06280c702c6)) (q (w 0x22c42f40c5851e 0x1cdc06283e1024a 0x1ef44bb875112f6 0x21f40df8aff0f66) (w 0x222400b837100b2 0x8402f888d0a2a 0x15c420405f818e 0xc3c43f82fb055e)))) (q (q (q (w 0x31c02f889705ea 0x17e44a805910fa 0x225c00086250465 0x842e6805f0222) (w 0x17e444805910fa 0x356c6da855d02b9 0xd1c1de85650986 0x16443e84130cb2)) (q (w 0x1f24314830f018e 0x1ecc3da897712f6 0x183400083230876 0x84c444805910fa) (w 0x17c448851b06e2 0x12c42dd408b8042 0x2d3a062c4c318aa 0x13c33785bb0ab2))) (q (q (w 0x1e6c062834d18f2 0x1dc07980790d76 0x2c3c2eb828504ee 0x1cdc370895714f6) (w 0x1ef43dd87510f92 0xc8c1f287b30f6a 0x195432c86010aca 0x21f430688810fce)) (q (w 0x2224076801700b2 0x8402f88910a36 0x19d2027c08b112e 0x3a4446408b82be) (w 0x37c162404f809e 0x104c21d841b1606 0x13d40f08247068e 0x49625886df06c6))))) (q (q (q (q (w 0x25d4079863f0641 0x22043f382890906 0x8402c887d0c1a 0x57419e821882bb) (w 0x95c3de87730f66 0x1b841f285d7161e 0x183400b861d0f76 0x8428d805910fa)) (q (w 0x5761a4834d0ade 0x16ec0afc1c30f35 0x41a4815d0966 0x1f1c5878257058e) (w 0xf942eb88810f6a 0x5c30e87bb0dc2 0x146c02c887d0c1a 0x57a0aec56f0042))) (q (q (w 0x10740628c5508b2 0x95c0ae856f0a36 0xf9458782c70bae 0x1b843e388810002) (w 0x1f24092856f0f76 0x1ecc3a8897b0f6a 0x13c44a80c70c3a 0x222402f88910a36)) (q (w 0x21f4010860d002e 0x5fa092c7e700b2 0x10ec2098347097a 0x1f24063888d024a) (w 0x13c44a861d0f6a 0x5c02f88910a36 0x8402c887d0c1a 0x17c063808c80bf)))) (q (q (q (w 0x19ec0ac846480bf 0x5760008888824b 0x1d620afc6011219 0x210400384d50a6e) (w 0x2222003c6a909a2 0x87443e417f95b2 0x1ecc4bb888900b2 0x18344468151037f)) (q (w 0x208402c887d0042 0x97460c41d380be 0x252c15b84870912 0xc3c0b983a919d6) (w 0x431288910b42 0x8430688810fce 0x3743e7875112ee 0x76602c887d1042))) (q (q (w 0x5dc1de85cf0825 0x2b1c30085a10896 0x222406e81d9112e 0x145400b83710c36) (w 0x195432c871f0f66 0x1c44681510f7e 0x21f402f88210c1a 0x2aaa0ecc02100b2)) (q (w 0x7860bb8a7b00ea 0x16443e830f02dd 0x10c024807482df 0x134207885e83ef) (w 0x7e60ec805f1042 0x5bc4ca8063112d 0xbd40b4887f1082 0x1acc0fc80fd06e2)))))) (q (q (q (q (q (w 0x37430681510f7e 0x16443e80211112 0x223402f8821002e 0x1e0ec8895000e) (w 0x1f200bc35b0cf5 0x29401b801f07f2 0x4640cc822b13f6 0x9ec17582e91122)) (q (w 0x11cc44a8d5b1bae 0x22341c5845308ea 0x67c02b808d0602 0x7e0668021132a) (w 0x4c405040579cb6 0x104c1de83571b2a 0x15c44a84750cb2 0x287200fc01f019a))) (q (q (w 0xaba02bc4fd18de 0x220c21f801f803e 0x334410804f809e 0x21f4181833f02ee) (w 0x141202fc47500b2 0x189432a407d88de 0x2f4c0e940a19122 0x10dc00f4007800e)) (q (w 0x11d402f80071106 0x22541728b6b019a 0xa6c3d9401f85ea 0x24c129888d0316) (w 0x191c010805910fa 0x217c0038883029e 0x21f4181860d050a 0x191c010801f00b2)))) (q (q (q (w 0x163200fc677112e 0x7c448805f8c4a 0x11d4027401f88ce 0x6fc310404f819a) (w 0x13c41084330c1a 0x13e010805910fa 0x7e00f82f31082 0x38606382db01c1)) (q (w 0x7e172801f0711 0x11d404980071105 0x1f3c1818647172a 0x2dac17a88950e2a) (w 0x26c40c5888d05ca 0x21f4010801f0e32 0x13c03e400780b2 0xb945b58007112e))) (q (q (w 0x282003c2f5112a 0xbd444a804f08ea 0x1e00382e516d6 0x225c010815d06a5) (w 0x1c1402c887d0222 0x14dc6cd8656803f 0x1734003887f1396 0x5a00fc653003e)) (q (w 0x260c0cf8b6d13b2 0x119c25686fb10be 0x356c30d801f0b9a 0x28f4180865908e2) (w 0x22340c587bf1352 0x21fc02c887d0042 0x25d4444404f800e 0x128c4aa849f07d6))))) (q (q (q (q (w 0x13c6d488210866 0xa6422987bd0ee6 0x154c38f846702e2 0x210432c84711ab6) (w 0x22340c587bf1352 0x220402c887d0042 0xfb4444404f8fce 0x36a4410843312aa)) (q (w 0x13c19f828510be 0x5c46ad82990aa6 0x1964229846708e2 0x22043f389a91082) (w 0x1ef43b987bf0e3e 0x21f4010888d0316 0xc04084404f80b2 0x157c003887f05d2))) (q (q (w 0x21fc1d18657009e 0x1f602785cd000e 0x5a421b89e71041 0x54104409382e2) (w 0x1e74062834f0356 0x29ec07981230e42 0xc3c18688970c02 0x1f9c14285d9067e)) (q (w 0x1ed43e486fb0a1e 0x7642b287bb0dc2 0x16841d4801f0c9e 0xa642e6804f00fa) (w 0x22340c587bf0e3e 0x28602c887d0042 0xd3c00c801501fd 0x31419b85d8802b)))) (q (q (q (w 0x48c390879d002a 0x180453d843301e6 0x1f9c187830d112e 0x1ed43e486b30a1e) (w 0x7642b287bb0dc2 0x16841d4801f0c9e 0xa642e6804f00fa 0x22340c587bf0e3e)) (q (w 0x6602c887d0042 0x16443e860302fd 0x3dc0c880748223 0x14c15780b50106) (w 0x1314261819f0036 0x208400c81730222 0xa64050885f1b52 0x25dc28788810126))) (q (q (w 0x1efc359871f0f66 0x22340c587b50f92 0x159402c887d0042 0x17342d083bd0752) (w 0x193c03e81d91106 0xb8a00cc01f009e 0x9c46888ad100f6 0x186c02c80191082)) (q (w 0x17342d083bd0042 0x193c03e81d91106 0xaba00cc01f009e 0x2ba200dc0c7187a) (w 0x28244418355187a 0x119c23881771ab6 0x6c410802108a6 0x52a00cc01901d2)))))))) (q (q (q (q (q (q (w 0x6e06c806b090a 0x29d404d8cfd01fd 0x225a027c171067e 0x2244312867f02ba) (w 0x21f4010801f0032 0x1446ab401980b2 0x78c1858db4803f 0x864bd897712b2)) (q (w 0x281200bc479002d 0x1463068167061a 0x155a035c30b1889 0xbec28f407d8ab2) (w 0x1d62049c019112a 0x21fa00cc8410032 0x26e00c80070212 0x225c4ca80fb00c5))) (q (q (w 0x16443e809b061e 0x64049800710fe 0x59418e801a800f 0x6e03d89948033) (w 0x2e1a02cc6470535 0x1d2a031c57316e6 0xee427d409387be 0x50414a409b83e2)) (q (w 0x16fc0458c528143 0x1e5423f813e8117 0x9745c585b90a92 0x12c40198b8f09be) (w 0x3de12f8cc081d3 0x207207dcd2310c1 0x20dc41d883d11ea 0x131c11f84c28213)))) (q (q (q (w 0x10bc30e87b50f92 0x44625885150c12 0x13ba098cd4106f9 0x1bb403c841b028e) (w 0x137c12e803301b6 0x1f20a0c60906c6 0x8e453e414798f2 0x35842dc414b8476)) (q (w 0x19ca0a7c13f0f2a 0xacc03e415d885e 0x3cc0f28179067e 0x5020b2c25d0dd2) (w 0x11846a0807d0546 0x120c0b287250d3a 0x1efc38f814b02ba 0x15b453e81a5069a))) (q (q (w 0x2c0c36f825d029e 0xd041a4836309be 0x12c44bd80330222 0x1ecc3a887bd0ee6) (w 0x18743da87c905aa 0x31743048515085e 0x1ed43e482d5029e 0x2c0c08883490682)) (q (w 0xd8c26f825d0ea2 0x1ecc4bd86df0962 0x182428a842f0c3a 0x24404e407d85f2) (w 0x51c06d414187ce 0x1bac245849b06e6 0x1b9a0a3c0770ed2 0x127c19f81490246))))) (q (q (q (q (w 0x59c16c8146829f 0x1c942308d41029e 0x16cc1a0897b0066 0x59c0bc80f2828f) (w 0x12841b980da829f 0x5020aec149061a 0xcfc0ae80f30916 0x51c3748763029e)) (q (w 0x16cc53e81a5047a 0x1dcc3df871f0ada 0x1ecc4bd80330f7a 0x1f240a5834d0962) (w 0x18743da834905f2 0x1f43048515085e 0x118409841418222 0x53c3b085b9067e))) (q (q (w 0x50409f81530f2a 0x1f243df871f0296 0x25ec01987bd0ee6 0xd2417c84b10f66) (w 0x18743da81110682 0xb543048515085e 0x50622684a08263 0x16e20a3cd4107ce)) (q (w 0x2e3a0b2c79704a2 0x113c1b985e7032a 0x11fc0ae849f0942 0x1dcc3d9897b0962) (w 0x1454217861d0f7a 0x65406d416f8c12 0x12841b985e7171e 0x1524332865f061e)))) (q (q (q (w 0xcc0b286eb02de 0xe7425887b312f6 0x18743de8773028e 0x51e21786090a2a) (w 0xb540a3814b067d 0x1ed43e487bf0e3e 0x182428a842f0c3a 0xce433541478222)) (q (w 0x152423e81658c8a 0xe740a3816702f2 0x25ec01987cf0262 0x10bc30e84b10f66) (w 0x4c616a86090a2a 0x59c2a481650435 0x12c1bc80e90942 0x9e41018b6309ba))) (q (q (w 0xb5409881a918ba 0x1f243df86fb0f9e 0xcc3de87730f6a 0x10bc30e87b312f6) (w 0xd0425885150c12 0x26ea074c1110692 0x113c24d413188fa 0x31e40f2414788a2)) (q (w 0xb643734165832a 0x1184251849b02ce 0x51c09f863f0c86 0x5942f341478e4a) (w 0xdd467a84e1069a 0xdcc0a387bf0df6 0xd2403e80e909be 0x25ec01981110682)))))) (q (q (w 0x1ef43b984b10f66 0x10bc30485150c3a 0x156c11b8a7c82cb 0x1f244d884b10ada) (w 0x5be304861d0f6a 0x1da0a0c1410945 0x4f40a0816702f2 0x59437586ef02de)) (q (w 0xcc3de8773028e 0xdcc03e83490682 0x25ec25880e909be 0x10bc30e81110f66) (w 0x9ec6090a2a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,572023679639806007),(2,11053810512768791986230996016244510650615994646534),(3,1409068),(4,1327236),(5,5755956174676348559388),(6,68625127698887796083860020096945283145),(8,10920940888539839766533),(9,10920940892388331929605),(10,802269773511268712308472545305),(11,1148547110347259999),(12,130881457555898974932819993),(13,1384605),(14,9445881516147971907686),(15,402938189412703410889899835394244791697424),(16,15237519568823499808815),(17,9445732883617782431840),(19,125357748953229),(20,1153058409173778534),(21,11611119748),(22,1693419987257712713),(23,16912810024),(25,13208400238713586335751),(27,11678236816),(28,132503030833310),(29,140200551866512),(30,36573843403010711197777952),(34,267918647371447312145606142390411403329257048249802758),(39,7140200546738917070330563790053393),(40,36574175462420083263275039),(41,22972247214594934089785348),(42,14496899225),(43,36574359938870220851544100),(44,15238055509823473541175),(46,17114259613),(47,16980516960),(49,18777455061148785623970305639182532633),(50,990887036516016261),(51,36574359970396518426009673),(52,21762362033678585266511876),(53,11437512811482538459183),(55,11342749858),(56,311979932621640291905047756806),(58,163424709612943488351884935172),(59,1783450743219552262),(60,1823983139865886726),(61,1384613),(62,299612623073596303113676234780),(63,1783483732595408962),(64,139104395952301),(65,1327253),(66,132506520723552),(67,70729171052471515541078167),(68,9187509983534218674279),(69,1153061708514549857),(70,1876116),(72,12986944728738331500553),(73,153824579472804742766611755791763164643332),(77,1085498364362252390),(78,129660245848911147956273160),(80,36574175462396992847945734),(82,13221798050),(83,11611086981),(84,70126147119322284827148440),(85,12550774947),(86,855786745887121511),(87,77682855977694953697222729),(88,129207985799341),(92,84628054184646193965113349),(93,9445818454209255964768),(94,140754200338633),(95,131952670023725),(97,140199074922521),(98,7424243366329741547411545810042926),(100,113643491687321268010688537),(101,1751925545827958790),(106,65304613132084923109248317402902478852),(109,59488916131983744046680402108340305954),(112,110512261300377),(113,140195785932825),(114,14462634679850527547410),(115,89464348038150891455520776),(116,2454446415864140009987534706024476),(117,89464975092333711976595481),(121,1765436344710070278),(123,108203214755541699262930991),(125,828762390618505244),(128,139103926198300),(129,89464311009554755215458329),(130,17181941931),(131,1153058409173942374),(132,5608377720137989718040),(134,1153061709051469926),(136,36573806527538610280366125),(137,1507497),(138,131953744748656),(139,1384596),(141,1805968741356404742),(142,10920981453922304860198),(144,12986944728738331598869),(145,1841997538375368710),(146,1148548759615135841),(147,128657692524572),(148,1121528261027111024),(149,12986944728738331992096),(150,121506639339669),(151,9150666052578913353831),(152,14093884494345342296155),(155,1153060609002373160),(157,115463853326544813659791391),(158,7971286586858180072906685038305308),(159,1769972933713297474),(160,12986944727089064575008),(161,102257265975320),(165,13134626772667739807789),(166,15532703507747539623977),(167,1765464383330459654),(168,13872496543862459277337),(169,1806001730732261442),(170,10403119255),(171,15975389331218904719396),(173,10884146518071693852718),(174,17979777343876691077638702284841396928895886135729569952694303),(175,1148557008569999456),(177,140203907735654),(182,100616656592982),(186,130857454583910),(189,237698391407338813264566026246),(190,15705120965),(192,95668317397088),(193,1343650),(194,88521223381088),(195,1499305),(196,139104127516845),(197,1693419987928916023),(198,76772730108775200369590369),(199,881449881962199249174848618501),(201,6004321182859828938082193601011720),(205,855786745819848854),(208,49183545469678380495379195807093956631),(209,13134568226422339739683),(215,1085478022726099097),(219,206718655995932),(221,108203325463027739284398121),(224,139102985781348),(225,1824016129241743426),(226,101166344372252),(228,13577375657532226052141),(231,129757741424773),(235,828755250638028828),(240,275381346365610842171006006553459637937088097895481348),(243,12618469227620675027031),(244,10847144912193109418018),(245,828762948092846232),(246,92919941062758),(247,140754468454587),(248,100616522457190),(249,11342741657),(250,115465624213968196416692265),(251,180759195041038193900940091401),(256,16980418717),(261,16979959965),(263,32040076413534073833144348),(264,125907571892326),(265,1638599),(266,8560081976655523119113),(267,127556637737062),(269,262470491963644309505084358662),(270,1396163717200535577),(274,9335110943978099605667),(275,130857454321766),(276,37782732347126299540922406),(278,129205166956700),(279,10957928986368522166313),(280,101165539098652),(290,1116992774757089428),(292,130855172620390),(293,11611168921),(294,132506789159014),(295,1040504),(296,1783495275655069702),(297,128106594902118),(304,106390158035981836828803097),(305,3991994022093162792976291258303359534369996806),(307,131957435752551),(308,3813588059175486950821526881412918122066788356),(309,9335137979316671602775),(314,138549739757608),(325,277313379838514095941922979846),(326,9408911437119402385577),(328,519972560441794387891505622361117085007878),(329,812122821726034709945124069384),(330,38085627938888943636160553),(332,1441214006856900640),(334,9335137999113048784924),(335,138549807513628),(336,17047036030),(346,71946574860353840919886549875855400968),(347,1396149973036613654),(350,136902688047206),(351,3691774914281344386526094347763736),(353,9187451440589568508040),(355,1711436585126076507),(356,12349415577),(357,1693493105988542489),(363,83565903912984),(366,9408681751338779066471),(368,824252201304350822),(371,13134617770966043172905),(374,111225640025578959595503664),(383,1139521217516175456),(394,11437512782895236112425),(395,1153061159563149356),(396,14093884494345543311407),(399,90170154393624),(405,1153058406153789536),(406,132506788896870),(407,139650796044470),(408,1058441031329284259),(409,136904835899494),(410,132507192090726),(418,59152755433118627688743013153593409540),(421,37178933551661625973080100),(423,1459208065542299652),(425,140754468831328),(429,140203773485158),(434,179226167279687),(436,314473947251642101741538902022),(437,1148550407473356902),(438,138553834274840),(439,1765436344911470598),(445,16980476000),(446,314468809833462620625018421254),(448,262470491963644302907209203716),(449,102815411495068),(450,7870446469858007073151727343763472),(453,8117540274417870086292),(457,277330608654923735874344075280),(458,30829600855720030204313616),(460,140754199715936),(461,100066899968028),(463,32039854976034099578814468),(464,36574359983906217661931561),(466,2875719),(467,1917132),(470,38387859393792603681300521),(474,102815411437700),(475,1071984266945257574),(479,100616656683156),(480,1144053409747542142),(483,13577312600539970215981),(484,9445877019149037715552),(485,1693493106324742248),(486,1693493106324742185),(488,4103508637620099009237859681225066066875645958),(490,761191908298293272),(497,4464575992128359211049),(500,833258850265514012),(503,12396716465226405969936),(504,402936862902867463297874351511683241156646),(506,140754468872288),(507,132505178546272),(509,132505178087520),(510,140754200109158),(513,7379400213567558066185),(517,140754200092774),(518,111225861386504545709629485),(527,100616656683160),(529,89464680084040121072164881),(533,1144035809843478556),(539,14564270176),(540,16711884896),(541,14563876960),(545,136903761928288),(546,119310501748832),(547,1144053408942366846),(548,1085496716101468262),(549,1117012018022514785),(563,16980353120),(564,14832345184),(565,76774907085813264256581728),(566,10330573032681254363156),(567,139103053258848),(571,7626822388622427979997767616880665),(582,140202699120736),(583,14966571105),(584,17047478430),(588,15369216133),(590,533621239635716111398738961430989110509584),(594,141301808111712),(595,9445732885817342951520),(596,8191345279406278180960),(597,9445732885817342558304),(598,1157564758855909473),(599,9445723876418527690848),(608,13134969080324750639205),(613,1116993323170463772),(614,1417381),(617,139654889193517),(619,842268249416818790),(620,1040503),(621,138548935098427),(627,7268562165474574245924),(629,1711436585059000412),(630,1080989266169634919),(631,103367622220598019336364105),(632,855785096552456294),(633,9334795684306259968096),(635,8560181062994285076582),(639,1085498367717720166),(660,1031432078150107238),(662,1153058407294222432),(665,8377209630332882304871629257629721),(677,1085496718383431782),(678,1417349),(679,55011880640527521374502937),(693,197370458325096),(705,132507057365116),(710,17181941856),(717,125905692557461),(719,106389641527147773028442129),(721,1026875694313054231),(722,131951865340016),(725,16980476138),(727,108203214796074094030086185),(737,77380587593334282597826662),(745,140754468315248),(749,141304358969440),(754,89464311009550906924777497),(755,1860053724232958002),(756,141304224751712),(760,15495773989154035900461),(766,500954135311920854818591356039379395412000),(768,141304359002208),(776,886401642488316187993707397158),(786,141304224686176),(790,131951865233467),(795,141304358903904),(800,120959769190533),(816,13208440776058035019814),(822,1720444884026638398),(827,17114832992),(844,14351864145614343290884),(846,14499438098204019703812),(847,14647012050793696116740),(854,4464643547225368592420),(855,15237406969484752117785),(856,3481897),(857,3547417),(861,3252489),(862,3350793),(865,58493130969887786348735114278743572510),(867,139104126632036),(874,1022576860309072855975221190697),(878,3514649),(880,3481969),(881,36573991003988746660323369),(885,3252519),(890,3449129),(891,3088681),(893,3547433),(894,3219755),(895,3547437),(898,139104126631980),(903,12282339497),(907,16912818341),(910,13134550210374361554989),(911,3547457),(912,3219781),(913,22972247214591635689095172),(915,3252549),(923,3514697),(927,12483526781),(930,3219821),(932,837770139897528360),(934,139648446742573),(936,3383639),(953,3514721),(956,16980459741),(957,3449189),(965,140204713058540),(978,139648849444990),(979,125355198283876),(982,109961364316249),(984,89070911914012),(994,1144053408338001964),(995,3416445),(996,3416421),(999,3383679),(1000,89070643478552),(1005,10330573032681254363144),(1013,12550750364),(1016,940942028867007175288410570820),(1074,2039961),(1091,140754468872236),(1101,36574175493949131160420397),(1122,12483231802),(1126,1139547059931512876),(1146,140204713058461),(1150,990910678767403141),(1152,138546787590263),(1192,83571004678233),(1193,871586559095469648253924147229),(1194,106389641527145573267013661),(1199,886458763938104537795170590761),(1200,104466155495577),(1201,1153058409979240617),(1202,1026930674324283433),(1205,1343509),(1209,4464621020978277064736),(1211,3383607),(1213,3383655),(1214,140754200436905),(1216,1400686012485402712),(1218,140754199969945),(1219,1144053409278304382),(1220,17181909145),(1221,132506722279597),(1222,226507516461160),(1223,170982179258472),(1225,886458763938104537794700689430),(1226,1343645),(1229,1441205211233648665),(1230,886400735498763035597200613417),(1233,3449175),(1236,16980476061),(1238,855784545655677080),(1240,3449209),(1244,1507481),(1253,17181941917),(1254,5755951672726592520220),(1255,1153058409979617496),(1267,120960776175769),(1272,855786745819873432),(1274,206716307038309),(1276,125907571646628),(1288,12349415587),(1290,828762948092846230),(1294,13134626772667739963428),(1296,11611218068),(1300,1153060609002799277),(1302,139104396026025),(1304,1148554810352140489),(1305,12349448355),(1307,11611168916),(1310,12550619199),(1311,1062952328209211555),(1318,7416311779893550694536),(1319,14093884496543493054526),(1321,16980484325),(1322,1384601),(1326,16912957485),(1327,140204713124060),(1330,16980344941),(1331,111225861386506744800010320),(1334,1343641),(1335,756671264362012712),(1338,175926021333001),(1340,1144046262788399291),(1341,13577312604388730871825),(1342,13134626775416653520932),(1344,1153060609002873052),(1347,9335083933374847615004),(1349,128654404575399),(1357,1396180759362289671),(1358,13872496543862660800585),(1359,1630311),(1360,16980345005),(1362,307042983687591156904517713964),(1365,36573843362444225194147860),(1372,84628054328766330044620820),(1374,1080989268317249641),(1375,32644797613767974040444964),(1376,2109588490735310581555671108599816),(1383,14966800539),(1384,1507485),(1386,140204444623017),(1391,10330847766002486419464),(1394,139646433435767),(1398,104465886789671),(1409,103367511445551387431854150),(1414,1693419988264558633),(1416,12282175636),(1422,12214804599),(1427,38387305919409498479984711),(1431,129205368479917),(1433,1026930674324283495),(1436,104466155413667),(1437,1080989263015518249),(1441,13208364209366676987945),(1444,131952268050544),(1448,140200283398314),(1454,12215083159),(1457,89464237222574612355031048),(1461,12483657884),(1462,10920981455022487576612),(1463,140204444623049),(1464,3023145),(1466,111225344855152482161369129),(1469,9298280537558256238664),(1475,89464679944432381115793433),(1476,84628386437713650757304337),(1477,2576128492272046993798200480104454),(1481,3763460089245669244944),(1484,131952268189808),(1501,107598382910851810972770345),(1502,1720444883154165819),(1503,8782738975627823879990097253441544),(1507,217903743338447536076510928916),(1510,905319193217540233),(1512,693303852728149318016837033992),(1516,139648446742653),(1518,111225861386506195044180016),(1520,13134590746069945851940),(1521,124826276857169123925016614),(1527,139103590645933),(1528,14093884494344469831742),(1529,128656552034344),(1534,14093884496544901898271),(1535,1441185968370688017),(1538,14905536726140376105006),(1541,1157564200911765600),(1545,139102986543277),(1547,10330573020586223763473),(1551,140754603065407),(1552,131957100478576),(1555,89464347776934416151093256),(1556,138554170245244),(1559,89464348029139843910148101),(1562,9335137999115062149160),(1567,15369281580),(1568,115457101795695841719967806),(1569,84628054220671142089334792),(1576,3800421132487614603289),(1579,10920972448372451778596),(1581,15237560108916391993363),(1582,13134563722822712401961),(1587,113945612425733335698423846),(1588,1787970838340345860),(1596,14499438109751106387972),(1597,4169428086949006385193),(1602,100616321048724),(1604,9298014799894762520700),(1605,215510050996295),(1606,212947450041573385342862540804),(1611,111225344864159682825420845),(1613,1148557009912266936),(1614,16711606420),(1620,84628386433217747979804692),(1636,3984960646211910869033),(1639,1153060605310484524),(1640,1507365),(1644,111225344864155832655675433),(1650,108203214755541699262816303),(1654,92919806754840),(1655,1148557009375559900),(1656,7969822189595405746312),(1658,10920927395333613625352),(1660,1337635617702215768),(1661,299617156656059768576068075556),(1664,12282306708),(1665,36573991008492346287743012),(1667,84628386370159656816549908),(1670,128656551936028),(1673,10330613570576129925140),(1680,131952738082928),(1695,103367511432038939214995487),(1700,140754468823213),(1703,101166412406917),(1705,10920981455021548027940),(1706,977366891315003420),(1707,89464975272481545563455496),(1711,206716307046455),(1716,1031437027764445348),(1721,1144039661892304959),(1722,1693423287000637465),(1726,130307900031163),(1734,89464975092337560468619289),(1737,1139539363417735222),(1741,17181941965),(1744,1080989268317118505),(1746,11611168925),(1747,139104396091436),(1748,11342651436),(1750,2292179711696774707165239630397465),(1752,544994935452770340),(1754,1396170314471628838),(1770,1135008819244875816),(1771,11073323048),(1773,11437512780695071825939),(1776,132506520723620),(1779,1499289),(1786,11342749740),(1787,13134568225872583958569),(1791,12483272824),(1792,7379400247656378327068),(1797,16980517101),(1798,89070710726742),(1800,13208400242012188368963),(1815,102266796236863),(1818,13577312605488242532397),(1824,945879886451055117350778314799),(1834,1693419988264460329),(1845,1333157856799498247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc04e815d01e5 0x29f40d2814b047a 0x11843b081530ada 0x53c251814105f2) (w 0xdd467a813d0dd2 0x1c7c07484df06e6 0x1ed43e487bf0df6 0x25ec01987bd0ee6)) (q (w 0x1824217861d0f66 0xd241a084b10a2a 0xb6c07d409d8222 0x6c40e40e99046) (w 0x2cc63c80e481f7 0x3a40f182b70572 0x25dc43680fb02da 0x1cc1a683410066))) (q (q (w 0x25ec07b833f02ee 0x27413984b10f66 0x1efc38f811100fa 0x182428a842f0c3a) (w 0x6a40ee820280e7 0x1bec04e827300e6 0x1454217861d0f7e 0x402039c2f70c12)) (q (w 0x1f600386551a92 0x75a04ec4390c69 0x3142ec40e583f6 0x3a613c8228818b) (w 0x33d207bc61b049d 0x12e403a40fb845e 0x25dc4bd899d1326 0x36d2088c1df0c2e)))) (q (q (q (w 0x139427185a7183e 0x4f630b897712f6 0x8a0a0c7b31abd 0x120c69f40238302) (w 0x133420382ae828f 0x38e071881e82bb 0x80a0b2c4cd1329 0xd8c09e86f105ae)) (q (w 0x43428681df105e 0x186c127883d1046 0xf94031413d84f2 0x18e0d4851904fa) (w 0x1a0b3c98b000d 0x93c49a415d82ba 0x5be127894282db 0x20cc005842d178d))) (q (q (w 0x5ce05a80c7019a 0x12dc5c58b270b5d 0xf7c240848504c6 0x141c2d683e507d6) (w 0x4fc0a38c8a82f3 0x17fc321836909be 0x2f8c336866703ba 0x25ec3e7813102f2)) (q (w 0xf941f583df0ea2 0x33ba09fc5070b5a 0xfdc011414788e2 0x5e62c780068047) (w 0xdea0bfc54d0fa1 0x62600384670312 0x20720cacbef000d 0x1c0b2c2fb02ca))))) (q (q (q (q (w 0x28a400341ab85f2 0x104a0dfc4670c4a 0x1a0e9c475019a 0x6a435641d79466) (w 0x207c676831e83b3 0x62426c824f0742 0x78c02f883683c7 0x7963128a8083c7)) (q (w 0xdec0f18a531065 0x78c17c883a83c7 0x78c0b2883a83f3 0x1a0b2c1f9000e) (w 0x5fe00380ab02fe 0x11d404084ad0ca9 0x5fc41282f3103a 0x93c30d865b000e))) (q (q (w 0x2060d5883b02ca 0x272c4d48e0b0959 0x196c04082f7103a 0x20ec0b2824f0c36) (w 0x5342f840818356 0xe9c2c8814682ff 0x18040b2883c828f 0xbdc44341658b1a)) (q (w 0x20f433f88f5103a 0x17440e41ab8102 0x19620f1c081107a 0x1c0c187790486) (w 0xbdc0038b2f1672 0x20f4412832516a2 0x78c17981e30102 0x7e6105800683c7)))) (q (q (q (w 0x325a105c57316e9 0x99c092421984fa 0x502092c2eb05d2 0x142c5a1822992f6) (w 0x8be091874e8457 0x25ec5a1836d1065 0x1834324861f0f66 0x33446a942338a16)) (q (w 0x8de0ef87bf0df6 0x20dc11b89510c4d 0x8cc41d81650356 0x7ec158861b05c6) (w 0x14e405441ab8a16 0x8ce21689148153 0x4415a825500e9 0x3be37d80f101de))) (q (q (w 0x3c62f280131919 0x25ec5a185a31325 0x10b4311423792ee 0x8f64bd87b30c1a) (w 0x384421180130221 0x1efc4bd80210df6 0x44614281df0f66 0x8da119c2330c4d)) (q (w 0x26340d581df0a16 0x33e211bc50b0c1a 0x2c3211fc50b0c1a 0x446285860d0222) (w 0x4434c86e50361 0x2ae204bc0971572 0x68404b80ef0676 0x1acc0ef850b0206)))))) (q (q (q (q (q (w 0x310a04bc0310df6 0x1a7409180410022 0x25c1b2872b0e62 0x3c412a80d90d66) (w 0x142c0ef86fb0062 0x2a40588c208023 0x1eb41aa8d6906aa 0x67c34e81a7000e)) (q (w 0x3d41b282050e56 0xd840088421086a 0x13944af80310972 0x376c4c98e110376) (w 0x1efc4bb897b0df6 0x142c0fd860d0f66 0x44411b84bb03be 0x2a448c40118356))) (q (q (w 0x188c54f84210f5a 0x7ec30681110022 0x4611b81ab0a16 0x10b411e89811325) (w 0x77c285860d01ba 0x189a008c1ab0022 0x1af400f40978a16 0x17741b283eb0e62)) (q (w 0x1b0c25040a999b2 0x2c41d283648163 0x36607380950096 0xd941bb8337040d) (w 0x48c3b287310162 0x142c19c80d90236 0xc3c0a2803103be 0x1ef43b9823f0616)))) (q (q (q (w 0x77c4c9860d09ca 0x25dc285897b12be 0x1da06cc0970f66 0x4c103869f0122) (w 0xcec06583848027 0x105400982850506 0xc2c06c804501be 0x257c01881450972)) (q (w 0x264c70881bb09ca 0x1d444bd87370ee6 0x25c3d987bd12ee 0x77c285860d047e) (w 0x24646f088e28027 0x1eec37080a9122a 0x440768b431abe 0x77c2858203033e))) (q (q (w 0x15ac009842f084a 0x48c28582830c1a 0x1cc418680350616 0x4c217842506ca) (w 0x142c306898e8027 0x1efc37d80128063 0x4e285860d0c3e 0x1392022c6bb00ed)) (q (w 0x142c30680130ad6 0x8a44af401383be 0x142c018801300ef 0xc428580768027) (w 0xd8c633802c80ef 0x1b1c6648704805b 0x1da048c6510aca 0x119c0488c0b061e))))) (q (q (q (q (w 0xb447740918026 0x18341158933010a 0x247400981df0a16 0x1a042c0911282) (w 0xfc4246803905f2 0x28fc70640398a16 0x1c0e682af0b1e 0x247c37d803905f2)) (q (w 0xbd418787bf1176 0x257c180860d0c3e 0x4c0a0897712f6 0xe628581df0022) (w 0xe431b830f123d 0x5044bb897b12be 0x245201cc0130a16 0x21448c80390456))) (q (q (w 0x246115892e8073 0xbe400381cd14d9 0x43a04bc0850022 0x12bc246812d179a) (w 0xba411081810046 0x264c00380d105d6 0x25ec45f863705f2 0x11141fb82f51ae6)) (q (w 0x357c18088e70f66 0x24401880770456 0x21401c802d012e 0x77c285860d0562) (w 0x7a009c0130022 0x81c04a8377008a 0xd418582850bba 0x13940188993028a)))) (q (q (q (w 0x1eec37087b312f6 0x183458687bf0df6 0x44076801300ee 0x213a008c50b03be) (w 0xaa009c81d01ba 0x190c620401f80ca 0x20dc09482c88047 0xae30d816f0186)) (q (w 0x18b2016ca111691 0xb2018c8c30036 0x1a016c2db1a9e 0x6c42b85d305ee) (w 0xdec17b8704806b 0x215c0158035095a 0x19da01cc65b0036 0xe40188943024a))) (q (q (w 0x19669082ae808b 0x141468565147d 0x203449782f7000e 0xb3c45581fb11ae) (w 0xec04780350ce2 0xc040328b990322 0x6c42b8943008a 0x24fc01c8031022a)) (q (w 0x101c0e040058056 0x1603280050976 0x1692018ca3f000d 0x1401cc9410036) (w 0x140168836800b 0x14a420482ae800b 0x25ac654403b838e 0x6c42b89191a42))))))) (q (q (q (q (q (q (w 0x1efc359802d106e 0x196c01d892f08ee 0x22ac3068005095a 0xb441b8115059e) (w 0xee01a802b127e 0x13e435783610a65 0x10b407c8aab0dae 0x2d4032404581ba)) (q (w 0x302c1878919008a 0xb3c45580350076 0xac49f8169022a 0x20dc002801b10ae) (w 0x309a002c039005a 0x72c003402b808e 0xd60dc8006805b 0x1a01cc1b3000d))) (q (q (w 0x8d4036403b8b32 0x1961118006808b 0x1a036c243000d 0x28dc00340778b12) (w 0x23e5978006810b 0x1a048c23516d5 0x8d454540979912 0x32e59c80068153)) (q (w 0x1a06ccda5000d 0x1c3c00340df8b06 0x3be0d7800681cf 0x1a078c245000d) (w 0x2a8400340f58662 0x44626b80068207 0x1a08ac59b000d 0x153400340ab8156)))) (q (q (q (w 0x29e05380068237 0x1a091c447000d 0x73c00341258496 0x4b611280068253) (w 0x1a0a0cc13000d 0x8d404341459442 0x5be2668006810f 0xaba003c01f000d)) (q (w 0x7e0428009005a 0x60608d80ab0011 0x60a016c02d0011 0x3144477418382de) (w 0x1dc3bc41a1923a 0x1de33e865314be 0x10f4004808311f9 0x60c0558dfe834f))) (q (q (w 0x36606c81828357 0x60e462873f09b5 0x6be424854f1039 0x68645781a11075) (w 0x1dc0c080d90305 0x101c08140778c36 0x25220c1c01f0207 0x186c12781830356)) (q (w 0x314448a407780ee 0x30fc01d84d48357 0x6ce04183be8363 0x20fa0dcc00510e9) (w 0x6ac41941bb835e 0x110c51841ab914e 0x15941a988ee8383 0x77c0d48abf01d2))))) (q (q (q (q (w 0xb4c4e7889d11ce 0x9e4086809d0872 0x1a0c03b8ad510ce 0x72e34183f4838f) (w 0x43404e82d30341 0x1a0c1cc8ad510f2 0x13415f41cb8396 0x6ac0d480fb0af2)) (q (w 0x1a0c0868439139e 0xb4c30d80e304f2 0x1a0c1cc807715aa 0x1a0c0e381cb013a) (w 0xbac0aa82dc81f7 0x3ee0e080fa8357 0x51c07d86830115 0x3ee17c80768117))) (q (q (w 0x30c08680e30342 0x1a0c0458b6f0c36 0x1a0c09e80768117 0x207c0458b6f1052) (w 0x22e341897d0116 0xc9400e89630355 0x1da00ec6830116 0x186c00e88c505e2)) (q (w 0x743418988803b 0x22e17b8076803b 0x186c12780fb1291 0x7430d824f0782) (w 0x434045885c821b 0x7600e861b049e 0xf044a482f901b1 0xaa209ecbd9021b)))) (q (q (q (w 0x25220a3c2e302de 0xf2209ec13d037e 0xbf442e41a18c4a 0x6844a4813d021a) (w 0x541b8844a821b 0xd1c03f84130e4e 0xb1c066845308b2 0x21743268c5d0992)) (q (w 0xd2c35987c90f8e 0xb2c3df87b505fa 0x145c21988dd01da 0xa8443d81a9128e) (w 0x21ec0268cf480ff 0xeac251413d8542 0x9a423d839f08b6 0x10cc46e8819123e))) (q (q (w 0x251c1e0885d021a 0x1dcc05c813d003a 0x1ef43a886b30df6 0x17ec31187b30f7e) (w 0x31745dd84c90346 0x10cc37181a90a2e 0x1fc4a483c110ba 0x21ec00e8947021a)) (q (w 0x2b94064407f8542 0x1fc3e487b50193 0x251c150887b021a 0x10cc313407f803a) (w 0x686150887b0a2e 0x1c8422b847b0939 0x3e20d5c015073e 0x9a206bc0d7016e)))))) (q (q (q (q (q (w 0x131c1a284b508f6 0x1bec01581ab143a 0x1dcc572891f01ae 0x1ed43de87510f92) (w 0x20640d087b30f7e 0x2e40d4851711ba 0x15ec150887b0866 0x217408685cd0ada)) (q (w 0x1fc2bc89490782 0x68203fc01d128e 0x1fc09e86b10f76 0x1fe00e8947021a) (w 0x1fc36e87bd0191 0x251c08682a110f6 0xf043a6407f803a 0x32417e89488193))) (q (q (w 0x12640de87a4827b 0x11ec48f41a1932a 0x68442e41ab893e 0x1fc49a813d0343) (w 0x1ef43b981aa80ff 0x254a09ec2cb08aa 0x145c31387bd0ee6 0xf0442e8123126a)) (q (w 0x43421982a110f6 0x6ae03f801d128e 0x21ec0d5813d1291 0x251c08684330542) (w 0xf3443d413d803a 0x34c05841ab8542 0x2e2468380f90726 0x68c1c080b701ae)))) (q (q (q (w 0x217449a80b90a2e 0x25242be83c10246 0x1f24150887b1032 0x1d943de87730f6a) (w 0x4f40e1879302a6 0x1fc0d587bf0d66 0x744a3810d0866 0x2172058c8dd0b9a)) (q (w 0x2c417d80b781b2 0x341c47840b180fe 0x2140b380b50a72 0xa8443d81290f4a) (w 0x4340d587bf0d66 0x1fc0bc801d128e 0x13ac22e80b68173 0x1ed43e380b9126a))) (q (q (w 0x251c086807f0356 0x261c32c40b7803a 0x2522069c5531b4e 0x2de03f80d3016e) (w 0x2e449a85170fe1 0x116425183af0756 0x1f1c3e482a110f6 0x6ac3de87730f6a)) (q (w 0x744a3810d0866 0x1962069c0b70162 0x13240cf82af080e 0x145c2518aa50756) (w 0x217422d80b9126a 0x34c4a483c11b4e 0x1dcc05b80b1072e 0x6ac3da87bd0f92))))) (q (q (q (q (w 0x21ec086843300fe 0x744a385cd0542 0x5a442e407f91ba 0x10aa058c07f0782) (w 0xbe400340b782d2 0x5840b480b710ba 0x5dc03f80b11292 0x6dc42c400780fe)) (q (w 0x2074220805480ff 0x186c127885d0186 0x2c6127885c80ab 0x2c2031c06300f9) (w 0x2f40d7407d8c36 0x215c33e8c7b10a6 0x210c02a883f003a 0x1540dd40b180ee))) (q (q (w 0x216c07488530112 0x20fc0ef80770162 0x226421807d00aa 0x2c633e80fb10b5) (w 0x13dc01440b780fa 0x15405b83330816 0xbe442d40298112 0x1e8c1e3858d0173)) (q (w 0x9f40d48b870dea 0x20741fe884900ee 0x215c01488530112 0x2c402a883f003a) (w 0xa616f82d300fa 0x2072044c5db0655 0x212404e898500c6 0x20fc00e8857057a)))) (q (q (q (w 0x214c07d885b00aa 0x18e01480b7020e 0xa4c1428bbf0e75 0x207442781af009a) (w 0x186c1b883e51aaa 0x15441f80630a0e 0x326c210801d10ae 0x15607d885b0052)) (q (w 0x326c02a843d1091 0x27407d885b0052 0xa603e80b70052 0x15c414887db0435) (w 0x299c14381fd0ace 0x4fc09881dd05da 0x13f430485ad0cc2 0x1ec202ac7cf12f6))) (q (q (w 0x24416880a703ae 0x194c6cd829c80c7 0x1e4602407d8cfe 0xaa406783b4814f) (w 0x164414e40b18556 0x8c40588090816f 0x1ed43e480c48163 0x127a05ec7bb0dc2)) (q (w 0x19642298101002e 0x1c841a780bd0aca 0xfac03c80f30f36 0x30bc2fe83e507be) (w 0x210c6f3881d0866 0xc1c19c885d139a 0x1f7c1848303060a 0x1ef43b987bf0df6)))))))) (q (q (q (q (q (q (q (w 0x14740db87bb0dc2 0xa442c885b050a 0x2f6063801e802f 0xbd44e6899b103a) (w 0x6dc3df871f108a 0x30e142802910b2 0x191c4278a4f06f5 0x216c3d987cf0186)) (q (w 0x21640db884505ea 0xc62062c5650052 0x183418a40cf8c0e 0x266c40e80631086) (w 0x1f3c4bb80cf139a 0x6dc3df871f0f66 0xbd4142802910b2 0x10dc2014063908a))) (q (q (w 0x3542548193019f 0x5ec23386ed185e 0x11e424b807901e6 0x181c323866b17fa) (w 0x177c1ec80990186 0xcfc0b08063018a 0x25dc42387df002e 0x1bec38f87b30f9e)) (q (w 0x6dc3dd86e10f7e 0xa1401488590a3a 0x5e42282f510b6 0x104403cc0850f61) (w 0xec0d88129032a 0x12a40678d568077 0xac40bd8467072a 0xcbc5fe8479092e)))) (q (q (q (w 0x196c30386470cd6 0x68c06183d90132 0x18c0b080c50bbe 0x214c00b8301067e) (w 0x211417a885b0076 0x1c7c3d987cf0fbe 0x1ed43e487bf0df6 0x14740db87bb0dc2)) (q (w 0x5e142802910b2 0x20c171806505c1 0x46c03c82a5018e 0x215c05881fb002e) (w 0x44404140178052 0x874427403b828a 0x2074421803b108a 0x5c41f82db059e))) (q (q (w 0x2c40db87b312ee 0x214a00bc02910b2 0x20fc10983ad0422 0x210c16781f10492) (w 0x19dc53c885d0016 0x213c42b802910b2 0x4c0cd884280c7 0xcfc07c830101a2)) (q (w 0x1c7c32c806302ee 0xa040db87bf0d66 0x2164427842d016a 0x2114063881d0052) (w 0x2c442b801705e2 0x18c116810080c7 0x5c178884510b6 0x18c1c182ae80c7))))) (q (q (q (q (w 0x5c178884505f2 0x68c04984c880c7 0xe8405083c718ae 0x38d42b982e70416) (w 0x1f7c00781d110a6 0x1eec37087b50f92 0x1efc37d819f0406 0xa442c851d036e)) (q (w 0x1bc41f80090502 0x5c0318083055e 0x1bc157400f90ae 0x79c2a540178106) (w 0x55413582cd0152 0x93417f8433109e 0xb4440e8d8d1092 0x1ecc3a8830f1086))) (q (q (w 0x20c0db87bf0df6 0x1f442e860704f2 0x244175802910b2 0x2122031c017107e) (w 0x1bec6c6817705fe 0xa442c81b70f7e 0x4427406f8106 0x258403cc4f31086)) (q (w 0x18c19f806f103a 0x6dc3df871f05d2 0x217413c802910b2 0x244157819f00fa) (w 0x18e0418017107e 0x1bc40e82d100f1 0x67c0318301067e 0x1c7c03e82af10ba)))) (q (q (q (w 0xa442c81b70f7e 0x5c41f82790106 0x5e00780b10172 0x5e00b811b0f61) (w 0x2172031c1270cb1 0xdac421884500b2 0x1ecc167803b065a 0x1660148859036e)) (q (w 0x216c0938da70cb1 0x3d40ce80650e7e 0x16409282e303e2 0x3c01480b1006a) (w 0x17840314035802e 0x26c3f58105066a 0x2174427800b1086 0x24417c885b00fa))) (q (q (w 0x5c007802910b2 0xa640f0400b806a 0x18041a9400f82ee 0x57c2c28d0c802f) (w 0x29942ec4017802e 0x16b40db87bb0dc2 0x140c140801710ba 0x216423381e510ae)) (q (w 0x5e05c800b0052 0xabc0de81d10f61 0x21241aa8a86806b 0x1acc17c8d1310b6) (w 0x6f405a81b70f7e 0x5c063881d0106 0x285202cc02910b2 0x34402c883f059e)))))) (q (q (q (q (q (w 0x20740bb843301f2 0xd405a80c70106 0x6dc3df86b3002e 0x1d2031c02910b2) (w 0x10c02488570042 0x216c4248a2d0a12 0xbe44fc80ff01f2 0x6f441f81770866)) (q (w 0x20c02c881d0322 0x2c42380b5018e 0x1efc35987b3002e 0x210c0148859036e) (w 0x2200bc03500c6 0x30fc08a40218196 0x5e01a80170087 0x216a01ac1810e7d))) (q (q (w 0x3d201ac0350306 0x215a024c12d041a 0x2dc328400f801e 0xd431b80b900b3) (w 0x1d7c63484c280c7 0x1ed40d684630f92 0x15cc0db8db105f2 0x12c427e806310ae)) (q (w 0x216400b88530016 0xe5c22980350052 0x6b40d2872280c7 0x215a032c4c50986) (w 0x1942b2857319de 0x10643da80b30f92 0x1154212885b0c3a 0x1f7c42784ef00c6)))) (q (q (q (w 0xe5c229803509fa 0x18242f38751089a 0x214c258802910b2 0x18e227800b002e) (w 0x15942bc8cef10b5 0x19601a801710a6 0x6da02cc67f00b1 0xa442c80630f66)) (q (w 0x1be014807e80c7 0x3214209819f09cd 0x215a03cc609018e 0x5c429857300ca) (w 0x1e420f4065806a 0x1d7c17c846080f3 0x1f61d8834f0e4e 0x1f2426284c3035a))) (q (q (w 0x13f4039806f0f6a 0x5c429800b0962 0x1fe01a802910b2 0x1a7c06d855918b5) (w 0x1d7c70080670dd6 0x83c22f8371109e 0x63c0d283b100fa 0x1f246fb84c50986)) (q (w 0x1bc3d987b512f6 0x13f430488470fbe 0x5c429800b0962 0x1fc01a802910b2) (w 0x18e229806300ca 0xd417c867710b5 0x164007881c80cb 0x211c20980b5018e))))) (q (q (q (q (w 0x1eec37087bf0e3e 0x6940d682f910b6 0x1f242618347098a 0x12c427e806f0f6a) (w 0x5c429800b00ca 0x3e0148859006a 0x128c1d5809500a5 0x2074009817701fa)) (q (w 0x1acc031800f087e 0x37dc3de87730f7e 0x13f426281ad0986 0x12c403787b50f92) (w 0x214c00580731092 0x213c2128035002e 0x3e014885900ca 0xb3c0d9843f03d5))) (q (q (w 0x20fc007884300f2 0x13f4262819f1bee 0x12c403787b50f92 0x2c03280731092) (w 0x216401a801710a6 0x11ec1cf400f8052 0x4e251849f0756 0x5840bb80e11039)) (q (w 0x10cc009884e80a7 0x154c02981f3103a 0x67c0d6800f024e 0x37dc26284c3107e) (w 0x212425884fd108e 0x1dcc3e4800b00e6 0x1bc3da82f90f7a 0x18c014885900ca)))) (q (q (q (w 0x3e00b8853006a 0x15942b9878b10ad 0x214c17c885b001e 0x632007c035002e) (w 0xb6c070805b19e2 0x210a029c0c7087e 0x14c41f83e31622 0x21240078609018e)) (q (w 0xa442c803500e6 0x14e00b88530016 0x15ec00a872704a1 0x9e40ec899b0056) (w 0x13f430481a91776 0x5dc21980730962 0xc3c1f480e48057 0xac41f8177067e))) (q (q (w 0x1ed43e48053103a 0x1efc38f86b30df6 0xd4007885d00de 0x2164005801710a6) (w 0x2c0a587df0052 0x1f2401a801710a6 0xa442c806f0f6a 0x103402f88568057)) (q (w 0x2c27e87bb0dc2 0x1bc17c885b0056 0x217401a802910b2 0x2e00b8853001e) (w 0x7a2007c5151539 0x315c62e81a302b6 0x1ed437d87c9023a 0x5e2b981a90f7e))))))) (q (q (q (q (q (q (w 0x36c43d185d90796 0x145c2b9827d029a 0x22c4a340298352 0x1dc10084d28057) (w 0x65c63d8226806b 0x5f431582af0aba 0x69c0e98ad11352 0x327447888b1087a)) (q (w 0x25244e58475015e 0x33401a893505f2 0xa8443d802b0016 0x251c00e894300ee) (w 0xd617b800a8057 0x250c17c80c91291 0xac6f388b10142 0x2f440c82a110f6))) (q (q (w 0x12b423387c480a7 0x20f4003861b062e 0x2a02cc02b00a6 0x18e17d805b81b2) (w 0xa202cc0591292 0x1c4a180590142 0xac40c8053107a 0x1e49a82a110f6)) (q (w 0xd2014c2f70301 0xae00381230402 0x1a029c0cd0015 0x47c5ec40078342) (w 0x1e0158949000e 0x2a015c4690015 0x7e400540599396 0x19e060800a80cb)))) (q (q (q (w 0x2a037c0f7000d 0x17a42964079830a 0x170c61a835280fb 0x219c1fb84fd09f2) (w 0x143c0dc86250a2a 0x38c037407f84ea 0x21c2042c8650c36 0x1eb2045c4fd0a16)) (q (w 0x382c2d5409181da 0xd64d480348127 0x1f4c5de88bf0302 0x152c1b084171346) (w 0x9ac3038e0b0126 0x24bc127805f084a 0x229c00089148127 0x247400088ae812b))) (q (q (w 0x23b428c89308133 0xfba04dcda1003a 0x4e400540af845e 0x2ce5ae810e8163) (w 0x2de4988a5f02d9 0x10b421281851065 0xba4180891512e6 0x2940da819910e2)) (q (w 0x11d405b86c7132a 0x17425640a582c2 0x74c08584a505c6 0x195456880a50036) (w 0x186c4d486c70b9a 0x20ca00dc475016e 0x1bf41b7814f0876 0x9041018259043e))))) (q (q (q (q (w 0x189c3df86ff0df6 0xa04402842112e6 0x1804235405d8a3a 0x2d7452682e2814b) (w 0x9c05284ad064a 0x21c4180805d03a6 0x154c6be809f0146 0xe9c0228191036a)) (q (w 0x941e181190f4e 0x6c09c813500c2 0x1b1c2e680b70c36 0x2b4432a819f0aca) (w 0xbc445f89951352 0x24ca00dc0cd08ea 0x6c005405d85f2 0x1a00dc05d05ee))) (q (q (w 0x2b7c157405d8c6e 0x2ba030c19f03fe 0x11e6c68209008e 0x2d46898c17015d) (w 0x10cc023819f055e 0x524090846c808f 0x2de3008006814b 0x279a05cc4710281)) (q (w 0x259404d40c18876 0x1be044806e8137 0x2ae2044c6090d59 0x144c10c40c3886a) (w 0x326289820a818b 0x184203fc51700fd 0x184c09d40cd8c12 0xe601c8048819f)))) (q (q (q (w 0x3902006c4290019 0x1dc07840498636 0x34e03b814681a3 0x4a06ac30f02e5) (w 0x19f400340138682 0x36633f800681af 0x1a06dc325000d 0x171400340e382c6)) (q (w 0x3a6193800681cb 0x1a078c35b000d 0x123400340f58bb6 0x3ee33a800681ef) (w 0x1242003c67b000d 0x196c25640fd8cb6 0x41608c800a8203 0x2a083c4750015))) (q (q (w 0x4d4005410b88de 0x2e099800a821b 0x312072c0e501f5 0x7542d3811d16e2) (w 0xaaa07dc21702ea 0xac209410f80a6 0x1c7419f411180ce 0x1ed43e487bf0e3e)) (q (w 0x5dc12786070c3e 0x4ac3218392822b 0x38441d41198942 0x231a070c16102d2) (w 0xee17982f70076 0xaba08ecd0101a1 0x21e401d80530e2e 0x24cc27e85170077)))))) (q (q (q (q (q (w 0x37c018411f849e 0x20c02982f3118e 0x93c0a580ef023a 0x386070829e81bf) (w 0x9bc0fd80df0075 0xbcc05588c68077 0xa0408e808300a6 0x38419f803b0372)) (q (w 0x44c16d8dd5061e 0x1efc38f81fb1266 0x47c30f87b50f92 0xaea01dc24f0c0e) (w 0x340c1a684b500ea 0x9fc11d84c9098a 0x6440fb40758472 0x2d404180ff01f2))) (q (q (w 0x1240488075028a 0x44c16d8dd51076 0x1f3c4bb81fb11b6 0x1f243df86b30f66) (w 0x93c303861f0f6a 0x5a414f407591de 0xec03a80df9076 0xcdc52a8933023e)) (q (w 0x1d60c388ae8077 0xcfc08982db01bd 0x1c7c01d8075061e 0x93c303861f0f7e) (w 0x379c04c403b823e 0x33c0bd4099849e 0xcfc02581db019f 0xbdc67a81a90406)))) (q (q (q (w 0x22bc00f830f04f2 0x31c04c89b905a2 0x21e4499881501da 0x1c7c3d987cf12ee) (w 0xec30f87bf0df6 0x12e1278607023e 0x13467a82f300b5 0x21e4499804b1076)) (q (w 0x47c30f87bf0df6 0x37e127803b0c0e 0x2d402981690185 0x3860c088c68187) (w 0x24cc0268cf501be 0x1efc025883b0df6 0x21e4303811f0c3e 0x293a025c24f0076))) (q (q (w 0x181c5f884810232 0x2ffc4b9891d049e 0x93c219877311b6 0x2c0c1be40df82ee) (w 0xa141f58bdd1726 0x10cc3a8860700aa 0x1561898311049e 0x1540238283015d)) (q (w 0x247424084a10256 0x5dc06f83110626 0x236c40a824f0866 0x15f202ac7730f9e) (w 0x5426484c70aaa 0x541d48c28802b 0x3cc03087270e8a 0x9e4141808f04a2))))) (q (q (q (q (w 0x1f243df86b3102a 0x93c303861f0f6a 0x231c18983110602 0x2bb410140158612) (w 0x20a030c7bf0df6 0x6a415780af8196 0xbac0aa8061033e 0x18419d801480c3)) (q (w 0xc3c18488af118e 0x187c41d842d0602 0x5643c824f0c0e 0x602030c11b012d) (w 0x16c17988c704f2 0x3f204bc87904f2 0xac254810d02b2 0xcfc0b0816900a6))) (q (q (w 0x25041fb8015012e 0x1eec3708055086e 0x1efc38f86b30df6 0x181c30f87b30f7a) (w 0x93c41d88ef10f2 0x231c1808060802b 0x16c0b482f3067e 0x18612783ad050a)) (q (w 0x15403080151239 0x1ecc43c89331076 0x1bec359871f0f7a 0x187c3dd86e10f7e) (w 0x93c303811f0076 0xbcc07040158096 0x33a02ac05b0097 0x76c17b833f14ea)))) (q (q (q (w 0x26e416888af061e 0x9e40d482090406 0x1f3c4bb881500aa 0x1bec00a809901da) (w 0x187c3d987bf0e3e 0x24cc08f803b10f2 0xd200ac24f0c0e 0x1ff405089191c16)) (q (w 0xd6127891510da 0x605e824f0002 0x26c4438818b0371 0x93c38a87190daa) (w 0x28c1c8403b861e 0xbdc0588045013e 0x2a7c01d833f02c2 0xc3c127861b025e))) (q (q (w 0x27c059403b817e 0xbdc058810d008a 0x89a022c33f02c2 0x15740cb8249070e) (w 0x15617f837b055e 0xd440be80350076 0x17c23380c10c82 0x2f421f80c70002)) (q (w 0x22fc1d088c28003 0x229c0cf8088806b 0x5f458882af00aa 0x93c23380c1068e) (w 0x402000c001018e 0x195432c817d0b02 0x186c17b81070826 0x2f421f80c7049e))))))))) (q (q (q (q (q (q (q (w 0x2cec11940018002 0x4040824f00be 0x24c48a403b90e2 0x13e428e808b00c3) (w 0x93c01d84330c4e 0xee43880010102 0x10dc209805502f9 0xbdc081405588ce)) (q (w 0x17642d6805500a6 0x2cec4978565050a 0x21c4127805f06f6 0x22601d87bb0dc2) (w 0xc0418481ef117d 0x186c2e689730202 0x9340304093849e 0x10cc0bb8093125e))) (q (q (w 0xc4c0234061849e 0x19646d382791336 0x984250812b08a6 0x1bec38f880504d6) (w 0x10cc0bb8093125e 0x224030808b03ea 0x1efc35987bd0ee6 0x25ec12780010102)) (q (w 0x21c401d87b30f9e 0x369c080403b922a 0x41a030c659008f 0x382c08040898052) (w 0x24e32a86590117 0x93c30d88bb0112 0x18603086548113 0x224179810705e2)))) (q (q (q (w 0x24a044c24f0c36 0x224049c26108a6 0x35d40bb87bd0ee6 0x5400080810c36) (w 0x1fc2604001849e 0x14c02d82af0826 0x22617b818280ff 0xec3da87c900fe)) (q (w 0x15942338437049e 0x143c0dc407f86f6 0x17c03f8e550c3e 0x93c303803b0002) (w 0x72402a4001802a 0x1b84044805300b6 0x181c287861f0f76 0xee02f8005049e))) (q (q (w 0x15617f81b5055d 0x93c14080d51229 0x284416788a70206 0x17c00280550106) (w 0x7b410a403b8076 0x2d404182a501fe 0xcfc1378113022e 0x1c7c0bb843304a6)) (q (w 0x93c6ba87bf0d66 0xc3c04988a280ab 0x35d43de877300aa 0x156127861b02ee) (w 0x61c02a8a550101 0x13c14540558076 0x1fe0bb833f05ee 0x22601d8095049d))))) (q (q (q (q (w 0xe6c17b80af01a1 0xb6c180830f1c5e 0x11c32a40938226 0xc644c8d930062) (w 0x8c4aa80030435 0xc400c807f00d2 0x2d404180ff0072 0x181c5f881fb0c36)) (q (w 0x5dc19f826f0f9e 0x10cc359804f05e6 0x93c08982db0102 0x44c16d80d10e3e) (w 0xc08380608007 0x24c19f811519ca 0x44c16d808102ee 0x25ec38f87730066))) (q (q (w 0x13f43d987bf0f7a 0x186c04489f50962 0xec1b8824f0c0e 0x61c00a800100aa) (w 0x3445d40018002 0x187c02f87b3000a 0x2ccc45a88bf00e6 0x39c16784f1015a)) (q (w 0xc24180824f0c0e 0xbdc05781448007 0x400a80031c5e 0x34041cd40038602) (w 0xe187800300a6 0x664705810109e5 0x196415582af05c6 0x186c71782e90caa)))) (q (q (q (w 0x14c0838301049e 0x2a404382cc800b 0x196403681991afa 0xabc588810705d2) (w 0x33d40b7400d80a6 0x54402687bf0df6 0x3445a8863117e 0x1458882af0102)) (q (w 0xc04127860700a6 0x2f4407540058612 0x2040488169009a 0x93c1578b11033e) (w 0x30c040400d8602 0x34011c24f018e 0x39543df86b30df6 0x181c45a8863117e))) (q (q (w 0x360028309049e 0xbdc17481990059 0x14180800d055e 0x20c17b80ca8063) (w 0x14180800d0062 0x66417b802c801b 0x1efc3598023055e 0x38bc45382e91caa)) (q (w 0x14006889d10c2 0x181c180830f0006 0xe0008015049e 0x62408082f3199d) (w 0x219a002c24f0c36 0x244217808114aa 0xbcc45a400d849e 0x64024828a805b)))))) (q (q (q (q (q (w 0x1d240a18899009e 0x1dcc179833f0fde 0x25dc3e7871f0d66 0x181c3d987bf0f7a) (w 0x22fa00cc171049e 0xb400c800f05e6 0x142e6805f001a 0x1617b824f0c0e)) (q (w 0x93c04880bd0101 0x8c00f400d85ee 0x189c3df86b3005a 0x144b282f7001a) (w 0x400a824f0052 0x22c32a40058006 0x36083824f0c36 0x218a007c1070cb2))) (q (q (w 0xabc03d82f1006a 0x3c029805f003e 0x21c2007c24f0c0e 0xedc6d888e71b1a) (w 0x2404082e30aba 0xf0c01280c1074e 0xcfc0b080b1004e 0x189c3df871f0df6)) (q (w 0x2fc2a88abd0202 0x6040cf807b1c16 0x196415582af0aca 0x93c30d800f0caa) (w 0x2c2004c053020e 0x1964013800d00f2 0x108404884130102 0x1408380530012)))) (q (q (q (w 0x5412780010006 0x54437b8b628003 0x19c1534003809a 0x260b5803c800b) (w 0x24ca006c0d9110d 0x16c17d801f0206 0x2a44d6400f8036 0x561748d7d05d6)) (q (w 0x462d3801101c5 0x4600884ff044d 0x39200cc0db011d 0xb7c037401b81d2) (w 0x9617c805a8047 0xa605b810b0ca9 0xa44a2402d90f2 0x1f449f40238046))) (q (q (w 0x13b404d85131282 0x940114031801e 0x250448083a08047 0x16c01180250067) (w 0x2dc2c64023801e 0x2b3a011c023006b 0x3dc00580370036 0x12bc255802707f6)) (q (w 0x19c21d81110176 0x1e4011805d0056 0x20ea005c025005a 0x2db45bd401b82ca) (w 0x13243bf86fb170e 0xb4c20988af068e 0xc44a0857300a6 0x3d421c809d0c62))))) (q (q (q (q (w 0x251400d802b003a 0x2c13c8029004a 0x8e007805b0352 0x8c17c80290065) (w 0x1122012c00f00b6 0x5f423c805703ce 0x1d4420984a7068e 0x1ecc0ea843707ee)) (q (w 0xc3118cfb11de 0x14c48e860b085a 0xac012805f00ba 0x145c13c82f90036) (w 0x3c02d81a90046 0xd443c40038016 0xe001805b05f2 0xbdc05e400b85f6))) (q (q (w 0xbdc069401b8006 0x231a00dc0030036 0x1634025402385e6 0x82012c00b0006) (w 0x8c010c0db0236 0x2c0018025016e 0xe00182f70036 0x166fa82db0009)) (q (w 0xa005c05301a1 0x2ac041401b94aa 0x20ec1ea80028047 0x6c41d82f90036) (w 0xac4076800a8037 0x9600d82f905f6 0xbcc0688023118d 0xac407680238016)))) (q (q (q (w 0x45a012c01b004a 0xbdc001802780a6 0x39c0054025804a 0x6c07680030017) (w 0x9403a82fb05f2 0xaba001c0350006 0x6e2a8821309ee 0x2512012c2f900c5)) (q (w 0xa6012883b10ca 0x80c4a081d50021 0x9e40d483e30142 0x1efc37d8815017a) (w 0x3c28b88af1abe 0x20ec06380291622 0x375c1574011804a 0x21e440f82f9018e))) (q (q (w 0x123c00340118022 0xc0451e85a7020a 0x1c7c3d1899b018a 0xa613c877f0ef6) (w 0xf643b886e10191 0xfc02082c30026 0x247421380dd1582 0x104c22981270aa6)) (q (w 0x36b4477843d068e 0x744a085130ae6 0xa452e40138352 0x5dc45780130992) (w 0x144c2b9827900a6 0x327400e81a91282 0x7544f8401380a6 0x266c10182e30602))))))) (q (q (q (q (q (w 0x297438f86fb0556 0x145c21986270f7e 0x9e40d48013128a 0x3b4007805300b6) (w 0x4601280110006 0xbdc00880250095 0x24fa008c02f0022 0x34a009c0d701b2)) (q (w 0x7600880bd03c6 0x3ea009c01300b1 0x84c1e387ab02ae 0x3c0d488ed0aa2) (w 0xe2c46240258b9a 0x1c7c02283010606 0xd1c1a884c90efe 0x10fc3208413055e))) (q (q (w 0x20e426588ad004a 0x41c029865501ae 0x9e400185130ae6 0x44007801d0352) (w 0x29a009c0110026 0x2a6c028806b17c2 0x5c4bb87c90c1a 0x189c68187b30f6a)) (q (w 0x6a46d8817f04f2 0x15cc0a687a314f6 0x2c440f140178a2e 0x109414a88a300a6) (w 0x10fc00d4025802e 0x1f2426483470826 0x2c746d8861f0f6a 0x196458880d90aca)))) (q (q (q (w 0x41c02981090caa 0x4c30d8517004a 0x740d486490006 0x7417b8011001e) (w 0x1dc0ae88cc8027 0x36c00a401b8022 0xb8c17888c5002b 0x195432c82ab01ae)) (q (w 0xbdc076810700a6 0x6e00980110036 0x332012c0650021 0x97c12d80f10962) (w 0xe9c23c8071000e 0x25ec22980090b3e 0x189c3de87730f66 0xf42003c3010866))) (q (q (w 0x1c32c856514f6 0x29417980d30562 0xa1473580b9004a 0x1dcc370817712e6) (w 0x1ef43dd86b30df6 0x145c00886270f7e 0x6c21980ed001e 0x230a003c0130006)) (q (w 0x34c02d82f30042 0x3b40088007001a 0x5417140078026 0x364461810f0013) (w 0x41c17886590caa 0x10cc003801705ee 0x4c076801b0c36 0x1e0088003001e))))) (q (q (q (q (w 0x36003808510ed 0x29f4681806b014d 0x144157819f17c2 0x19c58888610c1a) (w 0x1f2437082f71c6a 0x1ed43dd83eb12ee 0xa04313889b0f66 0x29bc3f1850f0ae6)) (q (w 0x36409b4013903e 0x3400e80130372 0x1c0088003001e 0x6417988628007) (w 0x34c02d80b917e6 0x1c001801101da 0x7140048658801b 0xbdc178810710c6))) (q (q (w 0xc006808501da 0x12001c011000e 0x1600183d505f6 0xc0028da91075) (w 0x3b417d800a800b 0x8a003c0050006 0x1407680070562 0x146ea8112800b)) (q (w 0x16003800303f6 0xabc0418039074d 0xc05c8df50552 0x9c0014005800a) (w 0xc17b80048007 0xe17c80018002 0x600180630001 0x2001c053011a)))) (w 0xc17b801f0086 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h28 h30 h32 h58 h64 h73 h90 h96 h105 h107 h109
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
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
  have good : Claims4 f s2457348 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3925,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z991 u28 28),(R u106 (R u105 Z2145 105) 106),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z322 71),Z4003,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 Z1197 32),Z2388,Z3293⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,Z1553,Z2651,Z3545⟩,⟨Z791,Z1843,Z2781,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,Z2223,(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4040,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1250 57),(R Z2460 u64 64),Z3322⟩,⟨⟨(R u30 Z664 30),Z4147,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1590,Z2667,Z3620⟩,⟨Z865,(R u101 Z1889 101),Z2802,Z3827⟩⟩,⟨⟨⟨Z155,Z3961,Z155,Z155⟩,Z1099,(R u106 Z2265 106),(R u57 Z3111 57)⟩,⟨⟨(R u106 Z479 106),Z4060,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1372,Z2560,Z3384⟩,⟨⟨(R u7 Z716 7),Z4163,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2689,Z3665⟩,⟨Z902,(R u101 Z1939 101),Z2837,Z3866⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,(R u71 Z1158 71),(R Z2354 u42 42),Z3227⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,Z1440,Z2616,Z3467⟩,⟨Z758,Z1765,(R u101 Z2742 101),Z3746⟩,⟨Z932,Z2026,Z2887,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z996 u28 28),(R u106 (R u105 Z2152 105) 106),(R u57 Z3001 57)⟩,⟨⟨(R u71 Z331 71),(R Z4009 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u32 Z1202 32),Z2401,Z3301⟩,⟨⟨Z588,Z4127,Z588,Z588⟩,(R u32 Z1557 32),Z2655,Z3578⟩,⟨Z802,Z1865,Z2788,Z3791⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1060,Z2231,Z3095⟩,⟨⟨(R u71 Z367 71),Z4045,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2483,Z3327⟩,⟨⟨Z682,Z4151,Z682,Z682⟩,Z1595,Z2677,Z3639⟩,⟨Z877,Z1905,Z2807,Z3831⟩⟩,⟨⟨⟨Z159,Z3968,Z159,Z159⟩,(R Z1123 u94 94),Z2269,Z3158⟩,⟨⟨(R u90 Z483 90),Z4064,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1390 u89 89) u123 123),(R Z2567 u58 58),Z3390⟩,⟨⟨(R u7 Z725 7),Z4167,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1724,Z2693,Z3689⟩,⟨Z906,(R u37 (R u7 Z1962 7) 37),Z2855,Z3875⟩⟩,⟨⟨⟨Z293,Z3988,Z293,Z293⟩,(R u71 Z1172 71),(R u106 Z2368 106),(R Z3233 u64 64)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4109,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2627,Z3500⟩,⟨(R u32 Z770 32),Z1791,Z2757,Z3757⟩,⟨Z943,Z2030,Z2893,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3933,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1013,(R u106 Z2161 106),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z339 7),Z4013,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1215,(R (R Z2434 u107 107) u109 109),(R Z3313 u96 96)⟩,⟨⟨Z595,Z4131,Z595,Z595⟩,(R u32 Z1562 32),Z2659,Z3610⟩,⟨Z811,Z1869,Z2793,Z3811⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),Z2241,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z395 1),Z4049,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1341,(R u57 Z2490 57),Z3335⟩,⟨⟨(R Z699 u94 94),Z4155,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1602 u96 96),Z2681,Z3651⟩,⟨(R Z889 u26 26),(R u37 Z1910 37),Z2815,Z3854⟩⟩,⟨⟨⟨Z163,Z3973,Z163,Z163⟩,(R Z1128 u94 94),(R u37 Z2290 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,(R u90 Z1423 90),(R Z2590 u113 113),Z3424⟩,⟨(R u71 Z739 71),(R u106 Z1749 106),Z2699,Z3716⟩,⟨(R u90 Z910 90),(R u101 (R u71 Z1988 71) 101),Z2866,Z3881⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3993,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1183,(R u106 Z2372 106),Z3246⟩,⟨⟨Z548,Z4113,Z548,Z548⟩,(R u32 (R u30 Z1502 30) 32),(R Z2643 u113 113),Z3508⟩,⟨(R u32 Z774 32),Z1818,Z2765,Z3761⟩,⟨Z958,Z2048,Z2908,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3937,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1021,(R Z2193 u41 41),(R u57 Z3015 57)⟩,⟨⟨(R u7 Z343 7),Z4034,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1227,Z2453,Z3317⟩,⟨⟨Z628,(R Z4143 u107 107),Z628,Z628⟩,Z1568,Z2663,Z3616⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),Z2797,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3957,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u30 Z1087 30),(R u106 Z2261 106),(R Z3103 u123 123)⟩,⟨⟨Z451,Z4055,Z451,Z451⟩,(R Z1363 u28 28),(R u57 Z2503 57),Z3352⟩,⟨⟨(R Z704 u94 94),Z4159,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u32 (R u30 Z1609 30) 32),Z2685,Z3658⟩,⟨(R u90 Z895 90),(R u101 Z1933 101),Z2830,Z3861⟩⟩,⟨⟨⟨Z186,Z3977,Z186,Z186⟩,(R u7 Z1141 7),Z2343,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z499,Z4097,Z499,Z499⟩,Z1430,Z2594,Z3434⟩,⟨(R u71 Z746 71),(R u106 Z1755 106),(R u37 Z2714 37),Z3724⟩,⟨Z921,Z2011,(R Z2881 u64 64),Z3886⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3997,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u32 Z1193 32),Z2382,(R Z3262 u123 123)⟩,⟨⟨(R Z569 u28 28),Z4119,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u32 (R u30 Z1515 30) 32),Z2647,Z3514⟩,⟨(R u32 Z778 32),Z1831,Z2771,Z3776⟩,⟨Z968,Z2056,(R u57 Z2919 57),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3926,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z992 u28 28),(R u106 (R u105 Z2147 105) 106),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z327 71),Z4005,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u32 Z1199 32),Z2389,Z3295⟩,⟨⟨Z579,Z4124,Z579,Z579⟩,(R u32 Z1554 32),Z2652,Z3572⟩,⟨Z795,Z1844,Z2783,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,Z2228,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨(R u71 Z364 71),(R Z4042 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1251 57),(R Z2461 u64 64),Z3323⟩,⟨⟨Z670,Z4148,Z670,Z670⟩,Z1591,Z2674,Z3632⟩,⟨Z868,(R u101 Z1892 101),Z2803,Z3828⟩⟩,⟨⟨⟨Z156,Z3963,Z156,Z156⟩,Z1109,Z2266,(R u57 Z3116 57)⟩,⟨⟨(R u90 Z480 90),Z4061,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1373,(R Z2562 u58 58),Z3385⟩,⟨⟨(R u7 Z720 7),Z4164,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2690,Z3666⟩,⟨Z903,(R u101 Z1941 101),Z2839,Z3868⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,(R u71 Z1163 71),(R Z2355 u42 42),Z3229⟩,⟨⟨Z514,(R Z4106 u107 107),Z514,Z514⟩,(R Z1445 u96 96),Z2618,Z3469⟩,⟨(R u32 Z764 32),Z1773,(R (R Z2748 u113 113) u125 125),Z3752⟩,⟨Z935,Z2027,Z2889,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R u106 Z2154 106),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1205,Z2408,Z3302⟩,⟨⟨Z591,Z4128,Z591,Z591⟩,(R u32 Z1558 32),Z2656,Z3579⟩,⟨(R Z805 u96 96),Z1866,Z2790,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1064,Z2232,Z3096⟩,⟨⟨(R u71 Z368 71),Z4046,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2484,Z3328⟩,⟨⟨Z683,Z4152,Z683,Z683⟩,Z1597,Z2678,Z3644⟩,⟨Z880,(R u37 Z1906 37),Z2808,Z3832⟩⟩,⟨⟨⟨Z160,Z3969,Z160,Z160⟩,(R Z1124 u94 94),(R Z2274 u107 107),Z3166⟩,⟨⟨(R u106 Z484 106),Z4079,(R u106 Z484 106),(R u106 Z484 106)⟩,(R (R Z1391 u89 89) u123 123),Z2580,Z3397⟩,⟨Z728,Z1725,Z2695,Z3690⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1971 7) 37),Z2856,Z3876⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3989,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1174 71),Z2369,(R Z3234 u64 64)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4110,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2639,Z3501⟩,⟨Z771,(R (R Z1813 u97 97) u107 107),Z2758,Z3758⟩,⟨Z945,Z2031,Z2896,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3934,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1018,(R (R u106 Z2169 106) u122 122),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z340 7),Z4014,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1220,Z2435,(R Z3314 u96 96)⟩,⟨⟨Z596,(R Z4140 u107 107),Z596,Z596⟩,(R u32 Z1563 32),Z2660,Z3613⟩,⟨(R u1 Z814 1),Z1870,Z2794,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1075 u69 69),Z2242,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z401 1),Z4051,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1352,(R u57 Z2493 57),Z3339⟩,⟨⟨Z700,Z4156,Z700,Z700⟩,(R Z1603 u96 96),Z2682,Z3652⟩,⟨Z891,(R u37 Z1911 37),Z2817,Z3858⟩⟩,⟨⟨⟨Z164,Z3974,Z164,Z164⟩,(R u7 Z1135 7),Z2329,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z494,Z4091,Z494,Z494⟩,(R u90 Z1424 90),(R (R Z2591 u113 113) u122 122),Z3425⟩,⟨(R u71 Z740 71),Z1750,Z2700,Z3719⟩,⟨Z913,(R u101 (R u71 Z1997 71) 101),Z2869,Z3883⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3994,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u32 Z1184 32),(R u106 Z2373 106),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z551,(R Z4116 u107 107),Z551,Z551⟩,(R u32 (R u30 Z1503 30) 32),(R (R Z2644 u113 113) u123 123),Z3509⟩,⟨(R u32 Z775 32),Z1819,Z2766,Z3762⟩,⟨Z961,Z2049,Z2909,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1022,(R Z2194 u41 41),Z3052⟩,⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1229 u96 96),(R Z2456 u64 64),Z3318⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z4144 u107 107),(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,Z1571,Z2664,Z3617⟩,⟨(R u65 Z849 65),(R u37 Z1880 37),Z2798,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1091 30),(R u106 Z2262 106),(R Z3104 u122 122)⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z4057 u107 107),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,(R Z1364 u28 28),Z2541,Z3353⟩,⟨⟨(R u7 Z710 7),Z4160,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u32 Z1614 32),Z2686,Z3660⟩,⟨Z897,(R u101 Z1934 101),Z2832,Z3862⟩⟩,⟨⟨⟨Z187,Z3978,Z187,Z187⟩,(R u7 Z1146 7),Z2344,Z3211⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,(R u90 Z1434 90),Z2604,Z3436⟩,⟨(R u71 Z748 71),(R u106 Z1756 106),Z2722,Z3742⟩,⟨Z922,Z2022,(R Z2883 u64 64),Z3895⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3998,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,Z2383,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z570 u28 28),Z4120,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u32 (R u30 Z1516 30) 32),Z2648,Z3515⟩,⟨Z780,Z1839,Z2772,Z3778⟩,⟨Z970,Z2057,(R u57 Z2920 57),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z994 u28 28),(R u106 (R u105 Z2148 105) 106),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u32 Z1200 32),Z2392,Z3296⟩,⟨⟨Z583,Z4125,Z583,Z583⟩,(R u32 Z1555 32),Z2653,Z3575⟩,⟨Z797,Z1845,Z2784,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,Z2229,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4043,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1328 90),Z2480,Z3324⟩,⟨⟨(R u30 Z671 30),Z4149,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1592,Z2675,Z3633⟩,⟨Z871,(R u101 Z1896 101),Z2804,Z3829⟩⟩,⟨⟨⟨Z157,Z3964,Z157,Z157⟩,Z1112,Z2267,(R u57 Z3117 57)⟩,⟨⟨(R u106 Z481 106),Z4062,(R u106 Z481 106),(R u106 Z481 106)⟩,(R Z1388 u89 89),(R Z2563 u58 58),Z3386⟩,⟨⟨(R u7 Z722 7),Z4165,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2691,Z3668⟩,⟨(R u90 Z904 90),Z1957,Z2841,Z3873⟩⟩,⟨⟨⟨Z290,Z3985,Z290,Z290⟩,(R u71 Z1167 71),(R u106 Z2366 106),Z3231⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,Z1447,Z2619,Z3488⟩,⟨Z765,Z1787,Z2753,Z3754⟩,⟨Z938,Z2028,Z2890,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3931,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1001,(R u106 Z2156 106),(R u57 Z3003 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1209,Z2418,Z3304⟩,⟨⟨Z593,Z4129,Z593,Z593⟩,(R u32 Z1559 32),Z2657,Z3599⟩,⟨(R Z808 u96 96),Z1867,Z2791,Z3801⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1067,Z2233,Z3097⟩,⟨⟨(R u71 Z369 71),Z4047,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2486,Z3331⟩,⟨⟨Z685,Z4153,Z685,Z685⟩,Z1598,Z2679,Z3645⟩,⟨Z883,(R u37 Z1907 37),Z2811,Z3833⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,(R Z1126 u94 94),(R u37 Z2278 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4082,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2588 u113 113) u122 122),Z3413⟩,⟨(R u71 Z733 71),Z1728,Z2697,Z3691⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1973 7) 37),Z2859,Z3879⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3991 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1175 71),Z2370,(R Z3235 u64 64)⟩,⟨⟨Z546,Z4111,Z546,Z546⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2641 u113 113) u123 123),Z3505⟩,⟨(R u32 Z772 32),(R Z1814 u97 97),Z2760,Z3759⟩,⟨Z947,Z2033,Z2902,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3935,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,Z2188,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z341 7),Z4015,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1221,Z2439,(R Z3315 u96 96)⟩,⟨⟨Z597,(R Z4141 u107 107),Z597,Z597⟩,Z1564,Z2661,Z3614⟩,⟨(R u1 Z825 1),(R u37 Z1873 37),Z2795,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,Z2243,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z440,Z4053,Z440,Z440⟩,Z1358,(R u57 Z2497 57),Z3341⟩,⟨⟨(R Z701 u94 94),Z4157,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1604 u96 96),Z2683,Z3654⟩,⟨(R u90 Z892 90),(R u37 Z1913 37),Z2824,Z3859⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,(R u7 Z1137 7),Z2332,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,Z1428,(R (R Z2592 u113 113) u122 122),Z3427⟩,⟨(R u71 Z742 71),(R u106 Z1752 106),(R u37 Z2706 37),Z3721⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2875,Z3884⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3995,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u32 Z1187 32),(R u106 Z2374 106),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z555,(R Z4117 u107 107),Z555,Z555⟩,(R u32 (R u30 Z1504 30) 32),(R Z2645 u123 123),Z3510⟩,⟨Z776,Z1822,Z2768,Z3763⟩,⟨Z964,Z2051,Z2910,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1044 u5 5),Z2195,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z360,Z4038,Z360,Z360⟩,(R Z1233 u96 96),Z2457,Z3319⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R Z4145 u107 107),(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,Z1572,Z2665,Z3618⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1885 37),Z2799,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1093 30),(R u106 Z2263 106),(R u57 Z3106 57)⟩,⟨⟨Z477,Z4058,Z477,Z477⟩,(R Z1365 u28 28),Z2547,Z3359⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u32 (R u30 Z1620 30) 32),Z2687,Z3661⟩,⟨(R u90 Z899 90),(R u101 Z1937 101),Z2833,Z3863⟩⟩,⟨⟨⟨Z188,Z3979,Z188,Z188⟩,(R u7 Z1148 7),Z2345,Z3225⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,(R u90 Z1435 90),Z2613,Z3437⟩,⟨(R u71 Z749 71),(R u106 Z1758 106),(R u101 Z2729 101),Z3743⟩,⟨Z924,Z2023,(R Z2884 u64 64),Z3896⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4000,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1195,Z2385,Z3291⟩,⟨⟨(R Z571 u28 28),Z4121,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u30 Z1520 30),Z2649,Z3519⟩,⟨Z785,Z1840,Z2777,Z3780⟩,⟨Z976,Z2061,(R u57 Z2922 57),(R Z3923 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z995 u28 28),(R u106 (R u105 Z2150 105) 106),(R u57 Z3000 57)⟩,⟨⟨(R u71 Z330 71),Z4007,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1201,Z2394,Z3298⟩,⟨⟨Z584,Z4126,Z584,Z584⟩,(R u32 Z1556 32),Z2654,Z3577⟩,⟨Z799,Z1847,Z2786,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,Z2230,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4044,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2482,Z3325⟩,⟨⟨Z679,Z4150,Z679,Z679⟩,Z1594,Z2676,Z3635⟩,⟨Z876,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2806,Z3830⟩⟩,⟨⟨⟨Z158,Z3966,Z158,Z158⟩,Z1121,Z2268,(R u57 Z3118 57)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4063,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,(R (R Z1389 u89 89) u123 123),(R Z2565 u58 58),Z3388⟩,⟨⟨(R u7 Z723 7),Z4166,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1712,Z2692,Z3670⟩,⟨(R u90 Z905 90),Z1958,Z2843,Z3874⟩⟩,⟨⟨⟨Z291,Z3987,Z291,Z291⟩,(R u71 Z1171 71),(R u106 Z2367 106),(R Z3232 u64 64)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1487,Z2620,Z3495⟩,⟨(R u32 Z768 32),Z1788,Z2754,Z3756⟩,⟨Z940,Z2029,Z2892,Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3932,Z35,Z35⟩,Z1011,(R u106 Z2158 106),(R u57 Z3010 57)⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1212,(R (R Z2430 u107 107) u109 109),Z3307⟩,⟨⟨Z594,Z4130,Z594,Z594⟩,(R u32 Z1560 32),Z2658,Z3604⟩,⟨(R Z809 u96 96),Z1868,Z2792,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3952 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2240,Z3098⟩,⟨⟨(R u1 Z389 1),Z4048,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2487,Z3333⟩,⟨⟨Z693,Z4154,Z693,Z693⟩,(R Z1601 u96 96),Z2680,Z3647⟩,⟨(R Z885 u26 26),(R u37 Z1908 37),Z2813,Z3835⟩⟩,⟨⟨⟨Z162,(R Z3972 u107 107),Z162,Z162⟩,(R Z1127 u94 94),(R u37 Z2284 37),Z3198⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4087 u107 107),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,(R u90 Z1422 90),(R (R Z2589 u113 113) u122 122),Z3417⟩,⟨(R u71 Z736 71),(R Z1734 u42 42),Z2698,Z3696⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),Z2865,Z3880⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3992,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1182,Z2371,(R Z3236 u64 64)⟩,⟨⟨Z547,Z4112,Z547,Z547⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3506⟩,⟨Z773,(R (R Z1817 u97 97) u107 107),Z2764,Z3760⟩,⟨Z952,Z2034,Z2906,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3936,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R Z2191 u41 41),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z342 7),Z4016,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,Z2444,(R Z3316 u96 96)⟩,⟨⟨Z598,(R Z4142 u107 107),Z598,Z598⟩,Z1566,Z2662,Z3615⟩,⟨(R u65 Z840 65),(R u37 Z1875 37),Z2796,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1081 30),(R u106 Z2260 106),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z441,Z4054,Z441,Z441⟩,(R Z1362 u28 28),(R u57 Z2499 57),Z3351⟩,⟨⟨(R Z703 u94 94),Z4158,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u32 (R u30 Z1608 30) 32),Z2684,Z3656⟩,⟨Z894,(R u101 Z1932 101),Z2829,Z3860⟩⟩,⟨⟨⟨Z185,Z3976,Z185,Z185⟩,(R u7 Z1139 7),Z2333,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,Z1429,(R Z2593 u122 122),Z3432⟩,⟨(R u71 Z745 71),(R u106 Z1753 106),(R u37 Z2712 37),Z3722⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64),Z3885⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3996,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u32 Z1191 32),Z2375,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z567 u28 28),Z4118,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u32 (R u30 Z1514 30) 32),(R (R Z2646 u113 113) u123 123),Z3512⟩,⟨(R u32 Z777 32),Z1825,Z2770,Z3764⟩,⟨Z966,Z2054,Z2911,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1049 u5 5),(R Z2196 u41 41),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4039,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1248 57),(R Z2458 u64 64),Z3321⟩,⟨⟨Z652,(R Z4146 u107 107),Z652,Z652⟩,Z1579,Z2666,Z3619⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z2800,Z3826⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,(R u30 Z1094 30),(R u106 Z2264 106),(R u57 Z3110 57)⟩,⟨⟨(R u90 Z478 90),Z4059,(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1366 u28 28),Z2548,Z3382⟩,⟨⟨(R u7 Z714 7),Z4162,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2688,Z3663⟩,⟨(R u90 Z901 90),(R u101 Z1938 101),Z2834,Z3864⟩⟩,⟨⟨⟨Z189,Z3980,Z189,Z189⟩,(R u7 Z1149 7),(R Z2351 u42 42),Z3226⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,(R u90 Z1436 90),Z2615,Z3439⟩,⟨(R u71 Z751 71),(R Z1761 u97 97),(R u101 Z2736 101),Z3745⟩,⟨Z926,Z2025,(R Z2885 u64 64),Z3897⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4001,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1196 32),Z2386,Z3292⟩,⟨⟨(R Z572 u28 28),Z4122,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u30 (R Z1525 u26 26) 30),Z2650,Z3534⟩,⟨Z788,Z1842,Z2780,Z3783⟩,⟨Z982,(R u106 (R u105 Z2144 105) 106),(R u57 Z2923 57),(R Z3924 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
