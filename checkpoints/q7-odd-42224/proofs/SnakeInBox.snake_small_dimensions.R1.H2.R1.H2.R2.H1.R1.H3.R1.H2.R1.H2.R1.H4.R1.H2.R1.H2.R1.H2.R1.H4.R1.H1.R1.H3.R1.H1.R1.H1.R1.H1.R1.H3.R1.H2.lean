import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 13422477384) (lf 286739) (lf 286739)) (lf 100616656707747) (lf 110514274869385) (lf 3326217)) (node (lf 1433759) (lf 8781505959783715651750) (lf 14967087323) (lf 3342687)) (node (lf 1677910037) (lf 9076653869361651925158) (lf 9076870068535266164902) (lf 10200907800)) (node (lf 35736342732825) (lf 106115691405487) (lf 974935) (lf 100067638165556))) (node (node (node (lf 2483200005) (lf 17047347326) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331929608) (lf 14631420098) (lf 3178789)) (node (lf 7674638256168252833928) (lf 864788446912512144) (lf 14832853149) (lf 3359091)) (node (lf 1269787) (lf 833265998702641304) (lf 128108541313192) (lf 92369446043676)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 8523833451) (lf 109963377180726))) (node (node (lf 1122439) (lf 8560118009301034123428) (lf 14295916691) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 12550824099) (lf 1144036915530023070) (lf 10201653272)) (node (lf 85835946946058649289785356) (lf 35738222026797) (lf 1908913) (lf 139648446742556)) (node (lf 15235063971) (lf 869299194305118384) (lf 70927023726655) (lf 12482953274))) (node (node (lf 7379382255801213173892) (lf 11068316686594672459788) (lf 6510272585) (lf 3375425)) (node (lf 117110136283269) (lf 9002857885867424759972) (lf 1603338648727339044) (lf 13422878792)) (node (lf 6375612447) (lf 12953559197) (lf 2023651) (lf 139649252048936)) (node (lf 55528357404677) (lf 55531042021381) (lf 8658083905) (lf 1597519)))) (node (node (node (node (lf 1335429) (lf 139651399532616) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 8560226109437932765320) (lf 3260687)) (node (lf 1187857) (lf 35737416605737) (lf 16846151899) (lf 3391845)) (node (lf 88520954929301) (lf 9076653868811560468630) (lf 57731273498697) (lf 105563317338136)) (node (lf 53330676293649) (lf 106115691372703) (lf 8523800631) (lf 109963242962996))) (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 909391) (lf 3326247)) (node (lf 10134659219) (lf 3557187619) (lf 14832803997) (lf 3408249)) (node (lf 10404368998033204142098) (lf 94905178124558541550665770) (lf 69826438291503) (lf 102265050841116)) (node (lf 123708011454617) (lf 35738356162593) (lf 2089211) (lf 12214517814))) (node (node (lf 1122313) (lf 8560118009301034107016) (lf 1098999269653364932) (lf 3522869)) (node (lf 99516339626131) (lf 33538661720085) (lf 123709958095008) (lf 11275395112)) (node (lf 121506572230805) (lf 33539064438813) (lf 974947) (lf 102265856147496)) (node (lf 8338730055520019054755) (lf 869298094524989600) (lf 115457138711704186097745982) (lf 13087801408))) (node (node (lf 9664831620) (lf 7449485359) (lf 712729) (lf 3522881)) (node (lf 1237015) (lf 9002857885867424645268) (lf 1892455) (lf 14228185172)) (node (lf 10805829783) (lf 35738356244535) (lf 2056403) (lf 12885426220)) (node (lf 99517145063557) (lf 109964384813188) (lf 3195139) (lf 704579)))) (node (node (node (node (lf 1335443) (lf 1695830) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 647245) (lf 3211543)) (node (lf 9731940489) (lf 11215841098488869093392) (lf 1810525) (lf 3359079)) (node (lf 88520954912905) (lf 106115288719529) (lf 57731273269289) (lf 10201194520)) (node (lf 123705863954589) (lf 105015911309487) (lf 17114783975) (lf 12080300084))) (node (node (node (lf 13221666949) (lf 15435874390) (lf 13221666949) (lf 13221666949)) (lf 128105521160359) (lf 1958095) (lf 3457321)) (node (lf 7748434236364146507923) (lf 3691405331) (lf 69825364451415) (lf 3539321)) (node (lf 120409073885339) (lf 7010609527555859234970) (lf 16040911023) (lf 109961632350236)) (node (lf 8265006124671624773776) (lf 96718788228421268288176160) (lf 17114816699) (lf 139650191573046))) (node (node (lf 92918464454789) (lf 10994736874783114616866) (lf 9003002017000365523092) (lf 3359035)) (node (lf 99516339658901) (lf 11363464594523139899412) (lf 1859683) (lf 12080701492)) (node (lf 8117414157133615939732) (lf 33538661785629) (lf 811059) (lf 109962437656616)) (node (lf 55528894275619) (lf 1614019) (lf 140203773386943) (lf 116561118134336))) (node (node (lf 647215) (lf 11879702695) (lf 5704851481) (lf 3227973)) (node (lf 47832447049751) (lf 11437512784544503578646) (lf 131407277777095) (lf 15033491552)) (node (lf 12819095707) (lf 35738356211759) (lf 1728691) (lf 647212)) (node (lf 98967322140804) (lf 98530627489893313900199942) (lf 3350935) (lf 1597540)))) (node (node (node (node (lf 1089541) (lf 1695844) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 876635) (lf 3391773)) (node (lf 11879456905) (lf 106114751733905) (lf 15101305051) (lf 3285391)) (node (lf 828750302635278484) (lf 106115288703129) (lf 15638257865) (lf 123155503644696)) (node (lf 88521223381137) (lf 140200551866527) (lf 974953) (lf 139650057355316))) (node (node (node (lf 73735) (lf 139653010145376) (lf 73735) (lf 73735)) (lf 128104984289445) (lf 1008921229322158224) (lf 3391789)) (node (lf 29139004497941) (lf 12148170899) (lf 123710025195679) (lf 3359103)) (node (lf 981871590655615122) (lf 9224218816401005428890) (lf 1958121) (lf 10469687324)) (node (lf 2886000675) (lf 106115691421857) (lf 2007229) (lf 109963645616186))) (node (node (lf 110511187435657) (lf 26941055131685) (lf 52232641372183) (lf 3178813)) (node (lf 117110136316053) (lf 103916265447573) (lf 6913024035) (lf 12886007872)) (node (lf 1302559) (lf 103916399665309) (lf 2007267) (lf 11274993704)) (node (lf 55528894308389) (lf 1613893) (lf 1148555359906676926) (lf 126456722931776))) (node (node (lf 1433745) (lf 12819226795) (lf 794649) (lf 3244363)) (node (lf 100615985504407) (lf 100617327796375) (lf 9076870068535266394310) (lf 17046683655)) (node (lf 14966841503) (lf 69823350956063) (lf 16443416757) (lf 15033172012)) (node (lf 56628540153895) (lf 4899528773) (lf 3547567) (lf 17047249022))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123158724870216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 114912455614601) (lf 3162383)) (node (lf 1695903) (lf 1450033) (lf 14832853203) (lf 3490145)) (node (lf 2214797335) (lf 9076653869361651925142) (lf 9076870067985174806694) (lf 98966247473176)) (node (lf 35736342732817) (lf 106115691405471) (lf 974903) (lf 102266661453876))) (node (node (node (lf 10000343173) (lf 14227783764) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 5167947789) (lf 3211559)) (node (lf 1204243) (lf 1466419) (lf 15101305045) (lf 3424627)) (node (lf 32437673631771) (lf 864792845495894168) (lf 7449960547) (lf 10469343260)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 8523833435) (lf 12214460470))) (node (node (lf 1237127) (lf 8560081976655523119240) (lf 14698569875) (lf 3391797)) (node (lf 86321931657363) (lf 12550824083) (lf 1843297) (lf 10469212167)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1712305) (lf 11274649640)) (node (lf 11476983971) (lf 869299194305118368) (lf 115457138711704186634747998) (lf 123157785346106))) (node (node (lf 7379454313395251101828) (lf 1433647) (lf 794711) (lf 3408193)) (node (lf 6641530511650192507012) (lf 9002857885867424759956) (lf 13134550210374361710628) (lf 1105999)) (node (lf 4228112411) (lf 12685058205) (lf 2023635) (lf 12080021548)) (node (lf 55528894275589) (lf 97926090784102505085681668) (lf 70927023611969) (lf 1695939)))) (node (node (node (node (lf 1597573) (lf 14227767375) (lf 1597573) (lf 1597573)) (lf 100617059360931) (lf 1044945627757707400) (lf 3293455)) (node (lf 2214731785) (lf 26941055115281) (lf 14967070875) (lf 3424613)) (node (lf 84122774184073) (lf 106115288719541) (lf 57731273498665) (lf 10201096216)) (node (lf 87046200935750735069642768) (lf 140200686117047) (lf 7986798679) (lf 12080242740))) (node (node (node (lf 11074117765) (lf 139652204838996) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 1712335) (lf 3375401)) (node (lf 10403094675) (lf 3557187603) (lf 1008927827197329564) (lf 3424633)) (node (lf 102815008792731) (lf 94905178124558541550665754) (lf 13503516619794991923246) (lf 105563585773596)) (node (lf 123708011454609) (lf 11806208975238779502624) (lf 2056411) (lf 123157516910646))) (node (node (lf 40134926082057) (lf 1400875) (lf 990909030104334484) (lf 3359031)) (node (lf 117108525670547) (lf 1387141674136125476) (lf 1013431976714698912) (lf 360455)) (node (lf 103914654638229) (lf 35738221977645) (lf 974899) (lf 105564391079976)) (node (lf 1351717) (lf 565315) (lf 115457138711701987074490430) (lf 109964048269376))) (node (node (lf 10470137988) (lf 7449468971) (lf 6510256201) (lf 3547567)) (node (lf 47832447000599) (lf 1499191) (lf 108203214782563847118798918) (lf 704519)) (node (lf 12819112095) (lf 35738356244527) (lf 2056371) (lf 548908)) (node (lf 98967322140834) (lf 116561454579844) (lf 3227907) (lf 1597526)))) (node (node (node (node (lf 1597587) (lf 15033172047) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 876621) (lf 3227927)) (node (lf 10805715085) (lf 106114751783081) (lf 53332555816989) (lf 3408231)) (node (lf 101715631349909) (lf 106115288719513) (lf 7047258185) (lf 13892780056)) (node (lf 106113677910169) (lf 105015911309471) (lf 17114783927) (lf 123157382692916))) (node (node (node (lf 13221798021) (lf 17046683734) (lf 13221798021) (lf 13221798021)) (lf 128104447402121) (lf 15101206729) (lf 3522857)) (node (lf 1220629) (lf 12282405043) (lf 69825364418591) (lf 3187075)) (node (lf 102815008776339) (lf 9224227824150620029098) (lf 17114718383) (lf 10469629980)) (node (lf 1335331) (lf 11806492703664705503264) (lf 16846119099) (lf 105565599039546))) (node (node (lf 92919001325701) (lf 11678343330) (lf 1098999269653250196) (lf 3391803)) (node (lf 117108525703317) (lf 1387141674136010772) (lf 6913040483) (lf 12214919222)) (node (lf 8117414157133615939724) (lf 11658617006051033448476) (lf 13651140118577370775602) (lf 11274936360)) (node (lf 29140078370853) (lf 1630403) (lf 1148555360443678942) (lf 12885606464))) (node (node (lf 9961593105864873607174) (lf 12819243183) (lf 696345) (lf 3227975)) (node (lf 84023517438318590189256710) (lf 11437512784544503480342) (lf 131407143526599) (lf 1106020)) (node (lf 14966579355) (lf 35738356211743) (lf 9224480056518695862450) (lf 1695788)) (node (lf 1368103) (lf 927851487757353094) (lf 3416479) (lf 15435874371)))) (node (node (node (node (lf 1409359877) (lf 15435874383) (lf 1409359877) (lf 1409359877)) (lf 10920688686960707141640) (lf 12175328519692063703106) (lf 3522845)) (node (lf 14026940553) (lf 12953460905) (lf 123709890977949) (lf 3309935)) (node (lf 828746454143238280) (lf 101716973658265) (lf 15638257833) (lf 10201366552)) (node (lf 106113677893785) (lf 140200551833775) (lf 1056873) (lf 102266795671606))) (node (node (node (lf 188423) (lf 15435874404) (lf 188423) (lf 188423)) (lf 128105521160357) (lf 5839167571) (lf 3440941)) (node (lf 29139004465157) (lf 12550856883) (lf 140202833862815) (lf 3383707)) (node (lf 981886983952621714) (lf 9224227823600260169882) (lf 1958097) (lf 123155772080156)) (node (lf 11208532131) (lf 106115557171377) (lf 1810621) (lf 12482895930))) (node (node (lf 110512261177481) (lf 33538393350181) (lf 6510272597) (lf 3195197)) (node (lf 99516339626117) (lf 103915996881045) (lf 15504007331) (lf 1105987)) (node (lf 2214846491) (lf 12685107381) (lf 2007251) (lf 123156577386536)) (node (lf 55528088969221) (lf 55531042054213) (lf 1148553160883421374) (lf 139650862661696))) (node (node (lf 1695889) (lf 12819226791) (lf 598041) (lf 3162463)) (node (lf 711652314142883974) (lf 105015642742935) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 1318945) (lf 69823216705591) (lf 2023543) (lf 819244)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 3383707) (lf 13422420040))))) (node (node (node (node (node (lf 1106053) (lf 13422592072) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 1044949476249747652) (lf 3211535)) (node (lf 1695919) (lf 35737416622125) (lf 14832853147) (lf 3514795)) (node (lf 1677910025) (lf 9076626847213796245654) (lf 1908841) (lf 100065759117336)) (node (lf 53330676293661) (lf 140200686117051) (lf 8523800679) (lf 105565196386356))) (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 647239) (lf 3227943)) (node (lf 1543675923) (lf 3691421747) (lf 123709890928797) (lf 3252619)) (node (lf 32437539397651) (lf 864792845361676440) (lf 7449960491) (lf 98966515908636)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 8523833403) (lf 13893025846))) (node (node (lf 1368199) (lf 8560118005452542083208) (lf 1744981) (lf 3424565)) (node (lf 99516071190675) (lf 6863008549520194945170) (lf 106390194929471084095471648) (lf 10470088732)) (node (lf 85837127663781805736230924) (lf 33539064504365) (lf 130857454665904) (lf 98967321215016)) (node (lf 12013887651) (lf 869299194305052832) (lf 115457138711704186634747966) (lf 126456320278586))) (node (node (lf 24740957921293) (lf 3288719403) (lf 6510272537) (lf 3440961)) (node (lf 7822230218758660702340) (lf 9002839869819446395028) (lf 1603336999258325028) (lf 1695879)) (node (lf 6375596055) (lf 864795044787683484) (lf 2023603) (lf 12214255660)) (node (lf 88255274378863047984037892) (lf 117111478853765) (lf 8657838145) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 14228774996) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1044949476249747592) (lf 3326223)) (node (lf 5435957257) (lf 35737416605713) (lf 16846119067) (lf 3457381)) (node (lf 101715094462613) (lf 101717107974313) (lf 7047274569) (lf 13087473688)) (node (lf 88521357631641) (lf 140200686117039) (lf 7986798647) (lf 13893009460))) (node (node (node (lf 13221601413) (lf 15033172054) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 1695943) (lf 3408169)) (node (lf 12013707411) (lf 3959873587) (lf 1826911) (lf 3449251)) (node (lf 120407194837147) (lf 94905178124557991190806554) (lf 13503584176538449985582) (lf 10469531676)) (node (lf 7084274890716363292816) (lf 11806492703664705601584) (lf 2056379) (lf 12214632502))) (node (node (lf 79791760533807327459983364) (lf 32438747504683) (lf 1098999269653364884) (lf 3408183)) (node (lf 117110136283283) (lf 1387141674136125460) (lf 123709957996704) (lf 1105964)) (node (lf 121508719763613) (lf 35738221977629) (lf 1007715) (lf 11274838056)) (node (lf 29139809902627) (lf 581699) (lf 115457101795695841518534718) (lf 12885549120))) (node (node (lf 647185) (lf 7449468967) (lf 794709) (lf 3178821)) (node (lf 30238650327059) (lf 11437260579116744491030) (lf 108203214782563847118798886) (lf 1106006)) (node (lf 14966595743) (lf 35738356244511) (lf 1859795) (lf 1597484)) (node (lf 92370051022980) (lf 1630279) (lf 3252619) (lf 15033172035)))) (node (node (node (node (lf 1597603) (lf 15034081376) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 745551) (lf 3277079)) (node (lf 14026940557) (lf 11879702697) (lf 53332555702301) (lf 3211631)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 7047258153) (lf 116558433779736)) (node (lf 123705863954585) (lf 140200551866551) (lf 16577781943) (lf 12080414772))) (node (node (node (lf 7231862348606289805445) (lf 15033204832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 14027399313) (lf 3195179)) (node (lf 29139004465171) (lf 12550840499) (lf 105784551419033653416149022) (lf 3219847)) (node (lf 120409073868947) (lf 9224227824150620029082) (lf 140203773452463) (lf 13892812828)) (node (lf 2617548835) (lf 11806492703664571285536) (lf 2056413) (lf 12482797626))) (node (node (lf 110511187370117) (lf 12483674283) (lf 6376054807) (lf 3440955)) (node (lf 99516071190661) (lf 103915996995749) (lf 7181475939) (lf 12482723847)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 2023669) (lf 13892911144)) (node (lf 55528357437477) (lf 1728707) (lf 1148555360443678910) (lf 123158187999296))) (node (node (lf 1187975) (lf 16040468655) (lf 794697) (lf 3342663)) (node (lf 87421443301523) (lf 105015777091735) (lf 135805726941383) (lf 15435874311)) (node (lf 12819095703) (lf 69823350956087) (lf 2007253) (lf 14227767340)) (node (lf 30239321546787) (lf 1035941177349128326) (lf 3449251) (lf 15436636262)))) (node (node (node (node (lf 2483101701) (lf 15436734566) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 1794255) (lf 3178785)) (node (lf 11879587985) (lf 11879653521) (lf 14832853205) (lf 3342703)) (node (lf 828750302635278472) (lf 106115288604825) (lf 128108608430249) (lf 126454038577176)) (node (lf 123705863938201) (lf 140200551833759) (lf 206716776923240) (lf 105565330604086))) (node (node (node (lf 319495) (lf 17046683748) (lf 319495) (lf 319495)) (lf 128104447385737) (lf 6107619411) (lf 3260721)) (node (lf 46732801187861) (lf 12282388643) (lf 1008928926708908190) (lf 3539327)) (node (lf 1286173) (lf 1548349) (lf 1958065) (lf 10469802012)) (node (lf 11476967587) (lf 106115557171361) (lf 137455329837244) (lf 13893058618))) (node (node (lf 110512261243017) (lf 26941055082509) (lf 5839167561) (lf 3244349)) (node (lf 117108525670533) (lf 134702322458773) (lf 126459072495778) (lf 1597575)) (node (lf 2214846487) (lf 12685107357) (lf 2007219) (lf 11275108392)) (node (lf 29140078338053) (lf 55531042086981) (lf 9408965512754617893054) (lf 13422362691))) (node (node (lf 1302663) (lf 16040452263) (lf 6241869851) (lf 3277151)) (node (lf 819742003734659206) (lf 135801968320663) (lf 8781695141208057757862) (lf 85772107743256)) (node (lf 35736342749213) (lf 69823216705583) (lf 1040503) (lf 15435874348)) (node (lf 88859811084653856798556166) (lf 4899512329) (lf 3211529) (lf 13893173320))))) (node (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 936859236700815496) (lf 3244303)) (node (lf 927837191354318982) (lf 35737416622121) (lf 14967070931) (lf 3375461)) (node (lf 2214797333) (lf 9076653869361651826838) (lf 7047274597) (lf 102264782405656)) (node (lf 53330676293657) (lf 106115691372719) (lf 8523800663) (lf 13087703092))) (node (node (node (lf 13221568645) (lf 14227898452) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 778319) (lf 3309863)) (node (lf 1812111379) (lf 3959857203) (lf 15101304989) (lf 3375481)) (node (lf 50031738724379) (lf 1531963) (lf 1957999) (lf 100066027552796)) (node (lf 123705863905425) (lf 1581121) (lf 8255135803) (lf 116560447045686))) (node (node (lf 1630343) (lf 8560118009301034123400) (lf 5704818709) (lf 3473717)) (node (lf 117108257235091) (lf 1482805) (lf 123709958095056) (lf 11274616839)) (node (lf 103914386186389) (lf 33539064504349) (lf 1007735) (lf 100066832859176)) (node (lf 15235113123) (lf 869299194036617376) (lf 115457138711704186634616894) (lf 139650460008506))) (node (node (lf 86321394720901) (lf 3288719399) (lf 712777) (lf 3506497)) (node (lf 7822230220957683957892) (lf 9002857884217955877012) (lf 1603338648727093284) (lf 14227767303)) (node (lf 10805829787) (lf 1564735) (lf 2056419) (lf 12482723884)) (node (lf 99517145063587) (lf 116561655931074) (lf 3162371) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 704591) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 1044949476249731208) (lf 3178773)) (node (lf 3288604689) (lf 35737416572945) (lf 9224371956933029675162) (lf 3539301)) (node (lf 88520954929289) (lf 101717107974297) (lf 7047274537) (lf 109961363914776)) (node (lf 106113677910173) (lf 140200686117023) (lf 7986667575) (lf 116560312827956))) (node (node (node (lf 11074183301) (lf 819286) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 1827023) (lf 3424553)) (node (lf 10403111059) (lf 3691405347) (lf 69825498701911) (lf 3473785)) (node (lf 102814874558611) (lf 105016045559979) (lf 17114718439) (lf 13087506460)) (node (lf 8264866511433774596240) (lf 11806492703664705601568) (lf 17114816731) (lf 126456051843126))) (node (node (lf 84122371432581) (lf 58827831877675) (lf 1098995421161226388) (lf 3522871)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 123709823778976) (lf 12080021511)) (node (lf 8117288054694580748428) (lf 35738221912093) (lf 1007667) (lf 13087604776)) (node (lf 55528357404707) (lf 811075) (lf 140204310388927) (lf 13893107776))) (node (node (lf 647199) (lf 11879702699) (lf 696393) (lf 3195205)) (node (lf 47832446984211) (lf 11437512784544503578662) (lf 108203214755541699262988326) (lf 15033171975)) (node (lf 10671579287) (lf 69823350956091) (lf 1859763) (lf 13422362668)) (node (lf 98967120789636) (lf 56630687899719) (lf 3293443) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 819279) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 876623) (lf 3244315)) (node (lf 10805715081) (lf 12953460911) (lf 123709890978005) (lf 3244399)) (node (lf 720660063086346376) (lf 106115288703145) (lf 7047028777) (lf 10201251864)) (node (lf 123708011454623) (lf 140200551866543) (lf 139654554501302) (lf 126455917625396))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 15101206673) (lf 3309867)) (node (lf 46732801122323) (lf 12148170915) (lf 140202833862875) (lf 3416479)) (node (lf 837756402579759250) (lf 9224227824150619963546) (lf 1144045712428351662) (lf 116558702215196)) (node (lf 2885984291) (lf 106115691421873) (lf 2056381) (lf 13087752250))) (node (node (lf 92919001391241) (lf 12483649698) (lf 5839052823) (lf 3522875)) (node (lf 117108257235077) (lf 103915996995733) (lf 6778806307) (lf 12483354682)) (node (lf 8117414157133615890572) (lf 12953559227) (lf 2056437) (lf 116559507521576)) (node (lf 29139809902597) (lf 1859779) (lf 1148555360443547838) (lf 12885721152))) (node (node (lf 1302673) (lf 11745452199) (lf 6510157849) (lf 3195211)) (node (lf 100615582834835) (lf 135802505339063) (lf 131407143297191) (lf 15436144742)) (node (lf 14966579351) (lf 69823350956079) (lf 2007221) (lf 704556)) (node (lf 30239724216359) (lf 1646665) (lf 3482023) (lf 17046683715)))) (node (node (node (node (lf 4630585349) (lf 17046683727) (lf 4630585349) (lf 4630585349)) (lf 10920940888539839889416) (lf 1794243) (lf 3277089)) (node (lf 14027071633) (lf 12953460881) (lf 121510733455517) (lf 3482023)) (node (lf 828750302635262088) (lf 864792845495992472) (lf 15638012073) (lf 139648178307096)) (node (lf 106113677893777) (lf 7084410014100092207262) (lf 2056315) (lf 13087719478))) (node (node (node (lf 581639) (lf 139653412798566) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 14698586323) (lf 3309873)) (node (lf 46732801122309) (lf 12282388627) (lf 1144037465621381278) (lf 10200743943)) (node (lf 18143888236565) (lf 35738222026805) (lf 16040927409) (lf 126454307012636)) (node (lf 12013838499) (lf 106115557105825) (lf 2089087) (lf 116560715481146))) (node (node (lf 6198790635083801870468) (lf 11068316686594672508964) (lf 712789) (lf 3350935)) (node (lf 117110136348821) (lf 6936804533563976614036) (lf 1603338648727339076) (lf 13422362631)) (node (lf 4228128799) (lf 12953559221) (lf 2056439) (lf 126455112319016)) (node (lf 55528894341157) (lf 55530505150469) (lf 8658083937) (lf 13423370312))) (node (node (lf 1433735) (lf 16040583343) (lf 6376087579) (lf 3318163)) (node (lf 1253401) (lf 7010591510958326464662) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 53330676293663) (lf 106115691405495) (lf 974951) (lf 17046683692)) (node (lf 88859811120685952352403462) (lf 114912455614661) (lf 3227913) (lf 116561655005256))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23f424b88ad0e5625d439e86b906ea192c35d8454915b06a426746b98e7610cc02e840f07ca1cd439785a5099e1ca40d38575115a0d6c22681131209192e32089310166036439288e703be1c8a22ac64b0d7217142e3852708aa13ec1788555054a113406c872492eb1cbc3628203002e031c4984973887e11224b8c2cd0d721aec320496f88c61ce24b6c0d7089d25ae28a873c80ab01541f2840a92d314bc10484fa92cf1cfc283873c92ab1cf4289873091e316a4478486192aa21824b2c5a90ba521862ce89630e8217842ef872b0e76218437e84690e7121864b2873108661cd439781a910c2133a4b2c4670e71258e39c846308ce117c39d87310e6e258c2518433098d258e39c846312c31cec25b895f8e6a1cbc210495d853e0a5c043495b886a021a4acc09d04ea021a4abc4790df925562c0873892a70a9c19f82ca92a3134c27045cb87ea14741f945c982e204da2a3c5cb0a8e17224a7c5a5065125362a5854f0b8d252e43982ca929314cc14a8544928f09f413a8246928b16241bd82f0928709ec1234941825e214249fc34b0e0124f645b86f09277147c123492981a20d8c18d892892731e6c1a28764926f0e5c1cc8086912f0af444b493586821d8a499c35d066924c62ba844c87070e041c1492f895e171a496c34b0e4524ae1a78762925315dc171492786ba16f2492c3950605248e102839105fd24861a7834d0ec5247e0698116923b0d8c48dc5a90b7924662b6844c922f16a4262c575095211fe1b085bc88fb11fc23e84c4922b01a40a949138866067425384ce922323b447249058c361b1439d8195120a021a487c34b067e1d9a486c38d071e021a485c24703760922484c205010d241e14a8246920b0a54467490390ae1672480c4e30d1b1a342fb864705a523fe236875691fb10fc21046198d6e186247dc3b511f3230c16948f7898e133c0b681ac91eb164c1ce830291e7082412248f18a5e1752477c51f0f1123b6346859d0d5f17dc357487b90f60ed2475c57705c923a633483b491cf0a9416748e589a6141c27148e38716164c2ea48cb9196005a470c87309c50e0e1c1808691ab081446a838711bf159418348dd84020af417f48db84e623660b5808691af0a5404348d5870e0bfa469c293040a091a30dc42b085a10322fcc5f90c35234614980868d131adc34448cf8492091c0dd81ee919b079c17048cb87a20f4c205485b887e1132334c66910b6167231cc6b70c71232615c88c7818a0b8a462c29b0ed1230e42a86629183031c08d46358d6a18d245fc5070bca16723f3c7e7002d22f6219840c91771ba44068086917310cc2674851888202c2345c7df0dc2214231dc63b0d5a1a2a3dbc7b70dae005a45bc1a9023922d618c831b0e9522ce06c811a91630a6c2a2488786d2221a457c8810c5522b62de88ab8b561082454c37b0b8d229e039841b0c0a1ad433b48a586020c140ba80fa91470ebc44182f091431294226489f895216f2442c3750d0b22141d646838d0a1a0a44ec6610759226e15c80cd05c5193e2fc864e91331aec35c46ab8d5a1aaa44bc2bf002d225623488008c9317e432448938a76132a448c0c708821132438c1a7010d1a86350855290df0a6c0c983c690db04ac19a460d81be0b9a2f8c0730be21832435c1d3059521960ef82ca90c7065c0d5808690b717e43584853853a015c123469183b20b2a24bc4970841190e21b84ca8a7314e42ba85f38ffe173e22f88008a73216c29788070a66218c32185630af6164c2e787a10a7221b43c445398a4e201429e876f0a72200437087fd0fbe22343a885fb0f9617cc04384210d2216ec247816710a51a463fe87df10ca16f22fdc35f062e0f022f9c4d310d61a9c35485fb0be61a4434484ed09c207cc0e58241063611a4387464390c6216c29788070dc21ff43ef85330a4e175c32188710b7a14e429d853d06be0d6c3b784210f9621bc3d0839d010e20042c58805100e21ac26986a70d5217ec2f986910d1213b427081f3039607543a8830d048121be175839f02d605c4265848f100610fc437488f88da200a446c58d09a607540fc84e1111713b434388898d761a42443c58d051207e41d5888585de220e33088818d76192a43fc007002207b243ec1c109b921ee35588798d5a199243bc00300e617a435a86048c87175c321878890eb0a9c15287b9072a1e822f6c0030bd717b42f5464390c6216c29788070c861e84436c2a510e216f4436833d100a0b2c26984e110e7191c34fc69f0d1921c63fe87df10cb2184432880310df11b43ff464390b614bc403857f10c614cc37087fd07160e541ce87cb0f72021c153833f10d61aa42f98643059621b63b781df100921ae3fe87df0b3a17944018861086e131a434c2a50599219e2fc866890cb1274210486390b614bc42f880690c31264210485f8a0e201242dc85b108d217603b8079073d216e2e988010ac615543fe87df0842126422f87ff08d21124226870f01ae0fa2322c3dd0006106c2f586a50cf117d62fa864490b310dc14e854490af1aa442ac6b70c85214e400884708be132425187fe834316bc210419183420644043485183ce07a400b484f8a360824123484d837a094a423c8471097118c424c4751001211e41684671005211623184790e2d210e4118463104921063d484630f55) (ReplayFast.packedGroup 6 0x1584166888790aa19323fcc5b3091d1fd641c87f188c620ca3f7c7ef112a1c3a3f7c46708f61c5a3f5c2c30582107a3f3c059086a02823f1c2a9055617b23c3c5b30f0e0cd23f0c2bb072a16c4199405180a202823efc2c3088203d409980b08f9315742b884508f3f1c840ec873c8ac30a941784501854a0bba27ec4fd0ac214023c3c135083d1db600986c48e9f0f44228472f855a221a00bc6f1002d1c36360870c8dd31b4c3a746e58db21cba35bc6d10d6d1b1637487e68d6b1bb435a46b38dee1aca356c6c50d591a9637986a48d471bec351467f8d9219fa33dc6cd0cf519ce37086728dbb16ac49145cb885a172a210c6e50841197e371865e87a7011c1e943f5885a0fd21f9c42d07e519be372866e87e310941e683f088431b742104015802a1082005c00b0841004e0098420802f1fbc00b470d8e1a005a3a7c79f002d1cbe3e480168d6f1e1c00b46b58fd6005a359c7f5002d1ab639780168d4b1fc400b46a38ff2005a33fc74f002d19ee3b680168ce71f7c00b466f8fc6005a32fc7e1002d107e20f801687a70f4c00b43d587aa005a1e8c3d1002d0f5e1eb80168c53197c31446018cbe1802039c67f00e5000e33f80028c4b1a9431246138d4a184a335c6a50ce517a635a85e88cb71ad433746538d6a196a301c6b30c0518ce359867a8c1719ac31945538d5a154a303c6b70ca5154e351855280e7182c03946038c0601ca2f7c60700e5000e2f7800292130c5448449af936a26ea430c58910c1106e214841a910f0d04443488d8a16223245fc57f117d21be18e886e932f147c4d749598b2226ca4a2c1a91171248e21f899691b7141c4a845cb87a6172a469c2bb1245226e156894490fb0c4446941ff807a07fa0fdc03d03f507f601e81fc8a5b10a4296452b885214aa25ac42709690f8e1e583e2809b00e402643f1807e0fc2079c03b01e5210e28d89b08bbb0e542ee46bb88622562307c42f0c1d125e2ba84968d4315e444d40638082018a02fc04100bd01860208060887310ac21c40fb808603ea07ec04301f9084e0228212842301141084215808a085234cc9d310850f9e1e883e687d30f441f4453787ae21f226ec3d709b9130621784c0897b10bc25e44bf885e12fa1fac3d307e90fce1e983f2890b10c429b41498292121233bc38b078d116622c80728bbb164c2d885dc8bd317a400146578cd6195a328c32b05961904310c6bb0ca1185e04e88da8bcf154427041e5800607942f386b30c4117ae35d86a0825304a400185eb0c2d106e20d852b0cee1ad434a463d91321a9a30fc63d0d32187a2edc0570bb6047c014806a9397117c239871681cf003402180050082039c08a46d78f7a1b5a198c3550662272a4eec3850bb10cc62d8838506aa0a5c4ae812b06620cd416082528c3b1874039488f88de223a30ec6030d6618724edc07900ee0e924ecc42f08561332304c049022d116634c8608866f11642774331866e15ac19849838afa260a4ebc46d08e61c624eac1d90ef5274e23689d188be20b24e7c5810b061ea24e6c7c30f8e12bc3e049bb937610821f5c3d107d5272e1c283c4939314642978544938f0c741e4490986060c0407c8908938b03dc08a49778afa25da4e1c389070e021a4e0c3550e4d26fe218842f0f4a1d5440e85d906ce0ba24dec1df03a61d724ddc3d107a610124dcc6c90a2e1b82468c29911a126de1cd839d010d176e02b80a08bb3176c2af85d8936b10c421585449367081c29a84fa8daf1b5c043412f825e05424d8c5550ab2081c29884fa935f0a744d6c05b048d19c635286709357099c17749a980ba091a2ffc6a50bfd269e2c884db0ae5120e2b483d50ab616f4241842091ab0c4446a49a5817a20aa4d1c35f13430c5c16f499f91060eba4bfc4d30a1622144bf84e093370ab44cd499d854e0cfc166499b86d2263a4ccc4a9089902e605c83470599265e24e848e91b30c14181827b11b1114e2bc844f0ae20b9a225c44b0ab6114a4cac369055a0eac441898e93270764473497d87b625f24c8c2011149263e075858f05e126361f784ee8c0b1814039498b86be262606c82e2930f037c17146af82e604ea318c6af0c6117de2fb8630930b0824180487990f2088a317c6ad0c5d21e643c862e93030d0c4c049838b061ec233cc679083526060c083ae92ff1a24316497d89a6137a4bdc1f3043925e61b3830092ef15fc41f497591c2254a4b3c10f047d22ae2d487f9104222aa4aac201060124c61a083ac920b145441e48fd868a0a9c4354871832a21c2174c58d03f20bba16fc2df0aba0ba2456c595112f20a422f8830910b142c0fc821c90c30a941a588848a2307e4288821e90af068439ac8570595125e24e849683e30aec1bf833483d707ac00481f0890b02ac24281388d73069414c831d078d183e0b68599813a021a060c0030182179c359860e892f10fc228445586be16f20d0c86112aa21844b7873908be1cdc23486fd12ce166c2cc873b0a0a1cd439786c508661cf428a872100ba103c1f288fd0342156426d8497002e031c22641a18d8a1cbc39a845f0e6e1cec21984690dfa017420783e511fa125c210897503421d0422a87270b2a0c5444b84fb048e0c14298829d0c9703e404341a18b2214bc0d084b70ba5115639d84690dfa10cc39a845f0e6e1cbc02e840f07ca)) (q (ReplayFast.packedGroup 6 0x146c5464a65807a29922c6c58d14d51f7e18a87de945b15e455d4991862228b23a6c01113211b1e363874c91b32b2446c4ae78b06167205cc2a7017104d62d9813492fb14244be4aa5954a186a563c593158d282e2f18a0a8193034406445cb808e172a1fac04707e90dae1d683b506d606242f74a459042002c5224ae584f20e8a571c48109812b8606a8adf83d20b9256eca5501fb2a3c07e499981a6266200dc01b0181267e4cf85009573077c3bf4a459042005400986a28f0f158c2aa8a448587134c28484e0826b04d41618011000e1e1c55c833895af0dfc15d8300945b2b5c51689c2914b2b244524adb89fe0fce02383f295b30aec102839106012b5e1e083c30526063a56ac4db040613ea4c6c50909a62632569c30502ea0c02242c4850a892b462d883950ba92b3e2208acd0ae20b92566c1e703d20f52565c3e9089d2b26021804506092b1e102839b06012b161208025048d255615e8954955b082418240af815e2ab2561c58506ee14a42e24ac183ce07a435148cd856e233255fc5ad056a0d6c19a4abd87d6102255dc44d089203341e84ab984f2094a55bc37f07810e061c0825306712ad61c685330ba92ace218842f0ba52a96215842d154a1012558c35b05c10ea602e824884cb016c12441b783120ea419481b704ca21da557c5e30b0d2ab60b780fa955712dc2d785d695530af4106830480c7018c08e4aa78232008c08e4aa5804e0faa551c2bd07a5237e120809904890bfe46f82fe942b15dc50a459982ce1662550c083010a0e92463c2b90632231a54fc34906552a6e00a8a9a953b110c055848e9537004c0058421058a287a183c31d05320a4c4e1808701f20c1a54cc0f711812a5e2ce86a915131a240ef88da835f0a6c18882090b2a213c4cb805d13860f1c1838169035d14d62c8853494fb077c2f34879952e21e453e464b8b2a192a43cc879151123c62d48a710b2223c44ae838d12b525ee54284e090f321e43d987bd12f6251229ac535071a1752479c31511e52a5e3838a9588d21f02549c31501f20472548c315109d2a3e08f816902352a3618a8209048e047c08d816911ad2406226844901660f644804a8b8412165418a830094fb29f43dc4a8995061f0a543c59111e12a162a485510a2a076439a859c9507118c3e04a8180ba103243cc3a7027a0b1c43c87bf14ff117c3e048798aea0d9443c4a7d88ce1f020e8c1d103c61f8c2f480b5816a0b3253dc2cb0aa2138a53cc1d10bd929de0ec84e6831f067c0c7808694eb10cc2a24a73921e1e0a4adc9c914e2256a4e3c19b138d29c6297859114df174c0bc85d494db15fc287859c94d70ba40fc855109d929a615282ca94cf0a0c1234a6583ee07d443b4a6387b21122530c8b9099a12044d74a5f81a6112a52ec563089d296e3448a5a8bcf179c1654a5b87b2137a52cc2bd0b2a08341844a5781a20b8a52ac0d7089e009c08d4a53893a11324b6c3e512d924be0ec892e8d230a9434849ed8b5612742de48798f7a21e44f64a2d833e0a641e449ed945a16f24bdc49913d917de2fb897a93230adc186899090f31ef443c4a5183d2079c3db4879893a27b213ec879076909de13d827d0ba9070e13b81c2949f162405e8a4e8387070c12948d7853a235a527c34d06ea2252526c2a506ea0bc2525c4ad02f61322524c433081d291e48182cc948b1294069844c94871124226803107d129062a785c48c970c4c4e183010606083c325465b85660c3c18245fd857a0afc1e843fd87fa007c23c846d009a0f8c32d85fc947f01a40ab44d5907222e4404436d89aa28220adc36d02b60eba31ac6350d2a14aa0adc15b06550a1e1438377075928f628c8a3b8b2a136c10684fa94730dec2e2432d86f60cb251bc2b90dd128d650d84558aee11523b6c80d0ed928ce2de89ef8b561c4c00589ee9463145438d4a2f8a921672516c5ab13d928ae2d589f693fb206400a800b13f928a621984ca93df1c4c2d589ee944f0a9c19f832a84430d0c06dc185075d007610e801d0441032606480db0e1928961b7893094470d7c1b1872a94430d8c3914a1f87aa0f5c2b94a1d850e0dac1d6415f82be05842e34a1b8b56285e3aa8a1694270cfc5094a1986de171a50bc00b002a004c33f41ff8c4a07fa3b6c00b0ed926061b78980942b0d8c2de49f78f9e27da509c99d06de284a4eac1d313a9284e46183ae9423074c47d4a0f86ee0de42f74a0d8f7a27b2505c5a506de161a4fcc78d13f128260ea84e0940f0c041828175140b02a407d4181830e060439d49518f4a005400580130dd124be28589508b0f161c4974a038b1a07e428584d309dd28060e0857293db002c4f649ff82e205e424749f18ee6002c4f849fd80261a924fdc78d0b7a16ac4fcc0150026002c35b49f7802a004c00586e493eb198c42a886a93e70ae406482e28c6f1494001863704a127364e6894c93e3004c00a867a92630a2449849ef802a004c38649ed802a004c3db476d802a1db24f5c24d10ed27a64f3872306821ca24f3c343069e1d9a4f2c58905dd278e41a85150eb51d363a9874d10ed27862ab85690899277e3f688130dde21da48cc55912311f7e06380f70fbe04544698057010d274e3fe8475102926ee38689b388d21ad24d8c7ab08f21c12491c01708f21c32416c845105a11a438c4895854a) (q (ReplayFast.packedGroup 6 0xadc27c821488af20842f0857d0aee0e9c0f9808501060b84172835b0f7a0e841b784570f4a080418180a90cde03845524457855a1a1212ac225050615dc1d381f3010a020c21784310aca15ec17082e506b61ef412a87a5073e0da415685d905de208444085e111390956100881108d22bd4389424b854a0dd44f2423b8ee62c0440e81c5083a27f4055823b04960a843d2424b88ae1ef411d87cf160220742c2825504961e322fdc2cb07030e0432345dd8b522aca12ac577061a0acc17188cd05c20c1401782548b0b15942aa857b0b2620842f084650396077c3c6830d05c111962838afc88af1ef411d87cf1602207404280830b7216dc125878d05421e9418682b3065e0e8422b82ff0ffa147c4da8465046e186a232c24505ca0174502432f8b262aca150c5070f7a1f3c1a08085010610bc21882eb055a0da41cf85d9104216942f08ae70d4e1ac4354862110ce1a2419483ad04b2236a125c4d303be141c52c84e084771ef4580881d09a610ac21888b10536141428f823b067a0d7c3c682a703be08d211dc7bd047615dc125878c84771ef426981490ad6157c2d482a104761e32150c939062e17ec17082e3154207a41828255815219ba0a4c7fd0f7a092c3c685fb029215941598ab31541092e269823b854e077c1a28235929613820a4c939062e0b840f4866f118e2bfa055c0830b5a08ec11a878d056a15dc19c80ab08aa0c5c0a482e2815716b411a878d056a0ce412581e7015508d60ef85ad09a61074215842f0862141c270868f0c9208d43e788b113ba147c41087fd152e177c40a89b112be09542de84a304bf11bc40642558b5a15742ba8333101a0dfc05e88e70f4908d626981df0a0e13843478649069629a411a87a48477134c216842b067a0d5c1ad87cf0f1a077c11a87a514d2191c34f84e509c20b0c1ec8505080a1ff211ac42f0862177441081c78b0a141c46d85e111d902ae3e785ad09a615fc28381c70f1a0ad42bb8339049607a433780ab05c608d411d89b4849715dc04182e7029216f20e3c1df0696138434786890c921aa4534859d0f4a17843f08820838b1074042842b0862092c4f889fd04aa094c0e185ad002207140de81c70542097c3aa846511621f3c19785e10bca208440a8ab30aaa20442de84a308be2032197c42f08620cbc2ec85e11041119628f846484bf097c40e8a8d0c771464232c7fd08af119c408425f83aa097c22b87cf051210bc21885e1104225fc2ee87a488af142c26981d50b5a1074041842b085e10c44ee88210b0a236c2ef8687102a220444489b102720cd40f883670f4a07e417684ef08ae2042150cafb0eaa07542328a8d150a207203dc08500f610ac21882a10a8911963aa81d508ca2c0c40e425f867a0d5c1ad87cf0f1a24bc31d825e96071d54542c8db0d121aa453644658a0a07542d6842d083a10c428185190aaa15ec3fe88110b3a1aa43448a0909ce0f6c40684650f1a2a1419e8351113e257a232c5ad06b60b9c2de80d909461c4c232881495f72bec40e8b018a362a3257fc47b0e252a5e2bf8a9695fb23b446d4afb8afe141c2ce86a90d12236c0ef878d0aee0d6c170831b0e2611a44084af9901a11cc389425f8512074c12f4af7885e10c44ee4af5818a03543374aa5901a11bc55287fc95e707644978a5990e6254a4edc1d9129624ba4d8c1a3094e132a49cc3170aee233248acad315b2021a457c7950a2a1d123f1c2d3017e1f8a436c8c310d10bce457888485db0bcc2a582ec821b16541068a59021a0c023d6c7570a2a209a39ac5510a920bba0ffc1ff141d1ba657382a50e6919462d681558aea227a049c15102aa024c034456786f62792246c2b505c50b3e1a683b5075e0b4c165828f141e09e605d87e2812b02540d1819b1361075e2b58ab4812b075c36987a5059e054404a87b106621e6c3d8876503ae22ac4a882790b7a1eb424587810aaa077c49c82a70ba60b2c29786470f5e0e0634f88da859f02cc3b281d70da61e943d689510b5609e42de87810aea077c3d380950f620cc449c82d30c8e1a7c46d87af11e204b623787a0812b075c4a885ab0b7a15d43d3812d053e0f142df89db0262054c04a84cf08da1eaa096c76503ae1b4c3d2848d01660e043cd812d06ce24343d885a50f5a25442d582790f0224e415381df059e1904310832b0242159a096c1d70da61e941e2895d0ca200244a88069025a054a328c7a50da6257424681d70ca21ba40148af302a5194624681d7000e02ac48a43818da61e941c186d30f4a16b41e2838112ba0b04436456782a600a4034448d83ae054409081570eca1b4c3d28069000e2bd44ae83c506ce24341c187b10f3604ec2b385a5091a09e43d6878103be0a9c3284af583ae0544579c12d12a128de15b8a3695e30f241e1829f121919d62d981310669159e19e8567127225443c085ab094211522b3c009070316b44a884a1026216f42ae8381066909e622a81d789422542097c0c506b2067409741c995a60c040e48279074107360eb81cd0bd914d62c884fd09f2159c26d88e30a6a0842300c04d0c0219d2577c3130605187630e818a95db25341744aeb8c9e1a3a526c58914992b9619c817915c92ba609881548ff304c43fc47df801a1f7a3a6c00f0e9904d600681349577011402384fc951b10b421884fc94d7) (ReplayFast.packedGroup 6 0xa1c1bc82230117022c30e4a1d8b4a0a9c19f842f143a056c30e836f011e0eb2585c1cd15512c263c887390eee06141a68af0960f11b441149b5808226d2582c79115fa1dda581c763069e1c92580c34d0e452bfe250815095fb0d2c57dc28907592be62ca82090cb603dc159830f15a60c045648577038a0b941ad81e703d20e841eb8af784fe172a57ac6b110ce2aee2bb81c506b62aec3bc4af185120ed2575c0c501aa287a55dca250f852ace18a82090b2a017428e88f3048e072c14182cb075a0a8c4bc4aa9851e283a552c17d030617ba0e6c1cd04f12a8e047861c8fc71fa440787770bde074c3f1886a84f309e41654aa18e72282c39442cf8e461b2c3b58771030a1ff4167492d869a24b254dc77714161d9a508c0d3142129ce2ca8aa8926b29cc19f8934815715dc0554a8d9186254a542c0c3019e1ad2508c0c3019e1b124a0c2bb01ee25024eec289142126fe0e98953118628924a5c34d05a523462bc82e503d22b2a0e4c30d04120acc26d81e70391223626d89be90c3009401984088f1b00444464235929608d443085810f1a1d620dbc0a7036d152e005801513b908d643082350b52234211ac581046a1f4a2a4c5af002908d654285810a92152c417851504692a161a585810eed29e61a5877694d7275c38a49c9886a272252fc0f911e90c1e104830694b30824183824693cb06940c9808693bb004c38649d98dbe1f743fd880514f217ba4eac05713a71c4c42749cf8952297a4e1c019009926fe10684fe936f077c380446b959219ac30d446180f206c222dc46108b611ac4004461904611843ff404f809e047a0dbc17f036d26d602c80869363066408f4991894229124c3c997010d172e28185cb09f5257628d852f09f9256e3ea834b0ef11e961b087a4929715fc2c08830921315bc10484ff158a242249bc1ef04851e3628d852f1576273c10485a9150e13f4538839b07e61c4c3c64925872a0aec184491587b2125a486c205010d242615f8aa291e3002c00980150d6911fe253847e91db004c0058015002d238e28b85151009234646889ce91b3108446bc013002a0f42468c52f11c522c6009801500161aca452c49d1489227e15d8924913b02a4071488d841a229243bc3e5089521c600a867290c703fc41648618afa160441948218a66021a40ec043008a0bfa40cc8ab113d205641284a70e6d204641c84a70e81203629784fa846b076411a47fd937a27543a1407b80f624523efc07b11a11f3e03d8af08b3301ec2cc430780f60c1a3dec07b15351e9603d8990835f01ec0d7478d80f6256a3b9c07b14d5063e03d818e8eab01ec478464b80f6192a389c07b11ad002e03d800a802701ec009468580f61f7a00ac07b002919be03d89c28c2f01ec30b466b80f626da328c07b126d18ee03d890c866301ec198461b80f62422306c07b11b1120e03d84828bf701ec4ae45dd80f621c22e0c07b10c50e0e03d8382810f01ec043419180f606422dac43f1489161624c895e8acf0d743284535889200c42264471891215ca232c5190866101222bc4a9093a257a217c36f085d10c615d8304885f0cfc1d742a186c60a82216c66b07e110ae0da8876883b15e4306432f8632262213cc27905a50a862bb80d10389097e22083d484ab035416f42318af2261a115c0f706090716159830f05c504161b4822081b70d3406d40ab86b60b8a042c1f905d9020e156856680f701ec0418819010a1f3c3b981d51032141421684310512041405588150bca167423286b10d5220743058689043a28240f984d10a0616442ca825e81570a24215842f01561ff4237822b101902ae082842b085e146440e84c712fe11942da87a50bc202aa082c57b0afa17744104085903201ec041841d085610bc4f88105010a207428c87fd08de203411589d2810b0214410857d03aa10ac21784650bbe205426381c509462be2082c81903aa141410b87a50b0608c441082a104aa1ff428c881d03f2236c232888d0d0e1a3c2e088810c160714176821f020a1c4a12ac46f04aa2032150c58303aa20542ef8465103a14644e9425f8c76165a12ac4a304a908c62ee8591103a08c457588da84ab10ac21784c684631e9457b89bf055a1ef2042c42f0862021203dc08300f608c440c842b08621514141877303aa097c12a881c84bf20643b981d50a2a085c21684310a6a2a3441081f30afa0874318859c84ab206411dc57f08c908c640c8515085610c42a282830ee6075411d881d11b61a3c30582230462012430d89d28477085c21684310a6a20842ef8815046310ac2178aa50457128c263407b8106085c03d41c5835227620a4c68912f902ae1978820810b0e2c2ec40838eaa08ec3b981c5085610c404280830f9e0a6c2a288190a0a146c28f8229103a02ac3de81490f1a077c15383450bf505262bb835f05c215ac0a440838476071440c83a7010a1dcc041825504be1e32042c231045626d2041c085010610bc2188821115617742ec832f0b220e7c055881c84bf077c0f9857d0bc2119440e851b041226d43d2828310c1095620e857704be26d412a8225067a0d0417082b51419097e2bb83a70a36147c114881d0ffa02ac15087a50566080417284570cde033412f445781c2035440684710e2509564da8283044a09542ee8457085a0214218856f0566)))) (q (q (ReplayFast.packedGroup 6 0x1a64230c0d90af2046c1728ae10086079c56683d1089d10b606280f702350bf618a8713053a03e43068a928187006c18a80c30de20bf42ca82090ab21a642e5842d08c1172e37880d30ee51186230811c8ab308242ca86f1062a014c02b85cb01ee03e400b80870ab225522e5c59514e60c1415f801685fb030c41b87930faa1784378801b062a1a641fa8847106a141c2ce86b10c920bf402e83150236230405980d7002e26744c387c28187030c167442d81f2274a0dbc5751331030e21680c300360c542ca8af508c606da2acc4db15ed06de10485950bc60c5458f87390f2206140db859d108e141402e88f3048e072c1418a8d11f61f0405982bb00f6027408f41b78fd21bac40785e30d6206dc43387c1075e0aec4bc442d8036030c18a859515ea10b418a859515ea08242ac855d0b962b4c180827f13aa021a216c2090b2a0c5434c80d30952266448c85710b962b4c180827f010e015c4d840c3818615d434c42fd81ee03e402e82fc8187118c06142fd8a3e1c4c02a8b0681871a6455d842d0186158c2f1801b062a2c7c41887390a0e06142ce86b110ce0ebc1da83670506211c02e8a0f05fa24ea507c31514aa0c5408d88dd018e1ad230dc041023510b6061856313321a62061c79f00360c5455d884701862bd421640b58a3e02d2216c10d07ee178c18a84d30a0e22fc35386b11112219c2318b1f101e1bac3f48739036e061443c83af05760d9c180861b03e60224277842d141d2c1e48588ca88c310c423082fe8187006c423805d062a2bd4061869901a612a44e7844d13c20f942b8843f143f005450f4af58086011403e807f103a10c41d040c381ee030c08d4abb88c620ba495c3af0cc2198c44c8855129a0b2a05ac4350819006e00d87d5016a1a6406c85e10eb62aec33286ab0bc224aa05ac01b0faa178405a892b93c6167205ac7930faa17843ad86ef0fda204c07f86b110ce192430580b50ef21f543ad86ef1026278c58648f9893a27da00dc01b059d1ed606985750952113421f89f68dab219c32480b4839b0d2c0e988f915f9006e17a81cd0036036434c401b8bc624cc00d81cd0166178c35386b11132219c3248b07133a1a643dd86d50f6a034c05a863c8037178c00d8932821b118c418401b839a178c00d86b110ce192434c80d301ae031c5878af50576178c39286b7030a04341b3892b075d2bd6069846315ea1ce2587c6f50fe6206c3cb80b50e7d2c2e293854696131ac42ce41cd839a0bd20dbc6b10c9206da0e6cb0b039a1a9c358889910ce2c2418782b30bc615dc15082e30c7a0cf40c28af115352c260e686a711322c1c2f18a9b137e2a0a583c78314161e420dbc99d036e254a0e6c2bb160e07345848b0b8bc624ce23189329613118c3588af50f212c1623a878895eb192443385e3101e1bac3f480b4943b1924433880b0dce1f9405a41cd88c6178c0e689338fc616720e6c4630e721e4435486890d6224cc37581cc926724cc3f1c515105d073632488670bc6208c3bb8b0506962c941bc837703121f8a00dc01b0faa28743ad81cd0f26274606c89d1104928762f0875b0dde1fb440980ff16121f0c50e879314da178457a4a1d8bc229b435386b10c42219c32480b514392c263ad82bb039a1e4c583c30f015507362f0850f0dde1fb440980ff14da1ac443386490c162c3c05ac34d1552073415580b495530a1c55283af15520ed200dc01b059f118c3e9401b859e1a64222801b054218f423185e30f820dbc11086650d562ac645f882e8037006c3cf42cf8bc60b3c059869901b2034c23187590f221ce458f818513ba1dda167c2f5059e0aec05586990bc6143c231879114da1ac435488670d122c24499c9cf07b229dc417492f8aee2ac2496c463160d0b3e167830f0f0a1d2c2ef8a6d0d521a2449787d6859f0c3c3cf82cf08da006e17a85e30a1e29b435386b11132219c324860b125a178c07f813d15360d2c4df87b5003524b631e8185085e2a0a167c30f059e1e7e23187908d970d3c57846558b5a15d42b942cf859e0bd62318758859f11b4167850f0bc629b435886490c160bd443380b30bc624b416981d30f3e06141d782cd0ee20ed43b586cb05562c2a17ac0ff027a034c3f287750696006a167c30f059e0bd432a85e314da1ac443384631611006e14481d310d6088c16982a9055600e400d4655857616b449981310c13118c47842cf8caa178c2878a6d0d62219c30586090c92178c16746558bc6195453646098512074c592822302f6182232ac6b110ce178c1ae84630d32195442389cf0952045c1f2815700b201a2593c45f0fa519560bd8b250eed154e2a98654964b0d2c5784a8d951a10ba591c51f0e26242a590c713048d11860b5846107412c7e3c8834d0e712c760f381e9002d2c6e389823e96330ebc1d6808f050a18724c3c31511a61bc4100898711b9188e1c988dc83f717a431181fa962f079c0f486c490bf079c0f486b4831b143442f40cf80a6033c0cc8115031a021a0dbc021067e0a9c1b785a50bc61a9c358862110ce0cac21781b707591d3e1ea874e8333015c0cc8114930f0e4c4c3490d903a243417f4b1583be19ea50cc5a5143126262bc898895430d6c0e2463d834218f45504b138b7a12844764b11875a0ebc147861c961f1de4586c5e106960a2457e81d315e2) (q (ReplayFast.packedGroup 6 0x7262ca81c880f72b2403d4895846a2252426c35b109926362b38a40819f0014067425f8636097a235c31508d50c1e2ca83068f1b0af43c649098aca24224a0c0cb128102d602d80b48b17162c4c6442d861e10b2570c31b15c120662ba88188ac308d42b0415989860562583c4a30e6924962c98924913f164c44f488d8b2a223249cc35f127128de1598a3694af015c11f495b86b61d8a426c577061e295c49745f7816e0aac1664139854204e20e2c6d5161104e615d85ad0aee0d6c55f830f038a0ccc4ad881d125e03540de841f0272020442643b583060ed2045c6a70d6222044338649149a0ebc43485f714d100e601c808a96070d6c49785bd10be126400948718026002c4384aff8b56257a57bca9b16052bb63238add8d3e29da567c5ad06b616f424c854a9537129c215416182c21872539c32914d706e40fe43cf87960f3c26f45f782ba02920e6c289039a074c1b382d3060217dc3234a67840a089424242818a3e1c4c13282050481099628f871304ca021a012c025023d095e12b8280876305ec2ee83b1040e299a52bc8c91331295602e89de94a7015c08f4a0d86ca16f2504c5770f720d6c46488cd0ce528161a78183051a0ec24efc3f504ff147c45e40618b2a0acc1048ad3060a0c0457a851b13a61c4c5028ac5066e0e8403c8061086609fa4e6c68909bd09fe57a830115a61c4c043827f0a8919fe33f85ad037a0cca4cfc72103d21ab2285c4d30a1628224c2c5951309008e0118031149126663a181e703d219ea4adc2b301ee23242aa8302925f0ad449747f58b7e0e9c3fa404b8096145c111493395a62c6a493c2b90cf5246628a877a914716f42d6876690af16ac4f840c98aee0d8c46680c88feb006c4eb450183ce07a4386442b8b5a249a179c1df0e79056623c8a6a814b00842b080a502b1095618d88cd11922b0412a86a28497036412542e985e60ba2125c5e3148905661d683af0a02023c133842a80371fd400d81590f560884125879310ae1f0c15689190faa1a6418d80d913d215d41ba85e11266097c08f811b02f603a4451493386361bc406c85cb05720adc00b805315b9092e110899f00ba1a640ac87d50bc2006c3d5893312b61cec4cc8505106a141c4e68835058e0dd43778813042e1de40ef8a690c8217d4440866504960eb41d781f30506099c146817d048617bc0f78625036607f24e6c0d707ca1cd4225499f82b2200c3ea801b0f561a644ad89330e762664289883493331784152837515ce1ba435386b11102219c324856104960eb41d782cd014a06d4133817d011e02ec4ef493381a6178c4764919863615dc06883631192234658e82de90af0c6c2bb8856911f223c412489b85720314172486b9192005a42bc35b056a23344648ae1002d210606c860482b30564167460593ee178e2ba843f14a5172e2bc8ace88c3036412f8461088223420acc6050d320364110831b066e006c0ac85cb10820dd42f1884700ba22cc08f80e902f60ebc330888111320bc444d89cc8c230c6c12f84608c0b05643cf45cb8aea0cf42e580d906360b8c2b882b5133227a22e5cb030aea266421f89f882b3181453986990aea178c222822101fe118c42386eb0fd201740ac85cb133210fc47845cb854a1b0c39681a110ae1a9c35888810c92092c52685cb10d118161a58acc8b9702942e541d18c0a17bc0e882788bd3014c08d415986ea03fc09e8185069a036c4cf86610cc619940f9888110aa1aac5268a6910d22b9c07480a5039600840da80b30a0a045c2f482430c22027407981590361195618d88cd11921b1458b82548c7b15dc18d8a568a5310a42138546855f0d741574339830a0d3c1d7422184421de411087d50bc21a6419c87930eb6006c3d583750c7a1cec17686650d5614a231ec579133210fc476452993c62b9a042c34b10d500762f083750a1e29b435386b1010a182c00e433984421f542f0875b003614a43d5422184420b3a160c33314aa0ce2158c4db05821952110c2f515da0dd415885e30d321e7c49986a70d621aa444c88670d1218f411085750bc6266454d843f144a283231ec0d90aea178c1ad82b505ce072c31e891905da2b32541c44d087e27c248cc5e30e721cf42c38515123118f62ba8999139e10fc019801503d9088631e822115052bb600d8aeb88c61ea21d1c07907450ac617a8a73054a178c1ba82b1159b118c3bb4a7380362102532c5150b3929560b8813894830d742d685bd09421db2507c3630ec527d6133826914820bba31fc0730c7e0a424eac34d017a21b41d749b188c6208a4c3c07700d124ee019840a83b7076c49d49198a9a138239ac49d11d902ae15a85ad15d602aa30ac28f03060eca176c289069e0eb201dc03b007a0bb22c6c33d15f62882294c375054a0ac43bc4337856a02aa158c34b13ea2bf2157c13115fd0216444888103f2143c48c80850e6a0cda00ec88911020dd40fc82e9123202142c682af0562059429480f30c22185400e85e892f30bbc17880ef14c924ee1f084e29233220444c8aec91cb0f6c472414982921aa200ec459051e007247dcacb0066113a2e5c021036a030200dc01b0fe915660ef82d281870acc18a825f085a118200dc0c30566006c18a85590d32097e02e8053008203642bc82e503ce097c565455981860acc00d8315085a) (ReplayFast.packedGroup 6 0x14542ce86a71396000c261888111321ac4433860b01da00e43b588890a5200ec00e82870d521a24096854f0a9a16842d185a505de07dc20d852b07ba1a54271865303b20d4a096c5e10afa14542ce86a71132171c2568b2b0986220435888670c16000c4e580ed007211bc14840398bc214a428a857d03aa0a2410e83b3044607dc1d1803881db1c9c489812c80072cac2f0857d0a2a167435388990a521aa434486b110ce222444084c305da18543b2803b003a000c2e285470a9e15342d182f105de076c0b281f708b219f425a83cf0b1d000e15485e10afa14542ce86a7110200ec35888670c2a226429486a90d12153c2a685a105e20bbc0ed81f703ea14ac34e869b0be205f407683b3000608641e584e2855317842be85150b3a1a9c23786b110ce0bb444c85c7095a0a463b78433115e131a00ec57d003a0f34501428780761784294857d050e0ebc1d18b10817f02fc14741e3805e07ba05fc9cb0afa013459585e10b7e0e9c14886a70d62226443386490592148c0f1846f017e0d2c21d40bf817e28743b740bf8afa17841d683af011e17dc29484c303be0a1416982cb017e153c154894d02be058436386df156629520f1c57d0bc202f41a68343059a0eb41d785f708de078c0ef854f030605f450e85c504d22762291c5e103b22bf41a1846f08771dbc4898722868702f44a542c985920d0c2918725122610ea291c5bf074e0a84390852308de2954398452385421c84187855315f10d0e16486b110ce0d0c3a286d1062a11bc3c4851f00ba237c43b8a49164600cc0f743438bc20d0c1d683af050605ec23785cf117210cc24c89af0a32117c2914343869e21344f342c98d521a2435888670a2a0d0c164872512261e243b183db03aa139a164c577054211bc3988a7f067a0b242d685850b7929fe2f083ad051228721a1c6b110ce178417687630d62219c2f082ed0aee29fc50e833d068622bc4514a7f8d62219c2f082ed08de1dba533c1cb047528762f083af02f622e4457c49913e10a462ce85070a2a117c45687590a0a0c541488af50866017446f887714ce2c823c1cb19075e0b2c2a7815e8c3f147c2a24061861a0182148c5131001062e148861f031507162be85e10a2a07121bbc00d000a1c32026c36706de0dd402687bf0f4e0aec1bb873706ba19d43b64377809a0d9c1ba87a70e2a0dbc3df81390f1e0aec595857d0bc2135c59483770b3a1d5c50e86b089af1ffc223c467104501361ba804d07c3117c3d4404d86de0d9c59589cb14fe01343c188790e52244c23787b8809b0134147c45f105d013615d8b2b06ce0dbc4e58a7f09ae013449083770ffa244c3908515159e15f42f0859d0d621aa43248689088d013615d857d06ce178402680bd069a0ddc3fe82d310aa1aa42ce851503ff117c3ac404d87ee0aec1b3836f14fe1e2c36783770e8a22bc3b1834f0bc215f42ce86b110ce2aa42ff828f0c1607fc0ea828907c2013411144d785760d9c26b892115162b3e1a58ace951717842be8a8b0b3a1aa434486b10c920aec22381df159d111e169844714f52b3e56789f10cea1c8a490c72506ba19d44fc44d7924217842be8367151616743588649087602f423782d303be1dba21dc78908ba1e420ffc5e10afa16743588867051e2aa42ff85e10afa167435486890d62182c1ba81d5051210ec271821d09ae07fa53fc13914fd26de4db82d2965715f42df83a700361fd438a4b2985760ddc3d64a8b8576141c28a8513100e2a2c3a84b25960e16f258fc5690b56236629a88d908912c6e2b684db13bd2c3e21980b511ed0d663b183590e4524ae1a581df125527f62f189fc961b07644a9423186c608c2556c00b07d129ce2d5876c94a312744fc4a2d815e070c184414f856a28b2048c091029d28b61ac841c940b05ec33083ae8197032c22649df8a6a28b2065c4490a6a032c1e848f3917206540898b2290ef0654549420b84160bfa1dac0d710ed0a3e14783b491cb00cc1e848df80ba09fc47983f486ef0c5402e898513bd07fe1bb81fe918702cc2f146bd918629a2027c0d7009d1a062b18a4081bb032c06e870c8caf01740298aca8c9f15e406f84a906c611342b882e28c4f0384066870c8aa7165406880c501aa1c84356851b041207240f388df00f5148e3ac8a55100100fe01f803d09dd10ee53686a90d12143c26981db0d62182c43381d505121b2c47282230306013220cc049023d01ce3148661140a0ebc1d6817d050a17c403986810d3a189c20c86bd0c9e195c53944198b8a171c29584190a4a148c25a894f0876154a314c2ad1102188444c8083129e1714136852514e614ac314869c947f0c342ca8aac943f16b41ad82b506660c340e182fe9333002c50f463d8c7a034418d82b913320b7a33fca5105bd04be1ae82b50c7904ae1ae84a7033a1d1415a857701a204ac097815705ce00ac33f43a382ba057c2a782f082570d7415a857701a2055c1738151005604ac1d18a3e94e70ab42d28a7301052c2615a857706362b8446488cd0cf52b3e1ae872285930a844f44161875e0eb40478160814b0b240524a678452299a52cc59514b125e62bb8ace80f70aec03d446b8b2611aa3c6c5950f19163e2c7897894cf08245334933959224ca52cc31114b129062ba8a4288c30c6c23049dd86962772055c5770155))) (q (ReplayFast.packedGroup 6 0xc41688670e0a0dd42f082b705da1c040018323067a0d3c20e86fc8647000c25185e1075e05ec45c42ed874e079c38086ff06460bb432786fc896b1c142f0857d0b3a12d428687028a471134225844107ca26ea286c71b000620b42518489042e0dd427485e10afa144c38789790e021c1c45c85a5068218a450244b58bc215f42ce882d000616fc16387ef0a0a122425a81c9894610cc45c84c702da072225ac4a30aea0e9c2268a331172052c011449b8e1e144c38d408b927e022a20dc1cb0835008e21980230946038c45c88f7161e004404e809710b213dc49b40b7869a0dd405b448994621bfa095c5930255116615381df068a0b2a21dc4b712c9106e38d83d9061a1bfc28a84e68813178c2a543dd8a0e244216ec49d0a9507ae2c98301132e19aa0f1c1eb067a0b743c280b303961f5c0f182d30c8e1a7c46d851b0fb1078e16781e286fb11e438441e385ba1e140f181c1037607ac19e80b303961a343ea837d09461f5c46d87d907ba29042b18ada87bb1b6402e88f286fb1c24194c4690fa5078e16e81e283d715d416e83dd03d509ae1be832904d617121eec4090e120f7423c87d488130b743c287d7046a00bc05981cb018e034c372872b037607043b4835105a6191c34f840907ba006a204c8db0fb20fbe28d83cd8b22203216ec2dd05b60f321f0c5ad0b790f3647c83cc87bb128c1e6ca2b0b790ec625b84990c850e8e2c9851b12d10a5614a8277047d0a462c8829081fb03f408d43538086186a148c52f0a05055e0a88157052200ac4c34167895215e448e413b82ce04ea164c2b3061a2b7a161c6b30a0e1a92154c549140103ee0b480fa854316bc2474291888210fc09d41bf837606fc1804267834e279400d41078b020fbc28684ee82070acc18583008203040408181071129040613383af020221b2147c49f15d10a1e1fa8b0e84f308244ae426983be29a2133c3af11061582057c2bb066a02bc50f425984322c043b14219869e0d2c39241fd893610820edc4890981072624384c0831715dc3cb41738aee1e420afc481095504be25b8420811f164c335808e825b0a94153879a80b7016c204412b872a0c02076c0ed107103ce4558991142903b624c8a4481a310840098998817f05cc24584bc809b203c026408f8bae175425d8820809b1fa437588a6807716c42d98a44807316b42de8a9b0b09007622f846f1001000e000871500061cdc00e875700721e3c01d834b0ee900ee000877500021c540018737003a1d5c01c878f104e1b9c405804d1656130c2be85e103be244c3ff85130b3a1a9c358889910ce19243c140398aee0d8c32a401d80021dd42f08001104e15f428a859d0d62182c43386a71132220400187370e2a013459584c315fa00e43c782a10f4d000e0008715009a2cac0018757003a0cf41a6834f13ce2c243c7401d8eea209c3ab87e50dce202c2be85e10b7e0e9c00e878f03be00ec358859d0a0a141c28988290ffe017404780f30d7a1e9a047c315115a2bd443b89d28077219c32483ad075e09e41428aa4803b209c3ab857d0bc215dc32a835b0f7e169400e87a700761ffc28f80f30cc218a42748a5480770ab42d2857d0bc2144c2ce86a70d621aa4310862910ce1a244a783ad04b20b0a00ec7570b7e0e9c1598ae11046007452a84670ffd00761598a3f039203dc36240038002209c026857d0bc214542ce86b110ce0bb43ba4001851e02fc0268b2b0b7e0e9c4e580030002007419e803b0e86023c3b1833f01a2129c451876713e215742ab855b02621fe4572867481a3007459580010b7e02fc02689cb000600ec391408f867a18f458489e880770cf41d3834b068200ec0478725126a2bdc25385ad0aba156c49089f902622b943fc408f8aee0c6c46488cd011e04bc068867e811f1ca44cf892e80771c840958748803b000400e804d017e000c4e5857d1656130c2f0812d007616740d0851312261dba01dc57d0bc21a9c35888811132219c01d8529075a0ebc04780ed0746153c4d5861c825b000400e804d139615f459584c30bc204b42ce81a10a26117c4898800825b17843538881113200ec294857d0bc21a9c35888811132219c1d783a31631000602680bf0006272c000833d069a0d3c4f3874316121d8a000c00100e7117c3bb4001803a013405f800313962cac26185e103fe11bc0af80010a3e01cc079866310aa117c3c881df068503ce219812c80e7130c2f085770636295407986611102226401d852900e6117c3e085ad160503ce28f843300ba103402383ad07620a0c53040018afa17843fd86df00e605943c482a5017a2754527886902fa19042fa845f1102199417783ad04ce2a94309862501e600040fe416586360592039c57d0bc21694156807282cb28243dc80d5066d057e2be85e10a0e16743588867075a0ebc141817b0b9e10cc28f8a60825b0eb41d7828302f6298205bc8690c8217d444088990cca02da076c08f0b8a057c134818a816f1784294803b0afa0eb41d7818302fa27d431f401d817e0f82001c9cb0afa2cac26185e10a2a167435386b10d52220444c88670c92182c3448529000603b401d828700721dac00e85c50a8e153c2a685a10b46169417882ef03b607d4096835303b2264c27180b70c8904b60b2865d0cb217b431980ef096900762be8b2b0bc2) (q (ReplayFast.packedGroup 6 0x3400282bb06120dfc372857d0bc210c402086db0dc600dc00d865b062a12d436886c9021a1ac436a86ad033a247a086c57d008e01042ce8505117a26e201cc6d30086011403e807500fe1b5c49282bb0b2a04341b3837f05ee003c00680050dda15ec2aa82c30d5a0d7401c86fb001e003400286e50bc201fc03e8075002e006c3fa84af06ee22ec0c382310da21b3449586f285871bec007800d000a1b942f0800f000a003425a89bb0082003c0028043001a04741a9817b01b21b441a683af0cca1aac161859c896b003c002800d09130004362410d8da601f403a807f0dae04343768469103a1654012857b0086011449286fb0db61b8c01b800f000a00343608313061e0c5437286d10d921784287859d0d621b54356878700050436369881d0af6010c022807d00ea01fc36b8925021a1b04189801a821b003c002800d08f2005a012c10d106e168c01241c5846a291a012c10d106e00943ec854d0352071441488b90c3507162fb810d106e00943ec854d094625142ba810d106e128c0e2861308910716244854c811f0c741ab84b507860a641c14025912e185441f808f0ace1cfc0868837004a1e5c251854d10361fcc37a883b1162071421f875f14aa290230ac897021a20dc25185bf00461a042a6810d106e1bdc2ee88b08c2710fc458408f874e153407f810d106e009430985550c2a20a4001883f011e0d942a6810d106e244c30dc46f100d18562af855509461e1c5064613804a1e5c3e2877d0a9a043441b82350dee22c441d849908b2077c32088990bba20fc2f085a506de2a3452585c68bbb126425b843b0a6614ec2ee84ca8c23224c2ec45f78bc622c22f5c5930b520e2c2eb45cf83a61ba22e2c05d063a09222d0c3550b8a067c0c783830b4117161e183c9053e0e0a2d9c31d096916be24e89f08ab70d844e3428f86f618a20ebc311053619dc2c986b913ca075c235418b86ae2ada098c28f026200ac0494025821a20dc0128896811f168c48d40259076156c163818b10620094234871c804b20c4251808f0f5e00943ec858311221134225857107b218443af85150b5e1aa434484e703aa1df22d7c59d0bc2119c0118806876316944544025804a0c641d8871c804b0d7c01283b188f220dc1d885a3893222c21d8c3b108a90096163818b0e3a231c2d188370352225c06c82df05c60adc01286b28b47231c37b846d1052036416f82e30ae20adc472844e8b430a5c1e0458f81c20b7a2acc3c907860e243ef408f858e062c418808f06160acc22f84691052262c38e4557861603dc062805d11aa279408a43b18b5622c2047c557105211cc38e8559021a20dc37b85a9011e069c1d888b08b0b03144e245578ab2059c2bc810d106e0acc25185a90b7a0d6c45885a90b2612dc555843f0aad156641f87d90ab220a4000c473000115662ac855b81b215362a6871c8ab31f6441f85e112ee153438e830f01861d7c3be883b0a2a16743588867144a0cdc3e245578ae60e7436e84dd002204da2a9c315057a080452b846a84a318d4128454d88d220c22a4c48b0d5d151e01683ea8a4708d415385a50bd5143628d8909130912d61e483c1034a0e0a092c5a50656253c091812513d5018e5538062893706941e4448981ae0fa2013cacb089e001c013406180c21c72211c3e511ad107611a85810f21106e1a585588047128c2ba82870046178a143c421002a002c00983d107aa1122011c0b31156128c2ba85bd0866133c20d833d098e05b421f84b708921bec41e877f07b20a1c3d8841d0f32077c15282d10c8e1a7c27284e709a6141441f85150ec21c4c2a285310b821774011441d894610cc26384b7050e1ec4455877f10661bec2ba85bd099e106c19e817b02da03641af835b05b20b6c38f87db11ee1f1c4ca8079051209943b04287894610cc26384b710660a1c06c84690e3d0a1e2ba84a3087e11241ec88ab0866131c25b877f107a1bec29a80b30b7a133c20d833d0f32077c14387610a2a2bb41694287894610cc26784c702da147c20e8311062a008c143441d8a3e1c4c467828100ba07bc00880e2883715d40a588a10bc615c4068c56301a10986130842309cd10261a282a713b50c9657f84570b790c8e1b084a902aa15a42d58aad08a10bb62d28a38839b14bc568419186f6225207ec8e105a1009e01380fc811710d42a24061800620b42f0857d0b7e1c4438586bf011601842ce86b103221bfc0e686fd0daa1c0c1768627041a128c2ba82b30b2a281c16c8a3285db128c2ba844d03921fba0e6c191000620b42f0857d00c216743548689094615d40458595074e1b040e6844b0fde0f942fe83230f1a0c941b1841b05cd073637f85e100060e9c05980dd01be0af43818325127e073438041918fde000c41685e10afa01842ce86b10c92128c2ba871b0322148c19180b30c4e1bf4381834d136d0646001882d011617842be80610b3a1ac432485950b7e1d3438181910166267438381c905610646204800280c3000c41684a30aea022c1d385bf0a0a018438182ed0936064451d83228323128c3608531032222e2030c06109110bb6001882d091214141d382c70e36144c387854b0046178a045c7ef096a1c141ba85e10afa1c4438586bf05da022c381432381ba148a176c0030af220b425a86b109460bb4313852285db) (ReplayFast.packedGroup 6 0x141e843d7800a0f5a20fc005083d148600288ca87ab00141ea451d800a19ba28dc0050c2d1466002866a8a1b00143284503800a18ea198c005066113fe00286ba89fb00142fd44fb800a183a1c1c0050b810d260028382810f001404341258692049204ac79d012a1c9a27cc005088a1ab422b8a110e9d122600289b30e1a0e9c20f85bf0afa006c24484f58aea13d227bc35b07c113d62618b07050d016e28f843500b513ce10a81ef00eb082403a41cd8a660e342ec4025839a0092278c50d00490e8e1d1802487df0fbc01243cd879a009213cc279004913a6548802489c32c6c012448589d2121226ecad50049136e51f802489a3261401242b185620092183c307004912d63c680248967272401244af93a60092247c88d004911fe52c8024835f06bc01244658ee6009221dca87004910c6538802488431d5401243f58c9600921e2ca3d00490dde421802486a725640124305934e0092107c20f0049081e103802485ef13dc012420384060092106c20d00490b0e2988024854313cc012429189b60092104c209004909fe27880248463164401242158a360092109c51d004907f6274852083df165401241478a32009209bc4e9042504be2748214821b140c012407f89fa009203ec4fb004901d627f802480d313e401240478a5e0092022c4f50049010e2748536808313a426e403989d20fd201bc84f0049003e2748596801b0a9443281df07010016007800d000a00dc11886c5084212642368016806f00e401b86fb0bc21b642ef86f1001e001400686ed1376119c4a286e0806f16a40208039006e0bac03f807d001e001400680450dca179437880430da215dc48d835b084204dc1cf84b71556158c2474043801e003400280450dca00dc37980410d5a0d3402386c90a2a1a440ec86470d3e010a023c005001a003c02286e500721794378810d058501162d48005001e11540f780450d92051c13f86e108f60dda022c0370b52115436882a50de61b34002800d001e0104356835110ca191c34f81df0a2a010e01b82a5008e01144ed84e10dee134414840418072003c002800d0082005c2f285df0db21a8c48b82a0808307f40208043007200dc175807f00fa003c002800d00d21b941cf85e10d4604bc308406985ee01040218075001e0014006842100d216ac0a984c50a921b14514846f0dc101060218041001e001400685ad0ace285436280e508de244c37042f786ba00dc0078005001a1edc1568043008202cc1b083630dca1b441b4899d0c822204376898f0d82117c5084043807201fc03e8075001e0014006819d03460ddc37284730bc222ec01184ae8083010400780050086003408b89ba84ff0114020829b063a08fa0aec15d075d08c624e8420828f0114020851f028d072614d83c4828f0a6c12140e7854a071201cc00f000a00341a982c301ce1bcc01c810d0a2a1b2201cc03901ce1aa4344800f000a00344dd81470dee128c2ba800f000a00340e483d909ce08c422680d9162a1b42118c43f084107260238464828f1aa434480230b7e128c2ba84d309be0f640e4844881cf003c002800d01cd00e60078005001a00e4073c147002d00e603a807f00fa00dc2c1859d01ce22ec01c810d0dc2144c379410d808e010413f40e78a0a011c020846d08de1bc445e86e0807300dc2c1859d021a008c4dc40378da601fc01c832701ce164c03e82f70742207437d800f001a001437285e10b2a009401b8a6d046226ea01bc6d300fe00e419380e70b2601f417b83a1103a003c0068005006e1b4418789ba806f1b4c07385930df61bb401c800f001a001417b86e506de17842bd85a50d4e22642e384b30b2a00945618a0b0d62192443386210dc600dc153833f133a10bc19583ad08d204fc55140e781ce0bde369800f000a003417b831313750bde18286c105ee1bb2182c00f000a00344d940e781ce00e419386d300fe01f4022800f000a010c00686e5060a16fc1d083090ae20acc3688489001e003400286e50b7e2bd42be86db0dc600dc4dd801b062a06dc08686c90d5a1b543584305801e0014006830506a71b1422f86ec860b051c378802305871b8423386ec854311b4362414788c61bb2073c00f000a00340738017028e17943724147801e001400680e7002e1b4c0a386a307162074189847906ed051e007800d000a039c2ef801681cf1534007800d000a051c36286d3008a010c23986c10cb61b44007800d000a051c36286d301ce10c437284730d821a8c01c832700ea0a8423586c9084210ec29786f315e60092150c353001a15c42108499096e10ec15085c90a76067426540e7828e1b4c02280430bc21b6416184b50d820c4c0d4830501ce157423f44b5828e003c006800508e61b120a3c6d3001e00140068147002e17942ef86d90d460e2c40e83131245051e2ba8039064e003c002800d094612d437285e10d4622ac01185bd07d2108424b84b7155610fc15081470b9112d625185750da6011402184b5060a0bfc2b585710b7a0ee445c8a40896b1b4c007831306ee12d42a6c5ab084112d625185750b7a0ef445c84af88f61b82218c00f000a0034351838b06a72aac21042f78082010c231893c85871b4c0028a3706162b22118c3150d9100e6369807f00fa01d436b8039001e003400289bb0086011449286fb001e))))) (q (q (q (ReplayFast.packedGroup 6 0x68e2528016833b067400b419f894e005a05fc1a3002d023e19881a3031e07342d88ab50aca0d540cf80bf0669008e17487fb05aa202c2ba808f0562005c25180230bc20cac3e685bd028e22e41c183bf058629d2047c08f10150bf611a839e811f15d40478753046a205c28a859d0d4e22641f783a9093a0bf21f7c4270852167c2d485c3103d0ea611a808f0ea60e7e28a859d0d521a240ec85bd067a25ea17ec0150026002c32f42b18bca1f342ef8421103d06461ab829b0b65023e047801708c6203a047c2fd05aa0ba43fd821305c60174158847f063a06a43d188b7023e023c3b880e901661eec1a2819085c71c44234880e85631f3417e82d501fe000c2ba84a30562158c0f78787089a1e8c39980b3054a0b8c1a6897085630ba43fd84c30656128c1da85751122197c16a82c705610cae2b485ab0c690ac625185750b7a13d421f82b1036e0d9217ec2e90ff6008c405881f05aa08c410984730e22017452485c900160faa174c467101d0b5616a84d3102d0b563b888170a0e08d416a8a890d25032614d80c885c717841ba852885ab109421484ea855315fc1ee851107f6280a14ac0110012038a13cc55514b9097e2ca820512ce235201bc617006d08ae46d84b2814b0a9411a859d0dd2071435386b11102219c05282f0844303dc44f42038a3e0ea20f8c57901b20b920d2c2bf0455060e159830d05c90606148820307dd05f60d28a5282bf15ec1e081a50a05049e15a846082430c5413c84af00ba0fca08bc20906220a6c4cb851d09e1032618e89a8810b08c402385d480c703e403140438c36006e0c984fc802f1a642fd80850f26005c3ea835f0aee2c9200bc779106a1a6400d87ab010a1e4c4318719061e010c2c982b3002e15dc06c82e510fe02143c9857711da10fc24b82a90b81010e00b875b0a2a0e9c0428793107217842be82210b3a1fd438c86b1104a219c51287c306b6010c0a780df095204c447640438e760604365401b874e160c30e804300361f0c00b875b03aa0a244bf85bf010a1e4c1ad85ad0aee0f8417182310956120405ac0470ba5010e04287930aee006c3e185ad06b62c4a00dc82d002e1d6c14482ad03aa0da41748341064e160c1758515074e02143c986ef0fda204c00d85a9046210ec023843110ba0e7c2e98263016a0d8c39d811705e203a40218049044618ac316862f0c4218e434486650191045e1a081d50512193444086390c0e1a2433080c984c20db41d5817d0306229c2d38127065502d62d485bf010a1e4c2bb891b05c62c4c0af404386c606c408b82d90239005e090882d00861eac2c1801b010a1e4c0f8835b002e0b5416d80ff0636032414a825f023e2a3c0d88847007202d212fc25f00ba223a14ac5a9042a10ec023843110ba0e7c298827b1292091c03f84030871010e0428793002e20b40f882d5163a04842bb80f709b615fc00d85a90b26010c2b9844300250a3e2c9846b0aa6015c17e4017810a1e4c416831b0aee005c4e882e4802f02143c9882d063615dc44d81f106b604842b785650ad60acc15b87ab002e160c029801b052a0a3c097823f048a14c429f8a6e83e302143c9831b0aee233446481f111a1032604287930aee0d8c06489f311a10d4e10a807e85c702143c9857710721cd448d428f842a10ec2188353073d06be2c185e10b4a26043308665051e1aac2838ae6824302143c9835f062e24e40908825035e275c0f8c0850f2615dc06a886a835f02143c9831706be15dc17182df05722c72090c6a1002e2c742c740858d32021447687790faa07c43ad843f093a16ac2ba82350b7a131419e8357106a1cec3e181df054e116432086471102188444c869f11b6139c2898803084206bc41c87ab0b4a0dec0418a9f129e0484126824f14d61b7431284ad0d2e14ac2e644e794c6139a0f8c43f093a16ac3bc87d50aea085c2de8357106a278c3e188fd0892191c1ec8adc83170c442d6835703160dfc0f883c30526153231ac575160e2362319c29103de0af42b940cb854e0d1c16540858d32032c3ad857511da1de441a89e30ffa2c1c21f834b089224041ec855114ee21cc04240cb8d32032c3bc834b0aea20d426981df0a0e2c1c476843f120118a611a85071206106a065c699074e15d411a88ed160e032c30e85ab074e0b1c21d8431123614c41b2850d0966211a065c8ed087e2c1c2ba80cb074e08d4101829107de187600d882c869310ec218850d0a6212ca19ac3490669186e30983c1070e165230bc4f100ae147230ac51d078d075e1c581d68c270c4c308c3c307920a7c28e460f81f20bfa2fec0cf02bb03e404340a582ba02922fdc5ab11d917de1a382d082d30f0c1388169013a021a2eec5750632262a197c579065d15660ef823a800b00142ac45cb800a1e92047c005011d172600285dc8b4300142d045b3800a16ca0ebc00503ad155e002855684cf00141334423800a108a0f5c00503d5170600288e48197001406544e1800a13822d1c0051645099600282648b3300144ef4281800a0a022cbc0050b950bf600282fc815700140554307800a0c1a2cac00513c912be00284ae88ff001423f4591800a1f7a2bdc0050f9d15360028598835f00140d74465800a11920c7c005031d108600284208a6f00142fe43f5800a0fd2298c0050e2514be00287ea87a3) (ReplayFast.packedGroup 6 0x1b0c0f388cd125e0cf4510872909321694156815a803309cc39581a10d62219c35388990c4222041ba85e10b361c9407f84630b06085c2da858d00321c8c5128729056a16b409481ed002206f416085e3000504a607f8033000603c6583844a81df2c1c448401986ea16342bb86c30e5a170c17382a3056a0ae417882ef0e52122407880ef03ee07d42d2893107620bb400c84b1025218dc19645c38aee0adc1738723067a2bea2dac0ff066f036400142738b361c9423185bf05d60d7c18c81a907860f24139833701b2170a19bc337074a05d408c459b8b6a1c840d086b10c9203fc2e483a70322166c39184590e7917260d086b110ce1a9c44082c708c61cac2f08375149a03c4361872304b212622dac4630b6a170e22f87368b6b068435886490e7a1a444c980b3067a2c1c2ba89e10b790a4e14985948b6722d438483170dfd169e289877a8b371d2438387b30e520a6c2ad455780ba047a2a6c1a9078d144643d81a08997165408f40f381e61e64265883d0efe144419e836106ba1f6c3e382a703be0b2c42a86a9046a144c25d859c8a23206407a44cb901222ac4c887f10662132c38f851108e620ac0aa814b0a57112c2f184228a2326443f884eb86620e0a265c19d0705132602e8464898f260c2ce4027804e0956255871e804f009c25e414d840e241a07ac46f1055009e06180270af2036418d859711f6260c2638027158215e412a80d90636017445980f51122047c0a6826703622c1a263c57906be0952013c57901b20c6c2cb889b05ca0adc351896d0306009a25dc83d157212ea25fc467106512ee2cd85e5097612f6204882a897722ac2ba8b070b7a0cf4522843f0bc6139c059868c894315d458385b509cd102622f883287f30fe44d884bd099620aa1fcc1590f1e1efc11a84a10bca10243ba84bb0a4e209c28384d308b2077c320897511120f6427583ed07f21ffc037c51f00dd12ee25d84a10bc220ac2d485e5097d12ee3ba84a10bc220ac3df81590f1e0cfc2c987a7001a209a204c7bf0eae05643c787750812209a250c1590f1e1efc11a88270a0e1674358864908b21dd2230c4a114290f7e0e680b482bf0f7c2304159936205642bb815f14e613241af87d1000612ec41541598aee056427a815f097a20ac1af84cb0fa112f62d484ba82b303fc0ac44bb897a02d20afc15f045712ec38a415f888e1ffc1158435098e0acc0af87570aae11ac415415f898e0c3c295882b0af6057a263c7a7098e1d5c295882b0a9a02040af44c7888e1ffc1158511104e0c6c26387d10bca150c53382028aaf03fc00184c70fa108ae07f84470ffe08ac41580030fa20c6429587570a3e017414d80c90b8a242c2a28b17128e155c097452b8a22177c413877503aa08ea115c22b010214ac3ab854d0f4e0acc1878a5e8a9b144441387750aa61f442ca854c8aa7075414488bf0c622212295c22b0102144422387ff104e141c269857f0a3e0c6c02e852b05361f442f28553048a07cc2bd87a7025e2b9c00486a7111213bc1f68abc8af70acc52f455380ba0c6c58b80c5151d14ae02e831b0a3e0204101890b048e2c5c09782b901ee23d2115c4470ffe209c28384d30afe057c3ab851f06360174298852b0a8a091c12480870a4e07cc0e5888b04551536288854d0fa20c641af857a8a9b1dd441381d50a51057e3ba882703aa144429487d1063213f41af815e8a53179411d451181fe111c3ff8775066214a43e88003105614440bd8195034e021c299852b0eae15dc45584c906b61efc39787a70b2614642ea452b8a3e2522288c4470ffe0cc42884529888e1ffc19881a90a230e0c00b84810ed913d653984c889e3131c38a44e38586011c1d044cf8a66021a266c1970356021a265c4bb000504062f083750201132625b85bc898f15dc1af865489870cd400b44bf8ba612f60e6876c897711a441144b986aa105225bc3550ed9018e03b80628967046407c84c084d706ac0cb826a895711a441944a7856607bc2b940b5846202d221bc3e30ce210da252c6650d56198c3448a2f09c5128e0e68286814b1784000878f0f7e1d5c4df87748047008c0524125804604920b0c02302c1074601181d08933008c58c447f80461b52238c02315490dae011836a88c3008c4534443804617c221cc0230c0510de01186788867008c2f74417837604da20ac9f70823004c00a800b0911101609e80e28087010c30942e9890e11c2171c4730e0101c60cb808680df0cc4202406d83d203544d0404d960e0e7c198853b1482158c2e9402380460ba43fd402380da1e2c026802280db0b8c405804d882e1054208807100de01b422f804c85c70b8c06c85e3101e118c5838423089510a61958b24884f0cc41cf838302da06ac135c08709fa07ee1618544827316941354131893e04c201ec03d03f502be09c80ae84bf0c7412f4037863a00da021c3130085032628f80c882fb0c740be42ed8b120bb21d8c58907610016188800484d30d2c134426780f2099a212cb07102906c626181b08807130c21c43fb898612f21f7c4c3097d005e2668016877f132c00b43a98992005a1cfc4c7002d0e0e2678016834f069c00b41ab8356005a0cac195002d065e0cb801686ab126400b41a98352005a19ac437002d0cc6219801685ab12ec00b42b18972005a0e6c4b7002d)) (q (ReplayFast.packedGroup 6 0x25040698199019e021c31186b4807b20cc2f082350b3a03143e080c1062a00f407b80c70d0a046c04b8088807b20cc2f082350b3a03143e086b10c92219c1a680c1062a00f407c81070d6a097c029811f02f6099c47480870506081456c823f0b8209e2083c5e1046a167406287c10d62192443386a711320d3406087e90dd61ddc08388e9075e0a34142837903a220ba083c1b30bc20d340bd810701660b34169854f055607745618128820f0c5408f810700ae021a062c6b10c92219c35386210bc210bc062813f1339041e18a8ad90aaa158c32b403d862a03d446e8367075e05ec08e811900ae02cc4ce803d0f8103d635a825f0bd1030600088228177009c060818d004e0d3405180b3017a02ec41140c18b260c5415387c1072a2554237882304be02ea027c05300ae013c35a40bb88ea15d4058cb070bc60a1a051c1c50bca11bc2d488230aea2c1c251804c807b234c1c980868043009c0c6857f062a03fc10b80a3057e03dc08a846b09761be43fb859d0d4e1ac44448649016203d404487c7133a254c01e80211066041c0da81e50292030201ec7f70df203dc15f80a3000a0c541758217017a02ec41588511066041c0f981b505fe00f40b882630741041e083858b09b20792044c2bf011103d606380f481630afc08a846b0976043c15f811508d603dc18a81250f8e02264698089010e02c41c98563060504960c6857f057e045423584bb0b3a1ac432484591079045607b8027062a015c08a82210236031c23783f8822b15fc25d877f04ce0454087c0b30c5220f2013c0270edd03162d2836f144d022609988d3010d009e01382bf000a1f2c07f808900ae11ac40480c50f1203560618002818b00143e58027057e022402b846b101217840c68a971009022601380f7057e00143e5831501fe201404480031012164c2358303021e17940d38115018a1e2443a80d4821f009c0c68805152e10b43c44089804e03dc18a88c0809f0af4235402f8af20b22013c0050f96063440280270f1200bc0278673011203f615e828e809f00143e580270f1220140c680890ede00143e5831501aa0a8c235880108be1ffc23181a7009d03560ef834b07022192017c0270f1203f44028239047a0354339802f024a2024087855d0ae223ec2f94125800a1f2c3b7818d0bc22a5a06ac1cb000a1f2c15e80d5021e071c404410f862a20042358463034e047a06ac76f057a00143e58315016618a42f085e5097611ac0d383350706067c2ed40278d1603f408782b3000a1f2c18a80ff024a036406a80030ce6009c100859312650496159831511d5043e15980050f960c5407f8057047a11ac09240fd800a1f2c18a80ff01fa1e24159810f00a6015c339846b03ce049640481f10005043e15980050f960c5407f810f0ce607a406a82c9049215e414e800308d6009a087c20103ce091207ec0050f960c54092810f01fa05740af853101f2065408e415f8492242c1d8415d862a063400287cb024a014c3398805057a11ac044c8090bc20222092c057053a092448581cb0ce62014294802b853a069c19a802a821f0c5407e810f01f2065408c410f81fa00143e5857f062a03fc2988087040a090456281cb0ce6201415e846b1012178400183dd07b203c207ec0050f9606342f2880501132a5c3b74005862a0014113822d046e043c16f4005811211b40028315024616440d481d700a304942a684c10902147401bc335070500161168205000a00dc01c820101ee1704114840b02ba00bc0af402b80560142002c2050b2a0014183822d05b60c5401782250452233a044c315011221f42ca817d01fa064436280f702390646044887d045a00bc0ae40fd90fa08b418a80fd005e0c1c07c8591010e091c17d86b882fb08b418a81bb12161644091c3890c1d03f609180fd10fa165418a8a930b22242c0afc67308ce1ad2091c037007203f443e8595062a015454985210b22242a044c51f0112172c23a8122824b06a42a684c30a39048e0d4822d04720c542a6851d066a176a044c22d0ffe03f4091867303d20222091c22d03ce0226044878881fb03dc0638306811300dc1168805011215542b188fb039602cc069873103221ee41c08292811300dc0eb8809100a134c40087dd0dbe08b4114850503960c5456b87b9054e16940d283b70ce606cc4aa876f06ce14741a280890b961cc40be80b301fa0b4432086210a46253c54f8125087a093c126812302bd0ede1168229062a00bc2ba8043076e0c0428e83b9009d0ede116857111f50ec60178672860f0c5446a859502290a4e15385f6844f08b418a822700ae147417f425f818e035c35a422d845a0c5412f8293023908b6183825f062a015c1168614865b017408e4293860e0814149430784be001418a832d0b220edc307429381f20bec35c808684bf0a4c12f415d8b2a0c540be815d023100de1838036865b0c5411f825f05bf015c30a42c1834e09ce0ca808684db11041ea41f788e6111400188aa83eb0e5433a41bd8aea2c920b0c28d050a10ca0adc44107ca0f52094c5ed08e1006600c84690df9006623180ff0b361c942bb82730e5617840d086a70d622204310889910ce0064390831b0252056c4cf80ef0005056e1ba857701fe1b0c497889b0e52122404183b105da035413682df067a0582094c3750aee) (q (ReplayFast.packedGroup 6 0x31e4e686a8818b15e4583859902b6112a016c76900e61dd401680ba818716bc48d40c186620e7a05dc0a10e0100b63b180c30e860acc187898906b600b43b340a386aa27c203ac0750e8502862348776813f177c11d409b858e04f41ac80df026227c204cc9f1012f127421f8a40811312744b94075800a1c02038c0010ee900b6159830f13121ddc016877f0b4a0dbc03884670edd01c648c8070805b085c01640718bc2160419e859d00421a9c0bd88990b8e2abc2568331002d019e0ce81a30751016e2b88563088203ec181405380a601c41e3405383560f1a027c535113a1132024c311071214742c889ac807b147c2988265010e233c21a886080670da4010402d807a0c3c159802d0af203641728593037607b42d4802f006609dc24b841707f602d201ec30f05662624016803d1442164c18081a50a320e6c2bc80d905ca2624024804f0ada0a441eb896d11f50126287857f06ce0cf406c8053004217940d3804880a705ec0c28049866a047c00b89b5013217440fe8544807b0acc187857901b20b940e58989067a164c144803d037607040df83670a320124029817b034e0eac02786650d56118c558405380a61794583811f01360e0a029c3ad0cca18bc20c8222809f0f34023814707e60432024c5050a1e0f3201ec28905660c3c2bc80d905ca072c4c4833d02ce164c07f835b005e00f42f286c30e5214440d0818902fe1ac4433860b12620dac1b385ff06020c0c0f980f7043a086c27c8517138500f614482b3061e15e406c82e5005e11d401e851501b227f201ec0d90af20acc18782e5005e06142f285a90396262419e81670b260e9c13e84630092178c400811f085a0fec0d885c1013e103c203803904fe174a01ac409049620aa017c0ef005d00c613381b0805b03e4040830f056603fc016803d006a00c419b82e4807b15e40014035805a03fc19b816b01f20c3c08c402d861e15ec07c8081056600b441580d90af20b94018816b023100c617f8303082e07ba016c30f0af61022010c669075d00460158021034e015c03b80ff0022000c3cc80070f1e04842988335007202842a3805b08ba1e22010c0ff0022000c3cc8593005611ac28c856b0baa175c16a84ce802300ac01880110212008419a8b07070500860038021002203e4043802d08ce23ba008c0210062035c06386b7057a034c0158005062a004408e860d032a157c04388d306ca06f2010c00700ba0082018c0310056014c02e8b0707d2112a018c02b000a0c54547811f033a069c0438575160e2784226856315b22832017c5c101e100b610283150a62091a015c463000d008623387888023015c0d3811c800f001418a87d3007a164c003802100221f043bb834b01561e42010c007007a00143e98315057a080409587c100230d043bb4007807a164c00287d3062a20bc01083d9000e004415e8201009e04ac3e0802b09a6141c49981cb10be25d43c8402b800e0af4100803d062a164c5698120800f008401e8593062a001c0d2804f0b82091411f8593053a24cc29f85190ad61752003c021007a0c54003804f07a200c401582f9023500ae010800707a200b4018803d009e08242358035005608bc0338791005e0f9a033c03d000a1f4c05d88490e72067419a80a0806b00f423580770042001c2e083150501001e010803d062a0afc2358057000e2a641f5402180ea147c400882f042a134c282803d000a1f4c18a80210bca00d400882bd040203f409581cb10be1f043c882a712ea02ec05183db084a02cc2258822806b200401e80050fa600d405d846f0e7210944118a85089500d601e83150f2205cc159846b15c2015c0d385850d69008603a851f100208542bf882f0a0a16743548689004225f44114021862a00f42c9882f00ea085428f8021034a14142bf859d0d62192403386b504be00d2033c315007a164c0d280050fa60af407e812b0396217c04b87c0806b01d410a851f007a00143e9802f0f2202ec4e78738804314142bf88010b3a1aa4344803d0b7e00143e98205040208cc114897d1046097c0608791004202ec35a8739006a019c04440c18af2060a03ac0c100ea00ae01e846b018a00ac01e846b00ee14c402b83150d6a10b446740c5807a11ac02b8315053a242a015c05700ee0c542988249109200aa03ac0c107e600f42c9856f00ea20bc06088010a120acc3c885710aba0a8c01e80050fa6028c23780b3089e208a060c03d062a030423581eb00b600e410440c180ba00f42b783a30072102a04bc9530f21022618a85fc807b20bc0448791000a1f4c53c803d0e7200143e9883301fe000c06980970a26141c2648800812f00143e9883301121e442f0857d0b3a1ac435486490d1229f43bb4089807a1ce41598928807b00143e9883301fe00f406a8790807b20bc00287d310660d3406085e1062a00f404b80b301121f041538a13038a05ec2838a93095d00f600287d3012e1194283803c812f00143e9831500ba014c1f988010a2600f40f78209042a13cc0d2848f07ad022604480f905760c5405980d904be042c3c8820102561ddc25780050fa620cc2f08629105d022618a889f11a620cc2be808904be23741c9808700ae099c08e4089862a234c044811b0232015c1394089812e001418a811b0232015c04481b10c4603d204bc31511a6) (ReplayFast.packedGroup 6 0x85c466805a80e7288c39284590055016e350899f0b1e1ab202cc0b910f10156233846f0afe144c1fb80550d62219c3248af1004211ec3ac80590e2e208c3d4826906d21e4409387c080b31d64003871680ab15fc2ce402d84b6236a014c02d005201541b087cb06c2181402c84a9029613aa02cc361059d0156014857509522c7c0aa40298fa200b43ff802b0052016441381590f1e077c46d823b0d1e177c324882b08b2023c3df402986c200a43d38043045500a63ff802b05d601543d6829b0ab61c5423c829b0ab610840ac8361033e02fc27a833103920ddc1df876d02f2122c1d2815102a604d401480e480ab1ffc210882b02b21e3c11a80550b3a177c02cc19f017e13aa02ac2eb104e05643c781df0d62192422c88e70f7e02cc2d0898d00aa03fc19083770eda063c157402d805a111a02ac0b30e2a066c157876c806f150c1c1402d805a0d8423d87b50e1100b601b83f7005a15d4191402d806e00b426285ab002a034c23b80dc806f28ac0aa402d8aea12a458f81bc8057015404c805500560cf4016885702a900b6015833d0e4615d401680370ec60d1c02c8766805b1c8c2ba802b067a00b43b4805b0ece0d1c3b185dd014210a202dc57500560cf402cc5af07c100ae015805580e61dd2015c09900b200ac3b18b07066200b43b484eb073e065c02a81db08a90166015876300b200b43b48037065e028202cc763005a0d7c3b440558af200b43b4835f018500de2b8803700b5012618c80d900b2132a01bc57907ca0384227402b80921dfc04c877b005a1da421084d3006e15d4061802b0eca0a944f885bb13b610fc3a1844907b2137c34786490596072c0168769118a147c2e280ba809301540248505005a1da401b8acd00cf2c1c21340558b5e026403386b10c920152033c02b0eca00b43b485830b3a177c27581a9017501562ba802b0eca21a40598a82805b01cc3ba802d0ece159c39185750b5a0244015876500aa1dfc3bd89f1093a16f44ad82fd118602da02ac02d0ece15d4061895b0b5a02443bd89f10b760bf402a843f0e861dbc0338349117e141c26986a914b61122033c0d5009900b60338327005a27a4487807480cf00b419e832713d2021449a402d812600ac3b2806706d20ab42c1866111020bbc44c86210146032c3bf85a9005a02d2065c2ad05da04e44a7852503720942051c5e50bc222ac3bf80d50169024e04980918bca178445580910efd024e015876500ce160c33286ab006e1672038c0d90636155a033c02b0eca0da403885e500ce1c8c0498575095201d419f83af030e03c438040a188f21c0203ac76301be283c2228074812701c4236877480e3028c038856903ee16ac31a877480e3024c3bf807101261dfc2f0802b0eca0da40de8055067a1dbc04dc3af02f613aa049c5a9012327c40e68073009a1dd2042c5770eea07dc236819f0b7901d602a876f010a15e403a82e6810b1dd4042876301be15e425485e3089611341f28441012604ec0ab408581361d8a03ac453056e0ae41f2867a80cf1794082405b856e249a02ac4670eed00ae039802a80a705a41e040498b4e1dba01bc5070ef500ae01b876300561dd415985dd017500de3ba802b046a01543bf8053070e1474024876f00b6019c2ef803680cf00ac2ce851708f601d202dc77f00560dfc28e838706ce1a9c44c80370bbe016a01bcb07099a00da02dc7670b4a08d401585c7095a016c2c3877680b72c1c2668335077d0126015837f0ece0e1c02487430efe00ac11a805b123216742ef8b07099a13aa02dc02b0d6219243fe80cb10ae13143914049805614741c483870b22012421a851f0909012610482130091014e01582c70eea0e9c2ba8067000a231418885cb0e020f1c02d8479160e014c02788d480cf1dd402a877f00ce1dec01582350e861ff405085150e02010c1ab83610ece1c8c06588550d5216742ef8b0700f706a4275406780561dbc03d831300cd01ee3b7807b0056021427e80670056064c031408580560f1c23d870108ea06a203dc02b000a019e23d870080ab00ac2f5802d959a0352015c769005a00ac03385e10bca12ec2d480550ece1dec4f88af307bd019e3bd802d00561da411a85150b3a1ac43248b0d0ece1aa434481d900f60214016802b0ed208d428a859d0d62192458687670d521a240ec84450686000c391877f0bce0aec19e8066810b00b40158769046a14542ce86b10c922c343b386a90d120764239807b8eea179c16382590aea2632033c1f513e101562d685e10bca12ec2c9839501ad00f62d88084805702ec3bd8743062a00ac033876f007a07bc104821310a601ea01ec0910e86019c3b7805d062a03fc3b4802d046a141c01c803d0efe000c2f0859d0d621aa4324868900aa147c122840b03960f6453d405580ba0c5454c8039040219ec28f8054807b1d0c01c80670ede017418a802b057600b4163846b158e01dc01e40918e860c5401582bb005a0cf404887e1038604aa048c2c70ed2096407f877f0ace000a033c0cf0e8500ae3a1802b0eea0b8c22f800680571d0c050870100560cac01682c70e020c5404881bd06ca034c033819d0bc612ca048c57501de2c1c18a81bd06ca034c0db8067033a15c42a4811f012211aa078c9f101a6216a06bc5d701ab07344f8409b8136053a067c467000d)))) (q (q (ReplayFast.packedGroup 6 0x2154354846f05d6145423684c709761f6c0d480ed09a9012e3f8804a80a315d4273404b806a1e6401880490ec220f428a8445005600a434886470d3e07642504029869600a2024c7f1006200d43cc82a5107a01243ed81a9063a0a6c1e483c7067a00ac1b388650c8222042b080e9065a12fc40440498fe220f401880350f320bac25d804910aa1aa426385050a0e144c404833101da0e7c1c1816d058214c40fd4049806200d407e879880530d4401480188063095401887610f62001c231883d009621543548255006a1e6402480310ec21ec411a8315000e1674233845f0a0a141c404882b00ba2c1c19884e909d60e7c0a684fa809720f401580310ec21ec401a879908b21f1c0c587db0836012c2ba882b017a037a025c0b3006a1e64058882b017a0064408842a809300c43b087b100921f6c002825480631ec401880490fb612ac38f87f1097a0c4c10b8b0700f60142024c03509761e62018c0df0f6200d43cc84ab0e3e01243588649107a076402580430fb60d0c018882a809701243588649006a1e640ec833d05a600c44d24049806a1e6411a89050b3900d601a8254806312ac38f8575006a1e6445588a505f9006601880490e520d5c00c40498e7a0684358864900320e9c0398031820e1cdc2ba8324805f147c045402d80f2012200cc72b0e7a258c3a0802b0bc20684017801900621ac432486a7113215fc0838737005a171c4a6859f0b4a06f4394833d06b62194392402d805e00b40bd8107084a12b41d440318e561cf44b187410056178400c80310ab21c92018c72b0e7a258c3a0802b03421aa41b787290b5a0dd439383670d1200641ad8030805b1cac4b187410bc206843588867005a0ecc28889630e821cac1ba872706ce1cf401581a10d521a2400c833d13d208642d68031815e142c390402d820e1cac39e89630e8200ac2f081a10d5200bc21287370aea1a2435886490032141c2bf802d00420dbc39484f714fa1c92017c9570e7a0064395802b020e11d4398806f0e4a1cdc4b187410bc206842ba86b110ce15fc06c802f0e42154c512872715421ca2017c0d9063601c402e8a8f0061006639580190e4a00ac17987250432068435486890d62192416582d30aa202cc39e81070e6e139448a895e8033016c01780190e420c340c080dc803300ac0178291020e1cdc2bc872b0216043c08285ad0e821ce400c87270906129a017c02b0e56016c0708721021603843908289020e1cdc06681a10d62219c2bc810f056a0b9c03181cb00960d9c017404b820e1cdc2bc80cd01c21c8408782b505ce072c031828903421ac443380e5022a00be1d9804b0dfa25bc017404b820e1cdc06681a10d62182c0258187018a1cc208ac0e10e42043c55f81050e820ad41ba872703de0c3c516410f8e5227a408a836706de10ec3a0410b8e560cf408a836706b610ec394836f0e81038618d830d0dfa1c9c07081a10d4e22041ad872913361ce2070c30d0e4e041c39b857908ae246c085405b8056016c390872b021e1ca44f4811506ce0dbc1b487410e4e08c415980e10601045614481a10d62219c1d685e50bc222ac3a0896101690386159872b00b61c8414481a10d62182c08387370af207cc10680cd05ca072c4b5821c819b036406680e11366189a087c28903421ac430581070e6e15e415a835b13121a8424682e10dfa03840e589b30142012c0dd8731028e12d41e680dd82161c9a02dc1070e6e15e402d835b0e56041c39b8579042a1ca406e872703de0acc268820909b605d4271845709c201f206ec1070e6e115c2bc80dd01b2165c22640dd8b060da415681a10d4e220406e82f0820b16b42bb835b0209042e3a080190e71041605a81051235018e2f2857700c613da083c45f0e710416240895e812b192434485e681230e9c152812d13820252031c355012101460d4806309fa014207ec269005503ee15289da81ef0d2c01540f5839a285a049c093048d03c600a80f081e70f94583844881e3004c00589ba81d7036431340e58b5a0cca042c0850e05037e079874081bb1bf4075873881af0cc458380d909d60e7c2f18195098103560ac878e819f1bfc1af831712721a8431385011345030e01c8708817f0b7406140b788c61c5a03ac84500c301d438f80390e1201840618703017e0d5c383802b0e36077c05b86ff11fa191c34f87ef06620e0c46d80c6819715d404440c78662051c13540b780ea1c7c01c870900c2030c381802b0e36077c05f83570e0e08d422c86410c8e226434f87ef00721c2414d85a50662147c2a2852711b609ac08b83bf016e1c1205fc9ef017d030e4f7845480eb01842d48075017f06f405f40758a9607341cf854b039a0cd429d85d90a0601d438440bf93961c5203ac0390e3e01d442280be80eb11b42a585bb007201d438f40bf8a961c542d481cd009901d60e6846f01821c3a037c8bf0d521a2435886490a0e077c1a585e680c30d542a5403980de018403a83d9007101d603085e10afa1c6c2698507018e1672037c71b0dfe02fc354868900ea018201cc7ef0072211403740bf8bc229b4030401180221e0205dc0010f5902e62398158816f12b41bd85cc81470054005801307a5028614883d681331c5c23988228127242c0974091833e257a047c7950a261e22042c4690f2101d6285802a80b7) (q (ReplayFast.packedGroup 6 0x3741af8357067a003c00e81ef00d215bc5778844803b003c071846315d620bc3e080370eb1002629d80e101ba0d7c05a80cd028e003c2db85b90a7a01cc004801d050e178c065843f07ca101454e80a9015a02c403b89ff02da017c1e3840d0642011417b8308803b0024039853d01ba16e416180e106be02d40158357019a003c1da859500d60a1c06587e701be038c096801c801301cc06e85b90b6e03841af80b506ae03340a3800915020396422800e81c71e7c0074009822e028c02282f7054210fc064844d0ae602b42028009058903862dd80dc81bf14dc1fa40dd81ba01ce496800e803b01cc2ef879f06a226f416588550d521674231801c81bb003c30480d78aea27b2069c57514a227ea066c84b001d031e18e80190791022e0a3808a803b00743ac40c5808e0d4a060c2cf001d005e00b885a817b14c430f40bb80f602ba05cc13d06c901ae09e806a8033066c00c40b586c20062058c5bf07dd00c62e98030815f175401840a58bb200c204ec397006102661cc8030812b0e3c0184089871a00c2042c39d0061020e1c2803080fb0e2c018407b8a6600c2023c047006101e6118803080e3164c018406f8bc211fa033c3cb086d018e2bf83dc80c303dc374402f853a00ba02cc4f10045014e18981228047008c3e840518bda0582000c479074e0002027c30b0566040c0298302809703dc534402588da008e01580230eae1eb4028804b000600c421d80d507f20d2c2e783950f4d008e413802b009e000c0188047004a1e9c025882700561f9437385a9087603541fc843106ce14341a58531004600bc28987fe804b00ac41380030062164c00780d507f201bc0124051904e00ac027c00f00de0352026c59d0d620254354404b8bca003a024c4790071010655d800e807b0b0c13d807e806f1a444438082803b003c23187e2802f127c00c400f801e005c04c8060802f02c41aa8001001e01ec00e84d6801f00040588355001e01ec04b400f81620d542d5800108aa013403081bd06ae131400c843f0aea00ac04b885b0a6a013c19884eb052a038c1cf819703560ef41dc80c7015a0104174800f121a012c0428059137a191c34f805108d220ba000c037007a0214033804d0062005c01b803d0f020dd405883550f2a17842d58049037a0cf4000857d012e0cc4275817b0582018c010403d809a00c403385e1016216ac02481bd067a00ac21f8575002e0d5403880611122025c42d8535083e13ac0598113022205ec0ca89dd0b461d743a3803d01cd01c6026803100ce02c4024801700e211a43d440718b5606f419e810080cf02c42d58049037a0cf4015843f0aea005c1aa803700021f5c3c2879d03be0a9416586470d3e014428985150f961d2c19884eb00c60e7c42d82c10562078c18f82648093013401880490007026400140558f1201543ca401781620d540268031006e00042be85ab002e03fc0338575087e06f404b808910b614d419e833109d614dc1cf817b029612b4158848b06ca0a540d6807904a60cec1b383290bc20ebc01086610a0a2264585854480cf026400b40638a0a141c0fd4017809a02c40308071090e005c0db807c802f02c403884870562018401b804d06aa019c1988017058201f42ba889100c6216c29a83910212044c105841e80fb01f4018406780ce00c2038c04d006202c41aa839f0662019e04b807c806f00dc05c803701fe02c41aa85ab0aee16f419e846109ee00ac026803100ce0cc4275817b073e216c25682b105b20b6c0d6807904ca01c4194857d0bc22bc4330889914322a52033c0ff0fdd00de2bb80b106aa01340308037087e035c5214037809a019c018400181620d5401b804d006202c42d58001037a01f405885ab000206f404cc0ff08d20262000c09d01620d542d5800108c2150c05281ad02da0e7a052c0b106aa00042bb804d006203fc03380d910b5019e0018b2702b1000628d806701fe0b040ce802b04de09d4138800106c901f6001804980921f42000c33d01620d542d5804d0062000419d848b014900062b7855d0aca15c429782bb0a6a1504000800300fa1e14006879c80cf02c41aa804d00620184033816d014b150c1cf4067813a14c40d6835d0296178c05284730fa100063eb8001104d012e28280af00ce238c02540af8a0e143c3ae409b81361db2026c5a9015e02d402680c106aa12dc04dc0150016004c04d40b5839a02c600a800b002623c41ea845f0c6a1db2057c0b1039a02bc47840b18b52013429c846708de208a057c46710e1026e22f86b480e708d42c4878080e30bd40ff8757160e1d6423384690ea21bfc06c852a80b70d8c00c404b8ea2144c3ae403d807a144c3a883310a0e0e9c02580bb097215d4195839f0eb2105424380890c6603cc1e8846901de1bfa01ec5130ea2141c1d38747007a016c3a2834b04d217d4332804b0bc212e404d404b806222ac025403d86ce0dd41b48031007a1d22031c57506ca10a202dc5071436016c0ac8a170e8e15dc230849d087e006451a84f70b7a1d2c3a4833d0bc6166406c82d7060a1bfc0d7803080b7285c236844506aa28d43a5800107be00c2025c0f501690126018844500022c9a00bc38315c6005a01ac0d3003100c612a802b006a1e64018835101bd00c641e804b105600d43cc80490ec2074c01882a50596) (ReplayFast.packedGroup 5 0x125401f84df07c60f643368065087202cc0b18140802315fc28384d30bca0d3c0c288bf004208ec35386b10d52073c0f0825d111217e43448143028a00fc1e78163014e0142003c94301250006003800100e9001e02d88ab001e00942f28041001600ac1a78185000e00440698583017200d403c8047006e00ec1b38099004214c4043808b011d00d602d80110b061b3c0078025088a1794020800b00560d3c0c2847509a6141c45f8055004223a435386a900ba147c1b8837305060a34444868902c2110c338869d0a52072c0f0824309be07cc1f184ed082614b2003c5e5000e077c455804b00c217d42838665006e0d9c01c400b801e002c1be800f0016000405b400b801e002c1674017806e0214257400b801e00942ba8457006a22ac032801707d2216c0054017806a005c2114027804e1e82032c575092e1f240688450800f118c0038aea80b7016c17a800e80b7003c23c800f00820304015828903aa016c0c2834f0bca145423a846d0d9609f43318667094a186431c86890d06007c130836d07fa019c032808d092611f40a1405b80de22ac007807708ae016a03bc46d004501be060802b0512003c0208077069e1454037403780f200da03bc041018222ac00785e5004a15d422b82fd0e0627e401a801680df17940c2841d11d1014e07c8053026e0af4577402787e6009c0374073808e08542a2406f8412031202dc57700b616f201dc03b013a02ea034c4fd0935013e03e8071009d012614c8014808b01f403880ae806f011c057401d853e0f1a001c00f0092000c01b8abb0f3e0e9c03484630bc200743d4837501b6198c42a80fc803b118c3f486eb0afa17840038045003a1d62034c575006a005c20a404594ca0bd201cc339001d00de01b803908f2003a01bc00301b2178c208401d80de1ac200ac0950112021a009c00900f222ac02380af0062022403e801508aa12040094015803a00240238079115602bc04a84fd0112021c045807d0106003c01b845a8027002c0518013002a0284034810d042a084201bc57501ae1ef200ec009008e01e445580af00fa020c1af801d013615d43de401d801201e44558047015e025427e8089010e022c0188481090e003c520845a80130024304800e8013002406e835f06ae0cf40668147006e13f40458545010e0114039806b00fe07cc103801c80bf11b406a4045841e0f141c38256806f003c01b817702de1b744964037806e10fc0394037810216ac00480e101ba03340a3800f13fe01cc022803700be2112035c3ff0195017e2ca80cb08020ffc08e83bb0a89011643780e4806f16ac07089ff001203340a3807f03e6))) (q (ReplayFast.packedGroup 4 0x10c008400780020104002800f000e11d43a88789004e0d440064007801611d43a84005800e00040078041000a075418c88ab08aa0d7c027801512a2120401083c3078202940c984fe802b0d7c18c897f08da0a0c0ac83c1005a0052002c0050002001c0078a35142e127447f4021812a01a400a4007800200140038021003a003c3cf8023801e0d4457580fb008100860008005000e00743a28351008200343a3401d803a01ec4558044803b0c4c03e80710b2a00740298086800f00040028019004201c403e8313000d0086000800f016a004400bc0d300bd0046000800f0082024423684630052276c3ac4007878e13f414b8052800b0104000805d063a0014269829b0a3e0324101800703e6072c1e085070afe236c343888909de0fb41af805d1276233a005c019063a02d41e18049018d000600782cf00020044007846d0046025c07840018022003c0208001001600ac1a7818500b60c6c455802100f20854023803709ba00c405581790a6201cc2018057002e2172010c5e508ea141c2bf81650066009a008c00f0082002c015805b07ee22ac2368023002222ac28f8079008e00dc018802f02f2021c05e803d00d60fea008c5e5069e061426985070afe22fc11d88e900421a9c35886a903c20974142828d002222242fc86890922) (q (ReplayFast.packedGroup 3 0x33c03686a101d609b41e8844e80230004001800508da016442080c2801b0d7c002c005001d002e10f83f10516007c30040058f3e001400383510002177c02081df0afa013400080410a0e0022002c0050002000c3c280b5002e003a002c00f001600140008009000211e4061400b801e010400081df013d0016007800500020024003c00100060b3a002c005000e024400780410a0e00042be85df08da1674358864900522192003c019062602d430840058002000c0604001805600140098000800b003c4228001000a0c641af80210782006c1e14005800a003c0038b05042e0004005801d0045002e00080b5042e) (ReplayFast.packedGroup 2 0xac0078479000a11b4001800700220034000800b0011004605f8714801b0014236800d058e035406b804312a1002e00085df0082118c3ac850703aa07e457380630d4e1ac4444860b0552280c00588848007001423685770002000c10b80590b66004410b835f1272))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h44 h58 h60 h107 h118 h120 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4106 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1848,Z3359⟩,⟨(R u71 Z330 71),Z1177,(R u101 Z2304 101),Z3757⟩,⟨(R u44 Z550 44),Z1389,Z2645,(R Z3941 u86 86)⟩,⟨Z770,Z1581,(R u60 (R u57 Z3002 57) 60),Z4017⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z995 u28 28),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3488⟩,⟨Z386,(R Z1229 u86 86),(R u126 Z2365 126),Z3833⟩,⟨Z599,(R Z1444 u124 124),(R (R Z2697 u114 114) u124 124),Z3960⟩,⟨Z799,Z1603,(R u57 Z3116 57),Z4038⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1018,(R u121 Z2100 121),Z3563⟩,⟨Z462,(R u121 Z1279 121),(R Z2434 u107 107),Z3896⟩,⟨Z673,Z1502,(R u120 (R u118 Z2898 118) 120),Z3979⟩,⟨(R u65 Z847 65),(R Z1654 u128 128),Z3220,(R Z4057 u107 107)⟩⟩,⟨⟨Z189,(R Z1102 u54 54),(R u44 Z2228 44),Z3614⟩,⟨Z486,Z1336,(R (R Z2563 u54 54) u58 58),Z3916⟩,⟨(R u7 Z714 7),(R u126 Z1542 126),(R u121 Z2936 121),Z3998⟩,⟨Z883,Z1732,(R u60 Z3271 60),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1867,Z3386⟩,⟨Z334,Z1193,(R u101 Z2316 101),Z3776⟩,⟨Z573,Z1393,Z2650,Z3945⟩,⟨Z778,Z1585,(R u57 Z3012 57),Z4022⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4135,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1000,(R u37 (R u7 Z1974 7) 37),Z3506⟩,⟨(R u65 Z415 65),(R u57 Z1244 57),(R u126 Z2374 126),Z3859⟩,⟨(R Z621 u5 5),Z1469,Z2824,Z3964⟩,⟨Z803,Z1614,(R u126 (R u121 Z3132 121) 126),(R Z4042 u107 107)⟩⟩,⟨⟨Z141,Z1022,(R Z2164 u108 108),Z3570⟩,⟨Z472,Z1305,(R (R Z2484 u108 108) u128 128),Z3900⟩,⟨Z685,Z1508,(R u57 Z2920 57),Z3983⟩,⟨Z859,(R Z1658 u128 128),Z3235,Z4066⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u7 Z1139 7),(R u60 (R u44 Z2233 44) 60),Z3619⟩,⟨Z493,Z1340,Z2594,Z3922⟩,⟨(R u71 Z736 71),Z1554,(R u121 Z2940 121),(R Z4002 u86 86)⟩,⟨Z904,(R (R Z1761 u102 102) u114 114),Z3319,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4117 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,(R u37 Z1873 37),Z3424⟩,⟨(R u71 Z361 71),(R Z1205 u56 56),Z2329,Z3784⟩,⟨Z583,Z1425,Z2657,Z3949⟩,⟨Z788,Z1590,(R u121 Z3036 121),(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1005,(R u101 (R u71 Z2000 71) 101),Z3512⟩,⟨Z436,(R u57 Z1251 57),Z2394,Z3864⟩,⟨Z635,Z1494,(R u120 Z2839 120),Z3968⟩,⟨Z808,Z1630,(R u121 Z3144 121),Z4049⟩⟩,⟨⟨Z179,(R Z1046 u5 5),Z2168,Z3589⟩,⟨Z478,(R Z1313 u58 58),Z2488,Z3904⟩,⟨Z701,Z1517,(R u57 Z2927 57),Z3987⟩,⟨Z873,(R u101 (R u65 Z1692 65) 101),Z3257,Z4070⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1161 71),(R u44 Z2238 44),Z3635⟩,⟨Z512,(R Z1364 u28 28),Z2626,Z3926⟩,⟨(R u71 Z745 71),Z1558,(R u121 Z2944 121),(R Z4006 u86 86)⟩,⟨(R (R Z916 u86 86) u114 114),Z1787,Z3328,(R Z4092 u114 114)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4121 u114 114),Z35,Z35⟩,Z971,(R u37 Z1885 37),Z3452⟩,⟨(R u71 Z366 71),Z1225,(R u126 Z2358 126),Z3823⟩,⟨(R Z595 u108 108),Z1432,(R u120 Z2679 120),Z3953⟩,⟨Z795,Z1595,(R u60 (R u44 Z3060 44) 60),Z4033⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4152,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1009,(R Z2059 u102 102),Z3528⟩,⟨Z452,(R u121 Z1271 121),Z2412,Z3880⟩,⟨(R Z647 u69 69),Z1498,(R u120 (R u118 Z2886 118) 120),(R Z3972 u107 107)⟩,⟨(R u1 Z823 1),Z1635,(R u126 (R u118 Z3202 118) 126),Z4053⟩⟩,⟨⟨Z185,Z1077,Z2188,Z3598⟩,⟨Z482,Z1326,(R u57 Z2503 57),Z3910⟩,⟨Z705,Z1532,(R u121 Z2932 121),(R Z3991 u107 107)⟩,⟨Z879,Z1712,(R Z3261 u128 128),Z4074⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1169 71),(R u60 (R u44 Z2242 44) 60),Z3665⟩,⟨Z525,Z1381,Z2641,Z3937⟩,⟨(R u71 Z751 71),Z1563,(R u121 Z2982 121),(R Z4010 u86 86)⟩,⟨Z926,(R u44 Z1820 44),Z3339,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,Z1851,Z3382⟩,⟨(R u71 Z331 71),Z1182,(R u101 Z2307 101),Z3762⟩,⟨(R u44 Z553 44),Z1390,Z2646,Z3942⟩,⟨Z772,Z1582,(R u60 (R u57 Z3003 57) 60),Z4018⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4132 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z996 u28 28),(R u37 Z1912 37),Z3500⟩,⟨Z387,Z1235,(R u126 Z2367 126),Z3837⟩,⟨Z602,(R Z1445 u124 124),(R u37 Z2712 37),(R Z3961 u86 86)⟩,⟨Z800,Z1604,(R u57 Z3117 57),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1019,(R u121 Z2109 121),Z3564⟩,⟨Z467,(R u121 Z1280 121),Z2435,Z3897⟩,⟨Z676,Z1503,(R u120 (R u118 Z2901 118) 120),(R Z3980 u86 86)⟩,⟨(R u65 Z849 65),(R Z1655 u128 128),Z3232,Z4058⟩⟩,⟨⟨Z190,Z1129,(R u60 (R u44 Z2229 44) 60),Z3615⟩,⟨Z487,Z1337,(R Z2565 u58 58),Z3919⟩,⟨(R u7 Z719 7),(R u126 Z1545 126),(R u121 Z2937 121),(R Z3999 u86 86)⟩,⟨Z884,Z1734,Z3274,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R Z1868 u108 108),Z3388⟩,⟨(R u7 Z339 7),Z1194,(R u101 Z2317 101),Z3778⟩,⟨Z574,Z1421,Z2651,Z3946⟩,⟨Z780,Z1586,(R u57 Z3013 57),Z4023⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4139,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,(R u101 (R u71 Z1988 71) 101),Z3508⟩,⟨(R u65 Z418 65),(R u57 Z1245 57),(R Z2377 u102 102),Z3860⟩,⟨Z628,Z1470,(R Z2829 u56 56),Z3965⟩,⟨Z804,(R Z1627 u28 28),(R u126 (R u121 Z3137 121) 126),Z4043⟩⟩,⟨⟨Z161,Z1023,(R Z2165 u108 108),Z3572⟩,⟨Z473,(R (R Z1310 u28 28) u58 58),(R Z2485 u128 128),(R Z3901 u86 86)⟩,⟨Z690,Z1511,(R u57 Z2922 57),Z3984⟩,⟨Z864,(R u37 (R u1 Z1666 1) 37),Z3236,Z4067⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R u7 Z1145 7),(R u44 Z2234 44),Z3620⟩,⟨Z503,Z1341,Z2615,(R Z3923 u107 107)⟩,⟨(R u71 Z739 71),Z1555,(R u121 Z2941 121),(R Z4003 u86 86)⟩,⟨(R (R Z912 u86 86) u114 114),(R (R Z1763 u102 102) u114 114),Z3321,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,Z966,(R u37 Z1876 37),Z3425⟩,⟨(R u71 Z362 71),Z1213,Z2333,Z3786⟩,⟨Z584,Z1426,(R u60 Z2661 60),Z3950⟩,⟨Z790,Z1591,(R u121 Z3038 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4146 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1006,(R u120 Z2054 120),Z3515⟩,⟨Z440,(R u121 Z1265 121),Z2401,Z3866⟩,⟨Z637,Z1495,(R u120 Z2841 120),Z3969⟩,⟨Z811,(R Z1631 u28 28),(R u121 Z3150 121),Z4050⟩⟩,⟨⟨Z181,(R (R (R Z1072 u69 69) u86 86) u117 117),(R Z2169 u108 108),Z3591⟩,⟨Z479,(R (R Z1314 u28 28) u58 58),(R u57 Z2490 57),Z3906⟩,⟨Z702,(R Z1525 u62 62),(R (R u57 Z2929 57) u58 58),Z3988⟩,⟨Z875,(R u101 (R u65 Z1698 65) 101),(R Z3258 u128 128),(R Z4071 u107 107)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1163 71),(R u60 (R u44 Z2239 44) 60),Z3645⟩,⟨Z515,(R Z1366 u28 28),Z2632,(R Z3928 u114 114)⟩,⟨(R u71 Z746 71),Z1559,(R u121 Z2945 121),(R Z4007 u86 86)⟩,⟨Z917,(R Z1813 u107 107),Z3331,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4122,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z991 u28 28),(R u37 (R Z1888 u5 5) 37),Z3458⟩,⟨(R u71 Z367 71),(R u120 Z1226 120),Z2359,Z3824⟩,⟨(R Z596 u108 108),Z1434,(R u120 Z2680 120),(R Z3954 u114 114)⟩,⟨Z796,Z1597,(R u60 (R u44 Z3069 44) 60),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4153 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1011,(R u57 Z2067 57),Z3530⟩,⟨Z457,(R u121 Z1274 121),Z2418,Z3881⟩,⟨(R Z651 u69 69),Z1499,(R u120 (R u118 Z2888 118) 120),Z3973⟩,⟨(R u65 Z840 65),Z1643,(R u126 (R u118 Z3204 118) 126),Z4054⟩⟩,⟨⟨Z186,Z1087,(R u44 Z2224 44),Z3599⟩,⟨Z483,Z1331,(R u121 Z2529 121),Z3913⟩,⟨(R u7 Z707 7),(R u126 Z1533 126),(R u121 Z2933 121),Z3992⟩,⟨Z880,Z1726,(R Z3262 u128 128),Z4078⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1172 71),(R u60 (R u44 Z2243 44) 60),Z3750⟩,⟨(R Z541 u107 107),Z1384,Z2642,Z3938⟩,⟨Z758,Z1566,Z2999,(R (R Z4011 u86 86) u114 114)⟩,⟨Z938,Z1822,Z3341,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4108 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,Z948,(R Z1865 u108 108),Z3384⟩,⟨(R u71 Z332 71),Z1184,(R u101 Z2311 101),Z3763⟩,⟨(R u44 Z555 44),Z1391,Z2647,Z3943⟩,⟨Z774,Z1583,(R u57 Z3010 57),Z4019⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4133,(R u65 Z64 65),(R u65 Z64 65)⟩,Z997,(R u37 (R u7 Z1971 7) 37),Z3501⟩,⟨(R u1 Z389 1),(R u57 Z1239 57),Z2368,Z3854⟩,⟨Z605,(R Z1446 u124 124),(R u37 Z2716 37),Z3962⟩,⟨Z801,Z1605,(R u57 Z3118 57),Z4040⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1020,Z2117,Z3566⟩,⟨Z469,Z1282,Z2459,Z3898⟩,⟨Z678,Z1505,(R (R u120 Z2910 120) u128 128),Z3981⟩,⟨(R u65 Z854 65),(R Z1656 u128 128),Z3233,Z4060⟩⟩,⟨⟨Z261,(R u7 Z1132 7),(R u44 Z2230 44),Z3616⟩,⟨Z490,Z1338,(R (R Z2566 u54 54) u58 58),Z3920⟩,⟨(R u7 Z723 7),(R Z1547 u86 86),(R u121 Z2938 121),(R Z4000 u86 86)⟩,⟨Z887,Z1753,(R u60 Z3283 60),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R Z1869 u108 108),Z3390⟩,⟨(R u7 Z341 7),Z1196,(R u101 Z2322 101),Z3780⟩,⟨Z575,Z1422,(R u60 Z2655 60),Z3947⟩,⟨Z785,Z1588,(R u57 Z3014 57),Z4024⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4140 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1002,(R u101 (R u71 Z1997 71) 101),Z3509⟩,⟨(R u65 Z421 65),(R u57 Z1248 57),Z2382,Z3861⟩,⟨Z629,Z1473,(R Z2830 u56 56),Z3966⟩,⟨Z805,(R Z1628 u28 28),(R u126 (R u121 Z3138 121) 126),(R Z4044 u114 114)⟩⟩,⟨⟨Z163,Z1025,(R Z2166 u108 108),Z3574⟩,⟨Z476,(R (R Z1311 u28 28) u58 58),(R (R Z2486 u108 108) u128 128),(R Z3902 u86 86)⟩,⟨Z694,Z1512,(R u57 Z2923 57),Z3985⟩,⟨Z866,(R u37 (R u1 Z1672 1) 37),Z3237,Z4068⟩⟩,⟨⟨(R u7 Z306 7),(R u7 Z1148 7),(R u60 (R u44 Z2235 44) 60),Z3632⟩,⟨Z505,(R Z1362 u28 28),Z2616,(R Z3924 u107 107)⟩,⟨(R u71 Z740 71),Z1556,(R u121 Z2942 121),(R Z4004 u86 86)⟩,⟨(R (R Z913 u86 86) u114 114),Z1765,Z3322,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4119,(R u65 Z33 65),(R u65 Z33 65)⟩,Z969,(R u37 Z1879 37),Z3427⟩,⟨(R u71 Z364 71),(R u120 Z1215 120),Z2344,Z3820⟩,⟨Z593,Z1428,(R u60 Z2662 60),Z3951⟩,⟨Z791,Z1592,(R u121 Z3040 121),(R Z4028 u114 114)⟩⟩,⟨⟨⟨Z87,(R Z4147 u114 114),Z87,Z87⟩,Z1007,(R u120 Z2056 120),Z3519⟩,⟨Z446,(R u121 Z1268 121),Z2404,Z3868⟩,⟨Z644,Z1496,Z2850,Z3970⟩,⟨(R u1 Z814 1),(R Z1632 u28 28),(R u126 (R u118 Z3192 118) 126),Z4051⟩⟩,⟨⟨Z182,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u44 Z2177 44),Z3593⟩,⟨Z480,Z1319,(R u57 Z2493 57),Z3907⟩,⟨Z703,Z1529,(R u121 Z2930 121),Z3989⟩,⟨Z877,(R u101 (R u65 Z1703 65) 101),(R Z3259 u128 128),Z4072⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1165 71),(R u60 (R u44 Z2240 44) 60),Z3651⟩,⟨Z520,Z1373,Z2637,Z3929⟩,⟨(R u71 Z748 71),Z1560,(R u126 (R u121 Z2978 121) 126),(R Z4008 u86 86)⟩,⟨Z919,(R Z1817 u107 107),Z3333,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z992 u28 28),(R u101 Z1895 101),Z3469⟩,⟨(R u71 Z368 71),(R u120 Z1227 120),(R u126 Z2361 126),Z3825⟩,⟨(R Z597 u108 108),Z1437,Z2683,Z3955⟩,⟨Z797,Z1598,(R u60 (R (R Z3074 u28 28) u58 58) 60),Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4157 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1012,(R u57 Z2076 57),Z3548⟩,⟨Z459,(R u121 Z1276 121),(R Z2430 u107 107),Z3886⟩,⟨Z652,Z1500,(R u120 (R u118 Z2889 118) 120),(R Z3974 u114 114)⟩,⟨(R u65 Z843 65),Z1644,(R (R u126 Z3207 126) u128 128),Z4055⟩⟩,⟨⟨Z187,Z1088,(R u44 Z2225 44),Z3601⟩,⟨Z484,Z1334,(R (R Z2537 u114 114) u117 117),Z3914⟩,⟨(R u7 Z710 7),(R u126 Z1536 126),(R u121 Z2934 121),(R Z3993 u114 114)⟩,⟨Z881,Z1729,Z3263,Z4079⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1174 71),(R u37 Z2285 37),Z3754⟩,⟨(R Z545 u107 107),Z1387,Z2643,Z3939⟩,⟨Z761,Z1568,(R u60 (R u57 Z3000 57) 60),(R Z4012 u86 86)⟩,⟨Z940,(R u44 Z1833 44),Z3352,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4109,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,(R Z1866 u108 108),Z3385⟩,⟨(R u71 (R Z333 u69 69) 71),Z1187,(R u101 Z2313 101),Z3775⟩,⟨(R u44 Z559 44),Z1392,(R u60 Z2649 60),Z3944⟩,⟨Z777,Z1584,(R u57 Z3011 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4134 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,(R u37 (R u7 Z1973 7) 37),Z3505⟩,⟨(R u1 Z392 1),(R u57 Z1242 57),(R u126 Z2371 126),Z3858⟩,⟨Z609,Z1447,Z2806,Z3963⟩,⟨Z802,Z1606,(R u57 Z3124 57),Z4041⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1021,(R u44 Z2132 44),Z3568⟩,⟨Z470,Z1288,(R (R Z2482 u108 108) u128 128),Z3899⟩,⟨Z684,Z1506,(R u57 Z2919 57),Z3982⟩,⟨(R u65 Z856 65),(R Z1657 u128 128),Z3234,Z4064⟩⟩,⟨⟨Z284,(R u7 Z1135 7),(R u60 (R u44 Z2231 44) 60),Z3618⟩,⟨Z491,Z1339,(R (R Z2567 u54 54) u58 58),Z3921⟩,⟨(R u71 Z733 71),Z1553,(R u121 Z2939 121),(R Z4001 u86 86)⟩,⟨Z892,(R (R Z1759 u102 102) u114 114),Z3317,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4116 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R Z1870 u108 108),Z3412⟩,⟨(R u7 Z342 7),Z1199,Z2325,Z3783⟩,⟨Z577,Z1423,(R u60 Z2656 60),Z3948⟩,⟨Z787,Z1589,(R u57 Z3015 57),Z4025⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4141 u107 107) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1003,(R u101 (R u71 Z1999 71) 101),Z3510⟩,⟨(R u65 Z424 65),(R u57 Z1250 57),Z2388,Z3862⟩,⟨Z631,Z1475,(R u120 Z2837 120),Z3967⟩,⟨Z806,(R Z1629 u28 28),(R u121 Z3143 121),Z4045⟩⟩,⟨⟨Z178,Z1032,(R Z2167 u108 108),Z3579⟩,⟨Z477,(R (R Z1312 u28 28) u58 58),(R (R Z2487 u108 108) u128 128),Z3903⟩,⟨Z700,Z1514,(R u57 Z2925 57),Z3986⟩,⟨Z871,(R u37 (R u1 Z1678 1) 37),Z3255,Z4069⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1158 71),(R u60 (R u44 Z2237 44) 60),Z3633⟩,⟨Z509,(R Z1363 u28 28),Z2618,Z3925⟩,⟨(R u71 Z742 71),Z1557,(R u121 Z2943 121),(R Z4005 u86 86)⟩,⟨(R (R Z915 u86 86) u114 114),Z1773,Z3325,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4120 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z970,(R u37 Z1880 37),Z3445⟩,⟨(R u71 Z365 71),(R u120 Z1217 120),Z2356,Z3821⟩,⟨(R Z594 u108 108),Z1431,(R u60 Z2667 60),(R Z3952 u107 107)⟩,⟨Z794,Z1594,(R (R Z3050 u107 107) u124 124),Z4029⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,Z1008,(R u120 Z2057 120),Z3524⟩,⟨Z450,(R u121 Z1270 121),Z2411,Z3875⟩,⟨(R Z646 u69 69),Z1497,(R Z2858 u117 117),Z3971⟩,⟨(R u1 Z817 1),Z1634,(R u126 (R u118 Z3193 118) 126),Z4052⟩⟩,⟨⟨Z184,(R (R (R Z1074 u69 69) u86 86) u117 117),(R u44 Z2179 44),Z3596⟩,⟨Z481,Z1320,(R u57 Z2497 57),Z3908⟩,⟨Z704,(R u126 Z1530 126),(R u121 Z2931 121),Z3990⟩,⟨Z878,(R u101 (R u65 Z1704 65) 101),(R Z3260 u128 128),(R Z4073 u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1167 71),(R u44 Z2241 44),Z3663⟩,⟨Z522,Z1374,Z2639,Z3930⟩,⟨(R u71 Z749 71),Z1562,(R u126 (R u121 Z2979 121) 126),(R (R Z4009 u86 86) u107 107)⟩,⟨Z922,Z1818,Z3335,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z994 u28 28),(R u101 Z1898 101),Z3472⟩,⟨(R u71 Z369 71),(R u120 Z1228 120),Z2362,Z3830⟩,⟨(R Z598 u108 108),(R Z1443 u124 124),(R u120 Z2692 120),Z3959⟩,⟨Z798,Z1600,Z3105,Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4161,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1017,(R u121 Z2096 121),Z3550⟩,⟨Z460,(R u121 Z1277 121),(R Z2433 u107 107),Z3895⟩,⟨Z653,Z1501,(R u120 Z2892 120),Z3975⟩,⟨(R u65 Z845 65),Z1646,Z3211,Z4056⟩⟩,⟨⟨Z188,(R Z1098 u54 54),(R u60 (R u44 Z2226 44) 60),Z3613⟩,⟨Z485,Z1335,(R (R Z2562 u54 54) u58 58),Z3915⟩,⟨(R u7 Z713 7),(R u126 Z1539 126),(R u121 Z2935 121),Z3994⟩,⟨Z882,Z1731,(R u60 Z3270 60),Z4080⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1175 71),(R u37 Z2291 37),Z3756⟩,⟨Z546,Z1388,Z2644,Z3940⟩,⟨Z768,Z1580,(R u60 (R u57 Z3001 57) 60),(R Z4016 u86 86)⟩,⟨Z943,Z1845,Z3353,Z4105⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
