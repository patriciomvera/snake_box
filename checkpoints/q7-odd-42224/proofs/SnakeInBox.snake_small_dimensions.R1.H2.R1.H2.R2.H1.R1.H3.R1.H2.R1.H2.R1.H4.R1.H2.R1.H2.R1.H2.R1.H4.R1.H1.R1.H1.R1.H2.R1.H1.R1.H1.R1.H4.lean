import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (lf 88859811120685952352403462) (lf 15906480325) (lf 62129856897071)) (node (node (lf 630797) (lf 102265856147496) (lf 630797) (lf 630797)) (lf 16040468655) (lf 14430150809) (lf 141303956185273)) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9076626847213796245654) (lf 1008928926440472734) (lf 3440913)) (node (node (lf 8191210140627843104918) (lf 136355548954736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042054213) (lf 66528037642281) (lf 3342663))) (node (node (node (lf 872488965) (lf 11275395112) (lf 872488965) (lf 872488965)) (lf 10920940892388331929636) (lf 62128917192781) (lf 141303419363565)) (node (node (lf 1695903) (lf 12080144436) (lf 1695903) (lf 1695903)) (lf 925745) (lf 16711753881) (lf 139105067180221)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 34638576050203) (lf 13134568226422339960868) (lf 3391773)) (node (lf 123705863954585) (lf 56630687899719) (lf 132506789388457) (lf 3375445))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 14295916691) (lf 2056403)) (node (node (lf 1234000593027235859) (lf 109963377180726) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12282388643) (lf 16846119067) (lf 141304224751857)) (node (node (lf 6789122479188201341064) (lf 15436734566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 516151) (lf 61029942616135) (lf 3522857)) (node (lf 15235113123) (lf 14027399367) (lf 15906726115) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 3288686605) (lf 990909030104334484) (lf 13724936103171109584948)) (node (node (lf 3556974613) (lf 116560715481146) (lf 3556974613) (lf 3556974613)) (lf 846777897163571364) (lf 139103053766869) (lf 3350935)) (node (node (lf 1279072873453092876) (lf 126458199326806) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 175926021586976) (lf 66527500755045) (lf 3391803)) (node (lf 125906229469349) (lf 1794255) (lf 110016824881924623630630988) (lf 3375473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 663631) (lf 7449927727)) (node (node (lf 385041) (lf 11274936360) (lf 385041) (lf 385041)) (lf 12819226791) (lf 16711868617) (lf 16980599019)) (node (node (lf 30238650343447) (lf 15302418532) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 1585320401457250336) (lf 3211543)) (node (lf 2214846489) (lf 97926090784102505085681668) (lf 132506789404901) (lf 3457353))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331913224) (lf 53331750363153) (lf 141303419347121)) (node (node (lf 2214731785) (lf 13893009460) (lf 2214731785) (lf 2214731785)) (lf 7583703057) (lf 1117015867253129368) (lf 141304224522429)) (node (node (lf 7896026205551489900678) (lf 131954818023496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9224227824150620029098) (lf 130307497681061) (lf 3359007)) (node (lf 123156108083344) (lf 7896134315035445444742) (lf 136905372803273) (lf 3424599))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 8043744303020015894674) (lf 1728691)) (node (node (lf 14161191059) (lf 117659958689846) (lf 14161191059) (lf 14161191059)) (lf 6863008549520194945170) (lf 68725987057755) (lf 141304157634784)) (node (node (lf 6107389979) (lf 16644694136) (lf 6107389979) (lf 6107389979)) (lf 34638576148511) (lf 1612349146718330918) (lf 3457325)) (node (lf 29139809902627) (lf 13490495625) (lf 16040943787) (lf 3424613))) (node (node (node (lf 92918464454789) (lf 10201194520) (lf 92918464454789) (lf 92918464454789)) (lf 1351139265060618276) (lf 188022797295638) (lf 16577781975)) (node (node (lf 46732801155093) (lf 126456320278586) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 1008927827197329612) (lf 3482023)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (lf 175926021586976) (lf 62129454243913) (lf 3375425)) (node (lf 1026913085091496068) (lf 1925339) (lf 139104396091621) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 1712335) (lf 1080995317913600174)) (node (node (lf 9961593105864873607174) (lf 123156577386536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 16711950549) (lf 16846119099)) (node (node (lf 47832446984211) (lf 16107724912) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297241) (lf 15504023779) (lf 3375385)) (node (lf 6509830169) (lf 117111478853765) (lf 136905372803303) (lf 3195211))) (node (node (node (lf 10000343173) (lf 1597575) (lf 10000343173) (lf 10000343173)) (lf 128104447402149) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 11879456905) (lf 125356405981236) (lf 11879456905) (lf 11879456905)) (lf 131953275027624) (lf 1558297154291458074) (lf 1153060609606779068)) (node (node (lf 1261025489527685140) (lf 14228774996) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139100906021045) (lf 128108474179749) (lf 3260711)) (node (lf 2886000675) (lf 44535120453641) (lf 9150634525732254580904) (lf 3359067))) (node (node (node (lf 1122313) (lf 16107233392) (lf 1122313) (lf 1122313)) (lf 3959775267) (lf 14832804051) (lf 991317)) (node (node (lf 14161240211) (lf 131953610063926) (lf 14161240211) (lf 14161240211)) (lf 101716973740197) (lf 6510321749) (lf 3195139)) (node (node (lf 119857371898002) (lf 123159530176596) (lf 119857371898002) (lf 119857371898002)) (lf 4228309039) (lf 9076870068535266394310) (lf 3506485)) (node (lf 6778331173) (lf 745551) (lf 7584194667) (lf 3506535))) (node (node (node (lf 110512261243017) (lf 123155503644696) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 14430134423) (lf 2039929)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 170428463505430) (lf 6510338139) (lf 3383707)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 1614019) (lf 57731273269289) (lf 3506497)) (node (lf 56627600613411) (lf 6241787981) (lf 1080994218402152652) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 57727112241189) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 1695889) (lf 136350717116456) (lf 1695889) (lf 1695889)) (lf 401449) (lf 16711852185) (lf 141304224768237)) (node (node (lf 84023517546408279781031942) (lf 16913031292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614182553) (lf 15504007331) (lf 3490073)) (node (lf 2214797329) (lf 125908377182341) (lf 136904835915945) (lf 3342667))) (node (node (node (lf 11074183301) (lf 1105999) (lf 11074183301) (lf 11074183301)) (lf 128104984289445) (lf 8265082710607389065360) (lf 2023651)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 14832853147) (lf 25636487262)) (node (node (lf 10268893333) (lf 15034081376) (lf 10268893333) (lf 10268893333)) (lf 4228341815) (lf 1044961022799544484) (lf 3408169)) (node (lf 15235063971) (lf 12101532526851584983048) (lf 7449976939) (lf 3375457))) (node (node (node (lf 22541666164741) (lf 16912539772) (lf 22541666164741) (lf 22541666164741)) (lf 128654538793122) (lf 14832804037) (lf 1024053)) (node (node (lf 29138736029715) (lf 13087752250) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447589) (lf 8389369941) (lf 3285391)) (node (node (lf 6241296397) (lf 136353669906516) (lf 6241296397) (lf 6241296397)) (lf 105015844192430) (lf 9076870068535266164902) (lf 3473719)) (node (lf 99517145063587) (lf 1695949) (lf 7584194661) (lf 3211631))) (node (node (node (lf 139277) (lf 136349643374616) (lf 139277) (lf 139277)) (lf 7449468967) (lf 9076798001593970114710) (lf 141303956299961)) (node (node (lf 117110136316053) (lf 1695939) (lf 117110136316053) (lf 117110136316053)) (lf 135802505339063) (lf 6376087639) (lf 3244303)) (node (node (lf 12819095707) (lf 138553766936676) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 66527500738633) (lf 3227973)) (node (lf 56628540137507) (lf 14027432133) (lf 62129856929895) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 15906611405) (lf 7584210991)) (node (node (lf 9664831620) (lf 11274838056) (lf 9664831620) (lf 9664831620)) (lf 11745452199) (lf 15101255881) (lf 17249018041)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 9076653869361651826838) (lf 1004422578034032798) (lf 3457297)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 46734143692805) (lf 62129453998121) (lf 3375433))) (node (node (node (lf 1409359877) (lf 12080021511) (lf 1409359877) (lf 1409359877)) (lf 89464347790445215167578120) (lf 53331750395921) (lf 141303419363505)) (node (node (lf 1695919) (lf 13087703092) (lf 1695919) (lf 1695919)) (lf 3288670225) (lf 1117015867253227720) (lf 139105067049149)) (node (node (lf 118209782210711) (lf 123158724870216) (lf 118209782210711) (lf 118209782210711)) (lf 172627486793770) (lf 130307766132963) (lf 3440925)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 136904835899593) (lf 3391829))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 14698602707) (lf 2056371)) (node (node (lf 10134659219) (lf 12214460470) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 9224371956933029675162) (lf 141304224751841)) (node (node (lf 1269787) (lf 16107044943) (lf 1269787) (lf 1269787)) (lf 516143) (lf 61029942616103) (lf 3309867)) (node (lf 8338730055520019054755) (lf 13490512009) (lf 16846266603) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 10201096216) (lf 40134926016521) (lf 40134926016521)) (lf 2885984269) (lf 1761367) (lf 16712130791)) (node (node (lf 5704458261) (lf 117660227125306) (lf 5704458261) (lf 5704458261)) (lf 846777897163571348) (lf 139103322218709) (lf 3391749)) (node (node (lf 1279072873855746060) (lf 131955757547606) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 21475344432) (lf 57731273498697) (lf 3440955)) (node (lf 125905424130181) (lf 1925327) (lf 132507057873125) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 647239) (lf 110620845065368920025317422)) (node (node (lf 647185) (lf 13892911144) (lf 647185) (lf 647185)) (lf 16040452263) (lf 14430052505) (lf 16980599003)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 1585320401323032608) (lf 3227927)) (node (lf 53328528793625) (lf 97926681079912863791333380) (lf 136904835916005) (lf 3490121))) (node (node (node (lf 2483200005) (lf 12482723847) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 62127843385361) (lf 9445818464107210014928)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (lf 132503030849705) (lf 1117015867118911640) (lf 139104127525053)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 125909316706469) (lf 3522847)) (node (lf 1335331) (lf 8486430125394151096454) (lf 136905372803241) (lf 3473751))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 1744981) (lf 1126035161941164210)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 6510321755) (lf 141304157569248)) (node (node (lf 10404369013426501148690) (lf 16912449615) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341815) (lf 1612345848116068390) (lf 3375413)) (node (lf 3557072931) (lf 8560226109437932765320) (lf 15772442795) (lf 3359079))) (node (node (node (lf 92919001325701) (lf 13892780056) (lf 92919001325701) (lf 92919001325701)) (lf 1351139265060618252) (lf 188022327394326) (lf 16577781943)) (node (node (lf 5704425477) (lf 131953878499386) (lf 5704425477) (lf 5704425477)) (lf 1499191) (lf 1135030266232520908) (lf 3514795)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 21475229728) (lf 62129454243881) (lf 3408193)) (node (lf 1026919682161262724) (lf 1053962173398220994) (lf 132507057823949) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1695943) (lf 1076488969238724782)) (node (node (lf 1187975) (lf 125355600674856) (lf 1187975) (lf 1187975)) (lf 401455) (lf 15101239449) (lf 2072701)) (node (node (lf 47832447049751) (lf 16643981379) (lf 47832447049751) (lf 47832447049751)) (lf 101716973658265) (lf 15772459235) (lf 3408153)) (node (lf 270353) (lf 125907571875973) (lf 132506789404873) (lf 3244363))) (node (node (node (lf 11074084997) (lf 13422362631) (lf 11074084997) (lf 11074084997)) (lf 101716705222823) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (lf 131953275027600) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 1261021641035644936) (lf 14362001487) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685099188) (lf 130307497435301) (lf 3309863)) (node (lf 11208532131) (lf 44535120437257) (lf 9150666052579047833768) (lf 3211615))) (node (node (node (lf 13745036271621) (lf 16643981319) (lf 13745036271621) (lf 13745036271621)) (lf 7181131819) (lf 14295916741) (lf 991285)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 6510321741) (lf 3219847)) (node (node (lf 2214813717) (lf 125358553464916) (lf 2214813717) (lf 2214813717)) (lf 4228309023) (lf 9076870068535266394278) (lf 3522869)) (node (lf 55528894308389) (lf 876623) (lf 8389501035) (lf 3539303))) (node (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 14967038151) (lf 25233924200)) (node (node (lf 117110136283283) (lf 13423370312) (lf 117110136283283) (lf 117110136283283)) (lf 170427993604118) (lf 6510338135) (lf 3326217)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 1630403) (lf 66528037642341) (lf 3522881)) (node (lf 30239724216359) (lf 7315529805) (lf 1135039063399416012) (lf 3375481)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 53331750395977) (lf 13577312605488510992432)) (node (node (lf 1302663) (lf 138549740404776) (lf 1302663) (lf 1302663)) (lf 3288670225) (lf 16711950537) (lf 141304224768221)) (node (node (lf 100615582834835) (lf 13422420040) (lf 100615582834835) (lf 100615582834835)) (lf 833265998702641304) (lf 15772442787) (lf 3522841)) (node (lf 53328528744465) (lf 7822338331541218279556) (lf 128108608430249) (lf 3178833))) (node (node (node (lf 13221666949) (lf 1695879) (lf 13221666949) (lf 13221666949)) (lf 101716168319113) (lf 8855446076609906966672) (lf 2023635)) (node (node (lf 1543675923) (lf 102266795671606) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 14967070931) (lf 25636487230)) (node (node (lf 10268893321) (lf 15301640271) (lf 10268893321) (lf 10268893321)) (lf 4228341791) (lf 1062975421309026468) (lf 3424553)) (node (lf 11476983971) (lf 12101532530700077023240) (lf 7315742763) (lf 3408225))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 128655344124075) (lf 14832803989) (lf 827477)) (node (node (lf 46730922074131) (lf 109963645616186) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447573) (lf 8389369933) (lf 3293443)) (node (node (lf 1279039888104259596) (lf 138552693194836) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 105015844192414) (lf 9076870067985174806694) (lf 3506487)) (node (lf 125905424130211) (lf 1679555) (lf 8389533805) (lf 3244399))) (node (node (node (lf 5167521805) (lf 138548666662936) (lf 5167521805) (lf 5167521805)) (lf 11879702699) (lf 15101255893) (lf 16712130793)) (node (node (lf 117110136283269) (lf 14227767363) (lf 117110136283269) (lf 117110136283269)) (lf 7010591510958326464662) (lf 6376054815) (lf 3260687)) (node (node (lf 14966579355) (lf 131956831289446) (lf 14966579355) (lf 14966579355)) (lf 46734412161093) (lf 66527500738601) (lf 3211591)) (node (lf 56628540203047) (lf 14832771277) (lf 7584211051) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (lf 127004935774371) (lf 8707854109071898083468) (lf 7449960551)) (node (node (lf 13691363460) (lf 13087604776) (lf 13691363460) (lf 13691363460)) (lf 12819226795) (lf 16711950551) (lf 16712016057)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 9076653868811560468630) (lf 1843297) (lf 3490065)) (node (node (lf 2214846489) (lf 138555109113976) (lf 2214846489) (lf 2214846489)) (lf 55530236715013) (lf 66527500509225) (lf 3408201))) (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (lf 10920940888539839889416) (lf 62127843418129) (lf 141303419347177)) (node (node (lf 927837191354318982) (lf 109963242962996) (lf 927837191354318982) (lf 927837191354318982)) (lf 7583703081) (lf 1008923978503880856) (lf 141304224653533)) (node (node (lf 6715326495144419672198) (lf 125357748158536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 172627486793754) (lf 128108474425509) (lf 3473693)) (node (lf 88521290481808) (lf 98531217821735768159698950) (lf 136904835899561) (lf 3424597))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 14430134419) (lf 1859795)) (node (node (lf 10403094675) (lf 13893025846) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 1810525) (lf 141304224686305)) (node (node (lf 3959676955) (lf 16107823216) (lf 3959676955) (lf 3959676955)) (lf 516127) (lf 61029808136231) (lf 3391789)) (node (lf 1351717) (lf 14027399365) (lf 15906726059) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (lf 3288637453) (lf 52232641372183) (lf 16712130775)) (node (node (lf 29138736029701) (lf 123157785346106) (lf 29138736029701) (lf 29138736029701)) (lf 828761849185206420) (lf 139103322218701) (lf 3416479)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 21475344416) (lf 57731273498665) (lf 3522875)) (node (lf 125906229436549) (lf 1794243) (lf 139104396091627) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 778319) (lf 132507192090855)) (node (node (lf 647199) (lf 116559507521576) (lf 647199) (lf 647199)) (lf 16040583343) (lf 16711868569) (lf 16980598971)) (node (node (lf 47832447000599) (lf 15436636262) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 17248821469) (lf 3277079)) (node (lf 6509830175) (lf 125907840344261) (lf 128108608659657) (lf 3539273))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 101716168335525) (lf 62128917192721) (lf 9445818464107210014896)) (node (node (lf 5435957257) (lf 117659824472116) (lf 5435957257) (lf 5435957257)) (lf 132503030800529) (lf 1794139) (lf 1153060609606910172)) (node (node (lf 10330320810210796666888) (lf 138551887888456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224218816401005428890) (lf 130307766132933) (lf 3211559)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 132506789159081) (lf 3490135))) (node (node (node (lf 1368199) (lf 15435874311) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 51132995510293) (lf 1024121)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (lf 169328347742228) (lf 6241869909) (lf 141303889133792)) (node (node (lf 102815008776339) (lf 16913129596) (lf 102815008776339) (lf 102815008776339)) (lf 4228341807) (lf 13208364209916567142438) (lf 3391797)) (node (lf 3557105701) (lf 647245) (lf 9224444023324234498218) (lf 3424615))) (node (node (node (lf 110512261111941) (lf 116558433779736) (lf 110512261111941) (lf 110512261111941)) (lf 1351139265060569100) (lf 1540282755446259734) (lf 16577650871)) (node (node (lf 5704687637) (lf 136351925076026) (lf 5704687637) (lf 5704687637)) (lf 34638307581975) (lf 1826911) (lf 3522821)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 565315) (lf 66527500755017) (lf 3440961)) (node (lf 1368103) (lf 1679437) (lf 139104396091597) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1827023) (lf 1974385)) (node (node (lf 1302673) (lf 126455112319016) (lf 1302673) (lf 1302673)) (lf 3288719401) (lf 16711852233) (lf 8389501021)) (node (node (lf 84022336846697872777953286) (lf 16644595832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614280873) (lf 15369789603) (lf 3424537)) (node (lf 6509830161) (lf 125908377247941) (lf 132506789404841) (lf 3260747))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 128104984289447) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 14027202705) (lf 131953475846196) (lf 14027202705) (lf 14027202705)) (lf 131953274978448) (lf 14832853203) (lf 1153060608667254972)) (node (node (lf 1261025489527685128) (lf 14362992726) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16912982202) (lf 1062977070778040516) (lf 3326247)) (node (lf 11476967587) (lf 57729796874249) (lf 9150666052578913616040) (lf 3293535))) (node (node (node (lf 22541129293829) (lf 16644104312) (lf 22541129293829) (lf 22541129293829)) (lf 10994736881380318601250) (lf 14295916693) (lf 1024101)) (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 8389402717) (lf 3227907)) (node (node (lf 1812111373) (lf 126458065109076) (lf 1812111373) (lf 1812111373)) (lf 105015911309487) (lf 8781695141208057757862) (lf 3359031)) (node (lf 3557072901) (lf 876635) (lf 68727060930661) (lf 3211625))) (node (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154468903) (lf 14430036119) (lf 141303956300009)) (node (node (lf 99516071190661) (lf 1695811) (lf 99516071190661) (lf 99516071190661)) (lf 1396149973036613654) (lf 53332690001951) (lf 3162383)) (node (node (lf 12819112095) (lf 131956697071716) (lf 12819112095) (lf 12819112095)) (lf 1728707) (lf 62129454227529) (lf 3547567)) (node (lf 56628003282983) (lf 5167947789) (lf 1135037413930598604) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128487) (lf 62127843418185) (lf 13577312605488242360368)) (node (node (lf 1433735) (lf 100067638165556) (lf 1433735) (lf 1433735)) (lf 7583703081) (lf 15101141145) (lf 141304224768189)) (node (node (lf 100615985504407) (lf 13893173320) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424628641944) (lf 8634112179769926238370) (lf 3195163)) (node (lf 6509830169) (lf 8412634141899923931268) (lf 136905372803301) (lf 3211601))) (node (node (node (lf 13221798021) (lf 14227767303) (lf 13221798021) (lf 13221798021)) (lf 128105521160357) (lf 14430150867) (lf 2023603)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 14967070875) (lf 25636356158)) (node (node (lf 10805780629) (lf 15302516836) (lf 10805780629) (lf 10805780629)) (lf 516155) (lf 1062977070777794724) (lf 3457321)) (node (lf 12013854883) (lf 12101532530700077006856) (lf 7449960491) (lf 3440993))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 128655344099490) (lf 14295802005) (lf 827445)) (node (node (lf 5704425491) (lf 12482895930) (lf 5704425491) (lf 5704425491)) (lf 101716973625493) (lf 123709890978005) (lf 3318163)) (node (node (lf 1279072873855795220) (lf 123159664394326) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 105015844126878) (lf 1908841) (lf 3522871)) (node (lf 125906229436579) (lf 1794253) (lf 7584194637) (lf 3285391))) (node (node (node (lf 5167521805) (lf 98967321215016) (lf 5167521805) (lf 5167521805)) (lf 11879702695) (lf 14430150857) (lf 16712130745)) (node (node (lf 810731505810817156) (lf 14228676692) (lf 810731505810817156) (lf 810731505810817156)) (lf 9076653869361651925158) (lf 105784551419033653416149022) (lf 3293455)) (node (node (lf 12819095703) (lf 136354877866086) (lf 12819095703) (lf 12819095703)) (lf 55530505183301) (lf 57731139051561) (lf 3227975)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 62129856929839) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (lf 100617059377319) (lf 1695823) (lf 7449960495)) (node (node (lf 253969) (lf 109962437656616) (lf 253969) (lf 253969)) (lf 16040452267) (lf 15101255833) (lf 1153058410315186360)) (node (node (lf 47830433718291) (lf 15301640259) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974313) (lf 1585320401457348640) (lf 3424531)) (node (lf 270367) (lf 46734412128261) (lf 108807751488355205487820872) (lf 3424585))) (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929608) (lf 62128917192777) (lf 132507057856689)) (node (node (lf 1187857) (lf 12080242740) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 1117015867253227672) (lf 141304224653501)) (node (node (lf 7895918115861830975622) (lf 126457259802696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559979) (lf 130307497681093) (lf 3522845)) (node (lf 123156108132504) (lf 127008023060679) (lf 128108474212521) (lf 3359063))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 14698569875) (lf 1859763)) (node (node (lf 12013707411) (lf 116560447045686) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 53332555817045) (lf 141303956250849)) (node (node (lf 3959644179) (lf 16643981391) (lf 3959644179) (lf 3959644179)) (lf 34638576148527) (lf 1612349146718330950) (lf 3440941)) (node (lf 2751766563) (lf 15638012101) (lf 16846282987) (lf 3391845))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1351106279309082636) (lf 188022797295686) (lf 16712130743)) (node (node (lf 46730922074117) (lf 125356808634426) (lf 46730922074117) (lf 46730922074117)) (lf 846776247694688404) (lf 139103053717709) (lf 3449251)) (node (node (lf 2214846491) (lf 138552827412566) (lf 2214846491) (lf 2214846491)) (lf 175926021586976) (lf 66528037642343) (lf 3350935)) (node (lf 810740302977712260) (lf 1925315) (lf 139104127639781) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 909391) (lf 132507192058031)) (node (node (lf 647215) (lf 117659019165736) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 15101239497) (lf 16846250171)) (node (node (lf 30238650327059) (lf 16107044931) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297257) (lf 9445746397716005126304) (lf 3326231)) (node (lf 270361) (lf 125908377215173) (lf 128108608659625) (lf 3162443))) (node (node (node (lf 78582687194285503361908741) (lf 1105987) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 92919941079177) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 82209907429036952849055752) (lf 123157382692916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318457376912) (lf 6241869851) (lf 1153060609606910140)) (node (node (lf 10330320810210796666888) (lf 14227767375) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227823600260169882) (lf 130307766132901) (lf 3227943)) (node (lf 2885984291) (lf 1646665) (lf 136904835670185) (lf 3539287))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (lf 3959808043) (lf 1531274456545656852) (lf 991333)) (node (node (lf 12013756563) (lf 126456051843126) (lf 12013756563) (lf 12013756563)) (lf 103916265447603) (lf 53332555767885) (lf 3187075)) (node (node (lf 120409073868947) (lf 117661971955796) (lf 120409073868947) (lf 120409073868947)) (lf 4228341791) (lf 131407143526599) (lf 3424565)) (node (lf 2751766533) (lf 876621) (lf 1941613) (lf 3457383))) (node (node (node (lf 110512261177481) (lf 117657945423896) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 14430134471) (lf 1117028512710705334)) (node (node (lf 99516071190675) (lf 138550948364346) (lf 99516071190675) (lf 99516071190675)) (lf 170428463505446) (lf 53332690034775) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 136354475212896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 581699) (lf 66527500754985) (lf 3473729)) (node (lf 30239321546787) (lf 5436448837) (lf 139104127590605) (lf 3178869)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 1958095) (lf 62129856716849)) (node (node (lf 1433745) (lf 131952670539816) (lf 1433745) (lf 1433745)) (lf 7583703087) (lf 14295834777) (lf 208915598770268)) (node (node (lf 84023517438318590189256710) (lf 16912449603) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614280857) (lf 15772475619) (lf 3473689)) (node (lf 794657) (lf 117111747289221) (lf 136904835915977) (lf 3293515))) (node (node (node (lf 10000375941) (lf 1695751) (lf 10000375941) (lf 10000375941)) (lf 101716705222821) (lf 132505178546321) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 16846135515) (lf 7449862207)) (node (node (lf 1261025489527668744) (lf 15033172047) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1564735) (lf 1062977070778040484) (lf 3375401)) (node (lf 12013838499) (lf 12101532530700077023300) (lf 1925227) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 16912449543) (lf 40133315338245) (lf 40133315338245)) (lf 129205167022243) (lf 121510330785989) (lf 1024085)) (node (node (lf 1677893651) (lf 12482797626) (lf 1677893651) (lf 1677893651)) (lf 99517816152213) (lf 6241820749) (lf 3252619)) (node (node (lf 6241345557) (lf 131955623329876) (lf 6241345557) (lf 6241345557)) (lf 105015911309471) (lf 9076843046387410583718) (lf 3424567)) (node (lf 6778429477) (lf 12175328519692063703106) (lf 62129722662989) (lf 3178861))) (node (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 16577650839) (lf 17249018103)) (node (node (lf 117108257235077) (lf 1597519) (lf 117108257235077) (lf 117108257235077)) (lf 101717107957927) (lf 6510338079) (lf 3211535)) (node (node (lf 10671579287) (lf 136354743648356) (lf 10671579287) (lf 10671579287)) (lf 1859779) (lf 62129454227497) (lf 3178821)) (node (lf 56628540153895) (lf 7315628109) (lf 1957999) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 11274616839) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 44535388905489) (lf 13577312604388730732592)) (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (lf 401425) (lf 16711950489) (lf 139105067180253)) (node (node (lf 118209782161559) (lf 116561655005256) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 1876069) (lf 3277083)) (node (lf 6509830161) (lf 1630279) (lf 132506789388489) (lf 3342673))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (lf 128105521225897) (lf 14698586323) (lf 2056419)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 12550856883) (lf 14698569883) (lf 210014103650366)) (node (node (lf 12416458905) (lf 15435874383) (lf 12416458905) (lf 12416458905)) (lf 4228309023) (lf 1892455) (lf 3506473)) (node (lf 15235080355) (lf 13490512069) (lf 16040960235) (lf 3473761))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 3288686629) (lf 121510330671253) (lf 696373)) (node (node (lf 1677893637) (lf 13893058618) (lf 1677893637) (lf 1677893637)) (lf 103915996881045) (lf 139103322218715) (lf 3326211)) (node (node (lf 1279072873855795212) (lf 125358687682646) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 105015575691422) (lf 62129454243941) (lf 3359035)) (node (lf 99517145063557) (lf 1925325) (lf 8389501005) (lf 3342703))) (node (node (node (lf 106501) (lf 100066832859176) (lf 106501) (lf 106501)) (lf 12819243183) (lf 16711868629) (lf 17249018089)) (node (node (lf 954846693886673028) (lf 14362001475) (lf 954846693886673028) (lf 954846693886673028)) (lf 9076653869361651925142) (lf 1008928926708908190) (lf 3326223)) (node (node (lf 14966841503) (lf 138553901154406) (lf 14966841503) (lf 14966841503)) (lf 42336097181701) (lf 66528037642313) (lf 3260743)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 7584211047) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc4518c76906c928be1a0875505e211fc4ffc10d124114764ff89250c9e24ac3618923033a1b04494865b123e197445282d10a3a0a841b387690de2203435e84f308fe2482516c2e105c603cc4ce4a2b83da082449385ff0a921aec50dc7cd0ff2204a28ec2b711e60cdc19e82fd11b60824101868d06620ca432585cb0a3927fe492864f12561b0c491819d0d8224a444382a513fe0daa500c039003927fe492864f12561b0c491865b123e197445282d10ed21bc43d3880d08fe248427986bd08d20cdc1a08103118214a615b82fe85a71a3432542d185a2249432789fe85a3280445282d3143624ac16886390a520c4c0f088670a6e15742d0892914530a8450fc18f141b28941b5452985a218e4479891d1402229450d892b0ca2247c50682d30a5223044438a1f0d660cc416c88db0a6e0a6419c855d144f0d8c512c9b70ce528863fc87f6943f221c168863d143624ac328891f0a52230450088a5098a1aa4271831d01f20b9c0e28923032e0a641b5876d0ee21b9c375873b0f82287c49381f70ade088250fc9230cd2283c49042d191e6247450088a5143624ac328891f141a0b4c29488c1106a287c1898887144a1acc4d78a210a260b4450284410c95289641a88f306620b3c16c88db05320ce41b187690de21d543af82ef064607b40fb824d124e144429d864b03860e64220801c943f28044528a1b12560b4c29488c110ce287c49486c512460c740ce83410b42078429b8511124e0d94511c7690eda1bc43738755101a1fdc17786bb0a8619ca510c9af0a2614ec1cc8457142e192a50cca190a75287e4338a1b0a52230418e83410542063c1b087690de21d5440682ef0d7607b42fb85ff124e2876288858f0aa5286e29488c11402229436086c30d0219e418b8315143624a2169c5291182280445285e912520b4c48f865112561b0c3408679062e0c5450dc92310ce221c50ac341033a27e6150836913c627da169c91d11e617bc2f383eb0d4e1a9450088a5106a10fc16989f901e6118429982e693f323cc41a8a01114a1a9448e85ef0bce0fac21f82d30d0617a449486a70a52281417380f9142a27e2169c2d3057a0aec2308a198732007250bc2bd05760072092c1770196049250ac47b0d9927e643388c112420434150834105e227e43aa4a1389e6280e37887a708d114a650088a506160c1c49588870a5219ac493856f0ce61fdc37387e51406173c2f48929054a28462ff861a94072804452830910ce0c2c4958651123e23cc48e8a0d0a5219b44908307110e19ac493856f0ce61fdc37387bd1422280c2d986c50951284626284e312460674507c4f30a0d283631f86410d121a2c34c869b07d60e5429d82dd08c114a6294855d14022294185892b060e221c1848867141719cc3fb86e70eda282614c8a07831e0daa502c1dd03ca0072294ca01114a0c2c4958651123e0adc48e88f313d614a450189af0a2614d422b864a94070c2c4958307110e0c2443386b305b214dc14c818f0a220dac493876d0ade279e37387f70ce514a6328891f056e20d447985e713ce1a9c28a852905ce03cc07d801c9403194c4ffc683125527f6372874d059927ee377881893d718fc344868b13d527e6378876906c527de3aa880d05de1aec0f681f70bee249c288855293bf14e429b86a705c20ba415e82bb13bd27d62ae8835123a23cc32a865d0cb624b4452891f0d821b0c49489230aee157c4438927062a126423f886712420ea427984c1118227ce1a0810d0d7a0bc44f8c8130eaf1fe43ab44c1856e082417e85570ab2145c146861085ef190c31f82f7106a23cc260891f0cae197c49688a50d821a74361868d0d320c2c49482e31246236c29b853501aa00e419e81e103ba0de400e888701de0a94433819d135b13441b089ad089d130631f82f7106a247447984c10aa211fc1d449eb8d3227ac1f544c18c8624742fb85c709821a64310892d0c221964146828b114a0c2c17e44c18c86190431f8835123a23cc29b8535007a0e541f584c10d1624b432c88a503ba007423f849108ba248449180d309e6040c35c89ef88d227b640989e98ff21ea217bc835123a23cc343830b114a196432e865f125a249448f851108fe0ea42ab855105160bdc4f4864b0d121a2c30883eb0bd227ae1ca853493d310fc22985350b7e17bc1f549e7923a23cc3268653125a22942f782b707d6279621f864a93c7203c3b447538dde1d4a4f0c74d10121c4a4efc03b0039068e0d180a48dff1e04370c0910dc21bfa4eec4d50a0d276e0ce836493b316ac4e649d790121daa4eac76b13a7202440349d18672236a4e7c30b0d0d273618a86869397203c3e549c98532271e0fb8361138b0bbc4e1c7691383203c3aa49bf801a005c0f449bd837214724ddc5ab0d0d26e61b289b78fee26d63fc876c9367058c0ae807f028e051436bc00901221b4440186f68dab002436b86d493631bbc3b949af89c2139c1f549ad8ed626ae40487a29353137c27283ea934f035417349a580120f5c36a87f10f25268e27186ac93431b9c3a7499f90121d324cec1d903be00724cdc595041209224ccc1b504b20f9e1f3801c932f07dc2a44995821a11aa4c9c1fb0c0215224c8c42109a6142a4c7c4cb09de141a4c6c8ed1302262e19c898985420d8a4c3c2e105c603bc07a81d90039) (ReplayFast.packedGroup 6 0xc5c433829913f2124449149f9833a27361b587690de228ba17bc2f7125a2734271892313f2295c51e49f985ee24b44e6851d098a03cc2208a5d0662236c15e82e5038a005c00682d1123623c441989f9124a07a44ec89290542176419e83670ed21dac37886e50ebe1c843a28325064609b4128824f02aa01e44d949cd81e6110417b892d0a3a297419888db057a0b9400b800d05a223cc2308491093211fc49188671242297c1ce81e908021ab431b89cd13b21574494833d09e628aa52fc46113f214cc31b86ac94bb063c51e49f98d0e14c429284610d46192a4eac6630b161a1a17bc2bd01e60b942208655124a0784443829913aa198c17b892693ab0a6432a892505a21a1c24c85310b3a124443384611252248c26285db033a185e34b89d506d50bde33388c103ee2712168c2d1125a193432a865912562494452861703c2221c17b86630cce249c46081f713ef0a644e2c341138a0d8a17bc2d1125a19344958655124a195c48f86170cb222944798835140a03cc220867f057a0784443849905ee219c325852b08c21314286847f124624842798299033a0dac283880d8ee21f063e187c085ef0b444968657123e1934495849905ee219a2a0c8090f750bde168892d0cae247c326892b0922248c23f892109e619644528655124a185c0f08887038a0a640ce89f306d623043b4876d05ee1bc437389270f4e203439d84670d7215042a282208c2f0b444968659114a19344958655124a185c18588c1062a221c18b88670cf21a041a089f70de21da41b18365054a067449486c71245185e479883505a224b4326892b0caa249432b891f0cb2229430b82e501e603ec00e851513f2293622e85389493063c1a0836494870d0435d49f985a224b432a892511e6195c48f8659114a20d4326892b0c2e0b9407c88670b4a16744438929054a063c1b5876f0dd21f9c2ed82d1125a19344958655124a1674494858b124e157450849eb8ede277e37487e7142126e630d86b90ec328ec3f046178c8e0af415d801d073219fc29c451d857a03cc171447785420daa168c617114a1474168883511e627e44958651123e26e423b89df14ba191c35382e088ef11dc49489f912560b4428e8617114a2934524447791e6247428e89f91256194448f89b913d61d8443382d10c2e229452688350d8a17a4491819d14ba07845028887057a03cc220829905c60da4354876908c21bc429584a90ebe192c23b8a4294bb277c29e86470a2a0e6417280f3003926e63b0886713f224ac168851d0c2e2294526855d14ba24a43628923033a26e43394a5d8ec2219c0c782d10a3a185c4528a4d14be163c52e4a619466203252fc9f912561574168851d0c2e2294526888714a70a94512836893f30b4428e8617114a29343b088670d821b0c4fc8929124606745294a4d93a229324fcc76110ce1b0c4918a57033a1b044948617114a1474168883511e6298446089f9110e07844ef864714bd27e61a089f894c31d8443386c31246295c36089290c2e229428e82d1106a23cc15b8a4d14be07845028887054a0d8c3b486f1101a1aec35e85ff09e6249c4908511088a0bdc3254a5f85a2147430b88a5149a1d8443386c3124606743608929106a23cc4ef851114bb249c52dc2a114a317fc5284a5993c61aea526c83511e60cdc19e88db0d1a0cc417182e10656031450246178ec2219c168865312561b043618929124629341a0833d0c2e230415f88da94af199433389211182295627989f294a7162c2d28927110e17fc1528a518d76293e1b489e393c62032526c76110ce194c49586c31246067432f891f08fe2484525c36513f713cc3b9c77313f61af230bc19d0cbe247c329892b066e0d04460866705fe040c23f892109e611a43d387a90de21b9c3b487b91026142435c861706d51d863b088a50ca6197c520c92b0932247a3e6c7f90f991d863b0851d05a220d447989d1149603bc5028a4105c1292e4e882e314830cc419e88da93a30adc15c89d111811d8652087611245292632988a50a3a07844438a478b020a945134a418d8624ac3288493123d1d863b08a4112561944240891e948312343b04a398bfe1aec40686f10ed228e251fc6ef0eb91d8649084f30d7a203437887690ec222943298a3f1255286615083669023169429b47619242290427986bd10261b9c3d488110dca1d8440686f10f72141450c8499123e13440cb8506948b0b8c17482bd14092866490851d05a220d4479892b0d9a19442f4891f08d203e40818a430c8e0af415d8a051431290e41a88f305c60b941988a0511b6034c0a1832494831474168883511e61924520892b0ca2194c48f88a5088203e450282e4948313cc35e880d0de21da451fc6c1125228e6150819706cd27d632482e305c20324502451d85a2249432e864f0cb62294495891f0d821b0c49489230a3a18ec3208649087a11044fa8a39147b12644334a3b901e203251cc92109e620d4095819d13e623045158337067a0bfc46d8127066205dc1954a2b93e6230435e880d10261bc437387690f5211a408183011456221c15283688a3b2494327892b0d86248c36089290cb6247c24c88670a3a198c3328667124e24844608a378bfe13cc0868341146b27bc35d451d924a193c49586c31246196c48f819d0a3a23041a08a2f1467)) (q (ReplayFast.packedGroup 6 0x2294167892a8de329e438f865b0de11c7e53f824b03c2128445b46f1894225da36ec99d05be280236cc38f0a711b4e10182c1060112ce32783d58ca2125c4a943038c7a0c0a190c5a50b56166449289290f92249a0fec20305820bea0a5c27f02ea0292044c6630aa5021e4ab87c912a9001e3778726800b20243e340038ca2125c455400183fa02ac0548053011602240438025004600840038005000600043a382cd09661d2c3c887950f2e1bc436986d90dba1d54384871f0e8604541ea82ef0642052a4c3c313130d29060ec82e0942b26043e4897c93af0dc41bb8538939b0aec17047ef8c8a191c28a801d01de034a373c50b07ef1b9c3de41fd87ee021c044805300aa07f417680ab0152009401087ee91fb0e3c29e47ef86c2099c3b5874f90121d123a3c2cd04ce1d1c3a747d781e628023d1c2bd01de0b8a3a3c7f90e8d150628585410f451d36166899f0ed51a5632186b28cf7191c29b45e193ae1c82257c8b70e3a25da1fbc1ed010e0224029805503fa0bb400083f7015602a402b808b004a008c0108051000e00141b0876b0eda1b9437387210e8a1d343fb816304da0b3425785bb0cf60f5c369878f0e5a1b3c0ff87d70fde178432d864f0d2a21e4433849510d91a5653c8a408cc323f400e45e1939a1a542f086610ace19ca4e6c4d10ca227344338879093621c24e6c9cd110e127444849cd94fe29f44e68a150b4e22c253fc319062622da53ec24714f6128424e896e94f722940f0892494f3128453bc49712b129ce41f89310149280622080d28f9317642af826d0a421d1c3fc87c891b32364416801c87ef02ac05480250046008450087210e8a058c1fb826c948b058c5008720942b1c742d78976940b22c42cf88b494031b943b58360939b24942d2892a8e63128424589648e3b169c18981e1048d0f561ea814904a919ee3c8871d0116021c00380030296094c1eb44b3859a1d3c37387230e8e058c13683f7095e16ec1eb41fd800a000c000811503fa1c343ee873085ef29641b142cf85ee247c32b892d09660cc446d865b124a23cc4e682cf0c7218f433186670cfa19ec49388c109ea221c0f0853705ca14e42f7803b07350b3e17b891f0cae24b425989cd0662236c32d892505a20b3c4ea8687124e16942ce888712520a644fac33d14a127360c7819710ce127c49144f586722722167c2f7123e195c49684b30662236c32d8925123a23cc18b831506160b3c16c868510ce221c460818f05320ce44e48361124e1da428886f10a7214dc3aa84010bce1a8417883eb0c960434221892089670bdc48f865b124a195c49682d1123a23cc27a84b3062e0c54185868510ce221c46089cd0c7e1a2434583eb0bde1ad41ff8534939b0b4448e88f30d621abc2f385e9135224a450a8922896713d417b891f0cb624941688835123a23cc4ea86870756249c2d2859d110e24a452288f3106a247c32d892513ea195c49682d1123a12cc321868905c2281429785ff018603bc35a8867098a26a449184a5032211e427685070d72170651d87b8896703544798835123e196c49289f50cae24b4168891d0d621abc2f384030a5e26a41f582e1124612cc15b82bd0576230400e81f701ea219c252819108f2040c53582f289eb0bdc48f865b124a195c49682d1106a247447986370c7a199433e86b10d5e0b8c17085e7140a26a407784a485ef280453989cd0616230418a8887062e219c27a82f7106a24744798685092211fc49189210752043453b801d0b8224b432a8925140a0e6417386470a71170608682d1123a23cc2e08a7905e61bae3ad86eb0f5a26be27984688b8318fc35886af0b8226ba53cc1ed03ee155c4934a77906a23cc15d82e7038a28140dc81b3124a155c493829903ee159411082f313821cda500c9cd0616230418b886708fe24840868a0094eb145429c4a73939a0c2c460831710ce1994515892094e31d543788a3d8ed2284e0c78364939b11fc49089cd1479280606a8491124606440988a130e212736479883505ee13d4095846314022734460475d89da1d7423486ef0f5d280615b866713a20b8417181b314012736086834105e21d6c37587ad092211a4279892289eb273407c886709ea19943338921118228ae086818f145529be40787e094570d045154a6d86961af227ac8f305ee20d44e680fb003a03e443382df05b60b44343849108fe11744918921032213d4496833114ce236a535c13114d31d54407871094cf0cf4532c4f314c71af4403c8190c0326c44ed45f98a2a192c350853a89eb1574168891b11e220cc32a84d5124a275428a85a50b3a249c29d88871252173c1528697100e1b943dd87e3131e142c4c885070c3610b427a86010bf2297604883d70dee200c3c849cd85ee0b4441a88f3139a230415b830b0cce0b943438499038a26745028a5d0aba11fc44389250caa0a64496833111b627440f682210e761b9c3b6833d06c1274617e830102fa049a4e6c9cd13a2126423f88671242297e0c78a33821a28aa4ffca330ea9273652e82f7106a23cc4e6899d140a221c49282990caa24b419888db06720d843b486f109321d5423f886713fe0bc24e6c2e5062a221c14c89cc94af26c41b549cd862e273443349f993f20d82517c64508a614e2515c36513f3270c17842f785ee0c2c4608315110e) (ReplayFast.packedGroup 6 0x184620b8610937b0ddc4de4503882a140a280c4150a010eb61b983ac87530dcc1d44613882e184a1d5c373075505ee20a817a824b012c0924b4b91d215b446d4b498cd20e9c2a84b47821a11a237dc6fb01212a0e08b800915061c22368c6d100112d162c485508ecb1dd43b2475f901e1d7a0a5c0b302951f6628a81c28f23048417f435b8d1e0ca21acc35b013e0d621ebc3d70c161e4440187d8968728ec3f94b418cda048c17f4b2191be2c8259fc4fb09f2297259ec5110cd2156a3eec66914391dde0f682ee8d9f1b3c3bb46fb8fba1bea59dc3fb08752ce625b84b906552cde47284f311c52cd620b84130ab12cce2b3857f124d2cc60818468965f075c0e68892965b0134027855896572cac2c2856d11292cae443856f124d2ca6410858510692c9e20b84110c652c960198140964714442a84a978b3e14d2036c06d152d2c8641680a4963f14442898612963b078c29b44ef89de119a3bcc7f10ef11fde3fb87f90fc92c6e081839f08d52c662b483a1076e119c3d387828f53141c1fbc3f70f512c5e31b85ed0d592c5618a82e8962729a409a48058a96272c4024b1188c210f425447998f320f5a294c30b0a512c3e09a8b0d83460daa585c4e109852c2621483ba960f17243174b0585322832373c4270ce61b9c3fb4b038f7a142a580c33906c22bfe4e18af495fb042408286d695f713b423c4af98416274257bc20313a12bd608682f08e370e842a547158ff21c52377c6ef0e352bce1508a0c8def1bdc0484785859a267c3c249e193c204da578c2a115d11cf61d085468e4b1c9439e46e98dd21cf2577c9b106cd09ee13d825a95db08245534aeb84120bf2574c19714192b9e4da82288e771fe439d4ae58b1214da571c0e315752b8619b82fe95bf20342854add8d82276256dc22915b30da44dac9b50e752b5e32186370d0e1a741714ad5884e06741de836915a726d43c34ad1884e142a567c4c5089d2b3609083008f271e4c1eb4acb833a2b261528065158f08a409b8ac58e7a1fa438b4ac3800a1ce255bc6890c7e18dc34385510aae1b0455b4ac1833a04c255fc4d10702113a55ec11f05fd2aee0c88ab980ca04da55bc28b0c212ad62c785369567080c17e4ab1872a14ea557c1cf04512ab60f6854a868f07cc1a382ee955719cc09887fd0e331f0c38c49a98c7e144c4d486ac95530e4c29c4aa786020bf40818337154b04c4551c361034726d438a40359522078c12385370a72100401a839a834306840d14aa18b06109c1dd4a9f8a2219a41d3858d0aad2a760fb82ee930f010c02282f28acb15940fb82208fdf1fbc35783ff130d2a562708a94953717fc279861d08ce1f843d3c80f0f4d2a6606284b902a12a5e0f18246952b10fc2304a938a220e3c2c685389523078c1cc8538951f17943154a8d8c1a145c2a84a8b86820d8a2e3c5c70c950aae15580a495130bbc2a186ba950f178c3c7c5130a691b3e367878f07ad2a162ff84f30d7d2a0e40186d095030eb42cd83a894ff16fc308828d050e0ca23f7c6b50d6217942f687ee835317fc2b58996834f069c04a81a894fb104420b862e82f705ec25e84fe94ef0ee405683b694df255c3628950948b0a2c14082488f4b1fe43d24a2d86960bc250bc38f0a69285631f86b293af19b417f499d8a2a14da1eac79107ad02ae3a6836a81530784172402189e61af2000c001015602a4011802107aa056a4c3c6890fdf1a2c1f547cb849206cc12547c994de1f2a043c65f0cb2256a02bc8b70cbe256202ac3211156196c458405383b6091a000c0550002015c443805310b6021c24b888c8f8f193444d47978bb2187a3aac5110a691d163278892810f01540008057110e014c42d8651010d1c86329887c8dcb194444646dd90121c82043c4a11131000602b8053010e219c00085a70b5e21cc32788788003014c043805710ce02ac054802500421b7443c800110ba1d541b5876b0dca1d14327826d10e6173c0f088fc8f2b17a429b477f8c9e21ca3aac053010e1b7443c865110d91d2620083ff0d591d1e10482468dbb014c043805710ce02b40548023004e1254436849b10e213442a0844e87ab17841b543218cba197c4a940878002015c19083d5010e22942d3871e89671f743bf40878642015c0288087009a20d438e84b2810f0c840a1810300ae007c04388f30db91c9637487fa810f0084013802501560c841ea85ad0b36169c24b84af0ca2021a1eac32100ae0f5441a84970ca220fa1eac3210286040c02b801f07aa23cc45286dd942e1c9418980f9145a1b7417247258ca2247a38fc64f11610f5619083d50626000a378c65111550f56190864f0642050c08180ab0152029c011802100a2007c001849707aa12bc38e81e104fa0acc4eb8a170fde0b944c385390a6e03bc1c685e90bc6007419a81bb093a1944498895b12a20fac26a8691148a0cdc19744af8ca2254a1eac24b03c20f52190c0ab00ae00940138021095e1bc4190892a8de316b42cd85a70b5e28544bb44af80ae12bc41a84a110a912be02b871f00a2015c37887250e8e08ac25084ae8e4b007c02880210046029c02b80a90206050c3788a7f01560094123827d05661c943a3c4a10cb629da392c4a112ee245445b8a770fde14dc2e785e904da26143a484d90dd21c940b147278c7214da378c6f10e3f))) (q (q (ReplayFast.packedGroup 6 0x21c443b833d175a21bc27986bd1032205c40a87650e521f04382846908ce040c17f830105120d740b2819f0a7e084400b800f036603fc172419f854a0cf4434881b17660454386870b09660e8c2c184270a1218740cf86030dc52ece05f8324976321dc15288710bfe15ac5d088150e0a18742138baf8912219a5d6c6c110ee0a9436188710912219c21384d1032e2b7e56f8366975717ec1ea4ba986f213442274ba78b16144436082b70616199c55b85570aa2192c105820d0c2211141ba85bf03ca14da5d2c5110e021c1430f861d0b9e17dc29a855106f22e8e1cf83b6974317fc35d4b9f8e561f925cec4cf17352dce0088b72972b25dc2888b9496cf00445b34b9b89e213dc52e4b9980be066c09b4b9780ca160c1144b958cd215742c18551074e24aa5c9c29b00f209b25c8c0190f592e3e00d801900221eda5c6c5fb13492e2e3a0878c971307cc3018b8785de27c435d4b858cbe21b256ac065054a160c56a4b8385761fa25c0c42114b92dfe39587c108992df636085910d0d2dee0ce844c96f32bd424488e2889b01942c1842715720ef4226850a96ef173c30f4ac3958608a25b4c9c11539269e0e289a696c70a641b1490985d624245b48b6310392c0e0c884d116062b8a48ac34b122a28b25bac01b00321f9a5b9c01b003223625b8c0651541202600d880896d324245b4888110fe22645b5c85b01c60ce40c78a130ed21dac3b68771138226ac38a87c115ea04dc4478489090a221c44884d10a160ecc2274b6992122da4469885f16b7038c14c818f06d61db43b887150f8204dc03288c1093612244658b5b11912da64848b6910c221e419c829906c61dc43e08b6b09361224438886f16df13440cb8a0e96d70ce414c83630ed2270454e88750cc61d7c48287710f8228ec4338b6b10e212141d482ef03da2dba36dc0eb00fe0e0c02e81cf0db52dbe51d86bb0bee156c2888b6d8cb621ca5b5c33910c613440cb850b0a0e106c21383230d7613c412983d696d32d8c4844b6183e62d825b1c29916d2244c4a388ed0672038c0c783630ed21db438a813716c604c25b4c91909120a64071818f06d61da43b68715026e04c408688e311fe24cc19c8b6296cf006c00c87ce96cb093c36b4b6380be01644e0891496c307bc57e4b5f8eb61ca42354b03884e1c545814b5d83de071c11246ff88161bfc1d24b5b89a2283a5acc65b11992d5e150861e96ab196c4494b538b1614445a8c5390a6e2d3e200839a969b09441914b0b849e0c8a48cc0e3031e246419c88db053201941b58a81834604da48cc3650ed21db44e08715026204dc02c806500be23c448d8915920a2bf40f782ee92132384436888d12b2231c49788fb0672284c0c782990ed21db43b88b0113821c5439d894f120a1224242891f12a2019455d813501be24444848afc922301e421486f4921b0744114490983de071c10f490583e60bba480c9690af6224247cc903126e211436b48f78a26192a479c2c7058a0f9245fc40308021182451c691101e0caa442c069016d21961638a00906312e43488831058a0cb241fc64908c120c634883e5101e0b1c19645558aaa18e42ac480f829e0f92404c0190cc1200e1b88460898319ac260401d90a200723f8c8470fe11fa642c87e88fcf20743f347cf90aa1f3a3e1c8290f851ede41287b68cc320fc33047b590861ed23d8c84f0f611eb642587ac8f1720843c54789906a1e22400c68b16151fe62098a8087d720ec1f5476790721d9a1b9c04f06e50eb620983ac8753104c1d443ab88260eaa3c3c83b0f0d0e9620583a48747102c1d143a586de0e921d1c36f07450fae41883ea8037006c1f5401180220faa00cc01907d50076488801c8fe3241400e47e9923200723f3c86500391f3e48a801c8f8722fc00e47b7914600723dac90100391ec6486801c8f5b242400e478b910a00723c4c8f300391e1e47c801c8ecf23dc00e43e587ca00721b9c37300390dd61ba801c87b70f6c00e437186e200721bbc37700391b7e3b386de8e6b1d9c39a470f8ece1c3a379c7670de502463db809080131edc004477d8f6e1ed2397c7f10e5d1c2e3f8870a8eeb1fc43be43d590060f52368c8030da11bb640086ec82df1dd40b7402f8eea00ba3a0c7750e8103063fc80c08e571fe43c346db90121b6a37ac7c30de91ca63e187ac8e0f1f0c3c546f98fd21be2382c7e90fcd1c0e3f487ce8e031fa43c444b1901e12c237ec80f0df912c63d884b082df1cac0b746fd8e5205ba060c707018102be38080ae8df31c0c05746f58e0a02ba048c6fd01211bb637a80908dc71be4048402f8dda00ba36dc6e3005d002636d80088dbf1b7c00444c1860e1302565c58315952bf60218afc9593160c5644035802200d21ebc40f07ad1b9e2bf86e68fdf0dc43f74a7f882e29fa4d4c37713512c2e21f8b0a95030dcc540471d80e21c72100c04504010456021811483ff01140ff442f881210ba1c5c36d0715182e207860a89fb103427e438986da0e22033c04100cd0e9602383a48747011c1d141198086046208bc043022d2c7e20b8b1e9677104459d45298cce14a21cdc371073501d6024807480e701240394439882210e221dc4110875049e02581268253012c0944211809a0842107c04d041d084e026821289ff105427f444986ea11221cec3710739) (ReplayFast.packedGroup 6 0x444044bfd867a284a5fdc5e906661ad25dac8ab054a07345da8b97123e126c4a8819d01c202aa5dac6e90ede2ed25fbc6c30d8225444ab82a5033a0dac3b4876d14761cec5f2894f039a255c1528b970912247a002c66710da23841858bf70d0e157400289570b52167448f89530d9f01941c4c1d1053208a4374876f140d0016470886d17ee199c18586870aba24bc47d829d031e0dac3b5876d0ee21d3c00287150e761f045f0805900ca247c2d184890936254c4a789510bb207444c7899104d2148412986cf07112fde18586670d861b044a88957033a0cf415283690ed21db451d87150e762f944a78489123e067e032858317c1048e484819f17ee048a5fcc1ed02060c125fbc29901d2063c5e34bf5873e17dc2a84bf38aba168c2c588db11d22fc62ff87ea978f07340554b5b86860d1437141239212048c2eb8b5b113e22d45e3859d00a92f1e45a8bc700a92fbe1b58be98ed22f2651d8be4978f17a4356863f0d121a2c29a8b8f067a0fe431586350bee0a4417b4b5b833e2d6c333830b0d0e2f245f4849b178d2fa625285a90b46196c4ba4bc98cce0c2c3438489178f063c14c855d056e0c2c333836b0eda1c5439d8be100ca24a42ce8bc68baf048c48485d696ff1d043778be08baf067c15285d71176227c333830b0d0e15745bd876d0e2a1cec5f0806511b6168c5bf4b7b854a281a2ebc19f054a2d6c3338b7b179220944568be30ed21db43b78a3b0e761c145f488af093622941d480650b0608a411381ad0bad2fb62f785e7171d175e0f688a711420cf45d888b30d761af42fb82790bf613b427c85590402143c2c5872d083222c41ea85d70c3d2fae19e86bc97d32f8c3b48a3b16f62f9e4568be5867a00825f1c2a517692e3e4548b8e97932dec33382a506160adc343855d176a1da43b68a3b0e2a1cec5f080650cce1a1c2ae82a5067a2ec45e4849b124e27545e34be1856e08a411381c503da0b9418080d5020604ca5e3c667178e063c0718aa6979312942cb8bc897bf07b45eec2fd060205f45edc0c3024d2dee5bd833d091222945e98485115d2dee15284850912063c1b5876d0e2a2dec49180e315712dee5bd82ce97b3231400d801100321f0a5e9c2a5033a2dec1b441239212067c36186c1024623ac4b6833d17a61dcc4b14bd793622d8a5e9c33d17a612244944aa7844207b45534bd392da12ce0ce83650eda1c5457141238d8624240cf812311ca0a940ce84b3166e0dac3b88bcf89a21f042834bcd8f4e1c425e1c9ab089d12ce36184b296ff196c47347eb884e18743f687e50fd61bbc5bf44b391ca0674152848911b62dec1b541239212048a226c4b30c390efe3e087ea82471b0c0cf82a50246198c33388cf119606744fa4123833e0a94361844d02462f5c18582b7077e2f4c5e68bcf038a2f1417286a701aa2f0c2d185370a7a14541c980ff01860bfc1808bd5851208425e7c33d0d862d8c5e787690ad628ec5e4c96b004225821dfc2a502462f5c15b830b0d860efc0e28bc505ca1a9c06a8ab717872f240ce836b0ed21db451d87151582040c17f833700422c6e0e8895e956f14442c58536877f0a9409183bf067a0a945eb830b0d862f0c55b8597056e2d8c3b4876d0f4e28ec39d8bd500421aec4b485f70aee08840f68301163615525eac2b71086257c2bb822103da2744180800d002e030c0f482e4956f1b0c4908bd512450efe36184a5067a2f5c2c58b630eda1c541df830b0d86162c28882b7178a0b8c5ec81dd03ca24e455b87f0877f14443538535077e15442fb82f697b30c2c2c58511056e2f1417181e501aa2b0408182ff06020a241ae80a101fe2ade064864b0d322adc1df853497af1b0c45788ad17ab0cf43b9c4f30ee62d8a091c12317a612245e64bcf979e0adc18582a50d862d8c3b4876d14761c5439d822103da0c040818ba112d6038c5604bd3867a1b0c5b1876916f62f4651d8ba112d52f3e5e588b2979b249c5e5c5ff067a2ea635d89e316c5048e15286c31752048c5e4819d06d62dec2448bc6979307444b44b7b8ee21f043b6872b0e2a2dea5e3c1d11249048e5d486c31786048c2cb82d08247122415288a51246249418582b7033a0cf42bb83690eda1cec11081ed06020bf4091847506ba0a342aa4ba9854a1b0c288858b09122ea45e181c50a7214dc1bc86a7178a22bc19e8ad49753162c28886c3123a20d4452892306160adc5d3819d067a11bc1b4864b0ed61a6456b89ab0a6a03545d44bc586160adc1704bc3854a01942c182290dd21dbc5dfc33d16c5113615286c31196067419e83690ed21db43b88a3b0e2a1cac3e08ba1089a233c4608bbf178300844644bbf8b2e1b045c28b58977b15442ab828b0c212e161d38511153e15441458611041e16fc0d98536833f2e140cf4bbb8d722ee64f68466976f065c1b54bb5867a0d8a5d9c5cf0bee186a5d8c33d07470d8c4f18ba0833f217c430885d033e0e8c333830b0d0e2ec4333830b176621c424d886710de1a1c2ae829d0cb621cc4ea887507420cf42ff8ba1102e2054394870508ce187427684190a1d2ece3438505094a168c5b643a38cce2174185868707462ec643b859d16d92eb6214841b17350e8e18584850cb621cc4ea88750c2a0e8a259c7eb0f82142a1d1c33d1761067e42f82b70616199c43086c30d82)) (q (ReplayFast.packedGroup 6 0x2a722fec03b11b10e0e35c87610c3107c647183a100ca1e343d787d307720eec235854b0a8e0e0c1bd842b020e042c0f885fc98cf1c543de4c658ae20e841dd84190c5617dc2a34c6389e61ae25fac7a71476119c5fa86b898c30adc1858135026e040c06a830118ba07b40e2821e98bf198c2ab855105170a2c10749cf8cce273a0cfc0e3033d2d7e5af82f298bb0c2c15b82e498b710242058c0f173e0eea62cc2bd05761f3a0c2c145030a057262bc34b18ab00844f88af498a7111c15e864a896305242584a079362281a19dc3a50775059e19d836502ce0c92628c92912c62a7c4bd434982120d2214ac29506860d8a627c66b0a32082c2a94c4d86961aea303c6070d75312e151819906d531262fd86ba8dcb24ec483884914b900165d586e50009311e5fb868b0bde12ca622c7ff1362284a557c059155d310e0e381ef044131061778b6105e130fe0cc86e2987b2fe409a4c3b8b3e0e6a5d5c005175630e6328895a835b08a40d68226986f08041134c35800a2eac619cc2911dd2fe65fc822686930d241784c2f929a006c00880190fd12eae0028bab10da30bc618857b0b0a15bc2c08953123e25544ab8c270bd21444344868b15c62022618ca0b10d930be4708c2d0aba15ec2c2856f0b02254c48f895514de144419e819d06ca1da451d8be50d76253c2fb8b48985b30a44704c2b831e294a614ca25177d2026498880896eb1a2c344886b00222dd2613c5e90d592e466128b9085370a6c1144c258bd217bc611c9450036004400c801c972325d449e85ed003600445c84c21916a17a44584c1f83da152260ec6890d162e3a60dc581054a30660ce8a0c8def0d4c1a886f696eb21ac344868b16e9305e0ca850a942b187c50a842d0ded30560cb83648bfb1b4436a86f70bfa1e4a263c4c70a0d304e02180410269304617382e9056e0c72607c409081e18721f7c3f107de113a529c58114a530361ba83770c95302e204840d0a113026368872c970b19a42c68b84979f017c0cc8136975719440024b9d93622ff20cdc19b173912c626384f1096109b60b6826c974f103c20686b8973b017c153842d0de92dae27b826c942b187c30d8421175526b61a686030d7511be50a853a800b0014440888d113622642378b6b10fd12ce44584b28b7717dc2a9446f911a199c484887d061611bc44b86c10d0e16745aa446f9102242443e830b0cce223442d846f0d0e063c32d8b9d112511be0718883103e222444086c31122067419e8bcf111e302444384270cb6224c2dd888b10422e9c23789ac973b0cf42c58c0a8b7722542b481230bfe206440b881513621d943e0870506ce0c8c284850b0b7618624d6c67f0d86224415b86670a22192c34c853506f20a844d645bb85520a5c2dd8b9c981722540918a19903226c450c4c098912223a5e7cbe509e62f3c40b49098cbe2232259c011003600643c54123867a2e82002c909000a23544ad887b11de261433381231306197c45c830b09661a1c603c59d180b196c4bc44b3980a24b43638971067a12ca602c49b12e212240ce8967067a2ed65308be4833f063c55c412391aa199c477887b02460c2c0cf8687054a15741858667067a2ec41b1897f0eda165c38a873b125a01945f0444d83221344213844c833f0a7418586150cce21ec365833d06c61db438a873b0936067c49644bb866e14a2091c95b0cbe22e2002c909000a048c02b434f8bfe1ae2136c34f0d79048e4a4887912b2048c136898107820a640c780e306d61db438a8ab9125612ec31f86890d161a845b38c03152f0e3454b44bb8d5a17a460143c192921ad435885e50bda1a2c5b3426d824623b44a4887912b209b431f86890d162d9c1e086a1054a0cf45d8818f01c6284c4be876d0e2a2ae44958ae318050f064ac887911da048c136868912921a2c5b386b50bde300a136c8d3056e300c152818f01c61ab44a485ef0bce2d9c5da82a506d61db438a8ab912561da451d826d0a22163432584430976259419e8be50d7625bc2fb850f07821542571c38d0b1a14d24dcc56b0bfe26e2091c8ed10f2256409189810d8a25bc5df87690ed61db43b88a3b0dba1c543e08be5033a038c2688ae315822e640ae81630a1605140a38081085e0464387879e8247234c4ac81231807196c4bb4c01828613b4261469d8ec2186a091c2a510f223b44ac8bbf0eda1c54091818f01c62ae434e892a97ff014409b4bf78d12179c359412392b221e409181c5054a2ffc3538bf70a6d2ffe4ac887902460714152826d176a0adc17385110a7214dc01d86990c96032407f4bfb849a09aa091c2a504da2efc3b6873b172e24ac091869d8b1a2ed2136c66b1769048e1528bbf0eda1cec5cb892b0e2a1dac4d587690ebe0adc091869d0d4e063c5e5897d0a22038c15b8949128e214c48985370a6a192c16c81e503ba0de41c687cf088a0334223896505fe2d9c19b85b7026204dc22783230216017c26684d7049e2972091c2a5177e1db439d8b971256252409186b30c7e1a243458535071a2d9a091c2a5177e1db438a876b0e9e25242e786990bde179c136826916ce093c12981230c962fde2888bb5976225f2091c4ad128e214c489844312ca063c0718b93010204c43cc810b0dc10016484812311c221b4463800511562fdc470886d176a255c5fd80549013) (ReplayFast.packedGroup 6 0xb8c28b86a911d226ec2b183a111d6109c1508a9a8cfb1f4c06788e70cba227c30088ed0cfa19fc18588ba8fa71804476875d88fe238c24c88610922199c59b89f3117519fe30088ed05921264430849511b6019406788e70afa085432a88ef11be2a5423084e716e61a2423f88e30cba227c416867d11760adc62e864b0372145c47481e907420a640068b7f13a21f4c556467d8c0223b424c8861092a236c032849111ca064423f867d11c50b2630088ed092a0b22290c9c911d10cfe38087be8593180447682c90cc6236c1bc80cf11ce195447784910cba227c416849908fe116443083a90cfe0cfc3ae83e90d161ab42e785f113b222040e8857d0532019456185208cff1804476847f11c6126443088e5019e239c32e889f0caa23bc46f867f0d822cdc475819d13e6109c45d850918ba13043e281c511021d043c2c2a5172d1d7630088ed0932218422c82c911b6033c473865511de124447288df067e2dcc34486ad0b9e1794475819d084e15d415085258c3e320c1b5433f8c0223b423f88e30932218433180cf11ce195447784910cba227c4168749072e190c59b89f311760c2c62e89cf0b3207a400b8af88593236c1bc860111da033c473865511de124432e889f11d2158c164847f11c60e8419f8637166e119c5dd87ab093217fc380886111d60ee436089d900ca220219fc8db019e239c1bc865511de180447688df08c606f447586c10e922dcc2f284590d590b2646d80cf11ce158c1bc860111da1244472865d113e20ac46b88dd07ba0e7400f803d093211fc62e886111c622ec1d0810d132a1ebc3d586ef147e1c043818a770a96151c0ce827903f204c457a80d7067e1b5a067c60111da20b4292889f0cb223bc3c28379071e0e6446d8c1b087e13843458491093211fc43088e30752033c47481bd11d61b0461341bd91c623942138b371631033e44f865911de1a2c41686630a22162c2ab864b03da06f463582c91176033c08684c30eba0bca60dc5250f0a237c1ca8b73113e1964477845906662fda3c2c525113e1964477860111da124454a88e516be306c29d8535038a162c2ce85a50b4623a4475888111b6126423f886111c6019407083a10f0a2a8260dca9511be19142898c9708c12d7e46f85e70bde2dca292c60111da12442924b4b83ee2b9e1d08b5e8a4b14944724805826a1c444e08c7a8cfb043409a87110f4e2d1a292c60111da149462e88bb0932218423f88e3021a125441683a911b6067433e82e905ca191c15e82bb11b20e6441f8b4b0a7214ec26288ef0aba162c2d285cf11d2220434b81f70742201233ec3150cfa1a144408065026a1c444e082f303da07dc4748ad78a22155a292c60111da20b40e281e103ba22042928c9106160a6424888e5092a1a1423f8ad7075223a42888c5e95af126424a886111b606740328571143f2b9c1b546a387420d046344525866a1804476849111ca1a8c0cb85248d4707940ee88d908820af446f8c910d4613842738b730d12179c357867911ed1a8e46f8c988c032b5c329889f0c9e239c32688ef11be306c3008a95191e220450f82d503ca077446c844108c21a8c27388f716e5287e14c8a95191a11843228c9d0a7221842ae8a1e991f2a540f08b4b05ca0c4c430818f191a11843228c930a7223ac2ae8af2991b237c35584e70a76144c5b94b4b8c8e20fc355853a8c030e3c1ca8c8d110207845a581e111be323c15088eb192618fc323851305ca2dcc189830709c2218445d8c270d8a19cc47287ff06821802647cc8f092632825a5c8db0afe2d2c4758511192532361c788db053216146464ca1943e218264fc7ff193726c45454c1b993607844408c1b0532327624b849311b623942c28ae89937237c41682e719120af415d85e70bde23645b983991529306e430867111be085460881e503ba0a6446c8441183623942718c9997ee14cc230868b072a2dca60dcae9183615742c2856f11d6236c47485e9071e1d5264bc4e716e5324617182e90a3a06dc0f288d8968f238c59b8b468a67118429986b295af18f431c8653113e193c473864d11de32441728ad711020c4c4308c95992623ac51485670afe23a454988da992716843ca4c918ca6227c32788e703c2220456bc29915ae22ec33588e90ade32366468c8f95d22392646c4931917282c4304ad786820d8c3b489c114762a7417886bd11d219a44718b37021a124c430452583ba079446c844103c2220416c82d5066a2b5c29286670cc622ec47483411391149632585250a561a1c354846095af0b6456b86a30a621182644c2e70c8e0af415d853b07320dc2643c18d06c932161b3861f19071c143b74a8188621012012c0e501560dac0128a8099031c5409b4c7f850606ec12c42ab855a0aaa63ec05b0dad31ee1a082f0980f301c44d85a518090ec63b4876d0ede272c38a87050a8e04dc1d8861c98ef07dc1a08c7698f30adc2948301066e07b463bc3690a921c0c3b74c75833e1c543b68b7a980f196c4bc85a3125a31d460389830ee22dea63ac719033d264e15281f70e221c5c4e089cb0dd2264c113805f15fa0bca639c10d026131c62ff85490fa628fc17940df80b2037c09b4c6f856e0c241804c6d84ae070a635c2c105860dc25b4c10b020e1b5a2b2c1d10aca2da439b4c698ae207dc2a587d3147e)))) (q (q (q (ReplayFast.packedGroup 6 0x27c60ce82a500ca109c2c181370e2e1c54382876d0f7a18741b486b70a1120160448881054a0bcc06780d5090a11fc24488e511c2236c0ce865b084e2be42c18ab911ce23a45d287168267238c08088eb0356022444080cf01aa20ac46b88dd026622ec40286c311ca2cdc0ce82a5134227c435c881913621bbc1b48137179e0d0c02c8b6893e317dc2ff8c4f11d126862348bcd02612016095800f002e033c4e780fc8267238c08681330eb631ea099c8e3021a022444080cf01aa1c643948133168e019424d88da85e7022444086670cc6199445d88e911c604342b581f718e104060448881132623bc36081010d0e199c3318665117623a4471810d03ee2d2c17988db0eb6126c3948b468203264c47786c10256003c00b80cf11be201447081010cb60b6c3f788e6900b264c47780891102033c23f845d092a238c46d8065100a227c32e88e70a2a17a429a4805861622ec0c7810d1009264e06786570cb21954470889f11ce117428a81dd0a7120b632786510ca6239c470889f0fa714540ee86d88113033c04488ed0c9a193c328865311de239c470889f03c203e407980fb10c2236428a8c948a4b237c345868916be2ac45b9452185760c1c57b4089819e02242ae85a50b5616bc47388eb11b6197432d889f11c203e443085d9031e0a8424888e5084e1492044c08911ce196c470865d113e0c5406780f901f603cc46c82bb10c220b423f849111c62cdc4f988bb0cce2bda044c0cf01aa148418a8319061e227c43088bb0cbe2384044851111d211fc248849511c6239446d810d074206743d0c131179a11aa3aec8df09c2325a044c521062a227c18788bb0632218406780d50112071416689a10eda2922044c521062a227c32c88ef061e22ec64988eb05420d044e282f703da17dc2ff808911d1148629089d50d0e23a431c866711761d7447086570cbe23bc44f81e1192623ac2ff82a106820bda3aec5210eba1a1a290c0cf0a42227c32c865f11de238436186c111ca23ac3d082a10fa614e424a847f0a22236c47188e9084e0e842b48a9a8fa7117406747a181aa071401c81db11b20a840788861033a02aa351c45d0a79148606781e10bfa0b8429088ef0cae238407980fb11b2145452645fd819e191c06382bb0bfa14e2290c6c111d61b0c47280cf01aa1a9c29b8ab70a7a14544748379007623642ff845d01862384268844f0f4228ec35d833706821f4a067c0cf11c2195c328865f0cb623bc476889f11ce1484440867b862a07842d2867f162a0b94353867a8a43033c470865711de1944476865f113e196c473899311ca2ab429086a30d8223ac4f888bb18ba07940ee84a1091a236446d88e3166e046c21381970a52142419b87b9147600824f8c0cf11c2195c477865111da197c44f865b11ce264c55685210d461b0447582a511ca0d044f888e90cc6128424688db11c6109c2c18021174a2052351c317139e12844ea86871176236c47486650d46238a58cc3a118d1148655680cf11c2195c477865111da197c44f865b11ce264c47288df10c2067458c88eb0d82273c45d8c1b0fde31dc4ea85208fdf17a435787ef191b18fc29a4c77819e238432b88ef0ca223b432f889f0cb6239c4c98aad163223ac60d86c1139e22ec2f488e510c2067416c8ab70a41306e36089cf068222ea5bcc3ff0a792c664308aad019e238432b88ef0ca223b432f889f13262c6445d8341019e238432888ed054a264c472819d17a60da446d876913822de25f8c56b054a17fc63b4b19842a0adc18589cf05c61aa40d38baa961b1ca43e84af98ad60a940ce8bf0955b033c470865111da196c473899311ca16744758aad10c20a940ce8bf2955b264c47280cf11c2196c473865111da168c46d859d11d6162c474855d042a197c44f82a5155a2be445d8c5d03ca077446c811b18de2f542944af9819e238432888ed0cb6239c2c588e90b3a23ac561c34113e32a744f88ba0955b109c33288e307422a6a4c9c0cf11c219444768993093e21824c9c0cf11c21944476865f113e196c473865711de1b0c33f888111ae2374071818f132a15742c5859d0b4623a447588db033e2b240e281cf038e31744c988ba932b197c44f865711de194447686c3031e038c4e784851176238c08681310e221cfe4e0834115e919fe18a81e10b4a0b9431e86868c03063c14c8b0d033d0b2627186c30d61033e06788e70cba227c30088ed0cfe0c5444082c90532074421e873f11c519fe06788e70cba227c30088ed0592192421e88e308820b940e2867f11020a6439fc49111ca126424a819710c2236c2be806504521cfc39d87190eda04d41b08103021a0cdc3e9c529117519fe0ef81d911b119f60ef83e68593033c473865d113e1804476867d11020c543e9865511de124447282c908c21264430819111be2a542738b73092a236c262882d0cfe0af415d83e703be2c5435486871376157447584270bb20a841dfc50b077e187a33fc67f1176180447682c90932218406788e70cba227c33e8881062a1f4c32a88ef11be2a5423084e716e61a2424888e5032211fc471849511b6192c17185170d5223a44dd83a111d626541508a570f5d19fe06788e70cba227c30088ed0cfa220418a87d30caa23bc46f82c9152a11842738b730d1211fc471849511b6124447282b70c96) (ReplayFast.packedGroup 6 0x14445fa4ba58ad20e841dd43f787ee119a5c5c28902fe0d725c0c55f16bf17fc2a3473d8bfe1cf25a5c6bd13da11b253ac59d14e92d1e35886250d652cde586846c963f1acc31f85369607145429c85370bde0e6a57cc4270a1129ae53582f0959703844f84ac98d7e1d841794ac794762e8252bca570f892ac64098020955b1ca42344aa1901a142251ac2fd06020cdc0818a34953714441ef85e7149b2adc295c52b0a69287e23a855693fb0d0417749f98542187214bc343052e0da24f9c7cd10262e824cac051052209024c9c3a11771246651f82f091bb145c32548d7885a2e02416c299143d20ae2ce853507f2201631a862b0502184a3f1c29906d51d7631a862b05022c7a39cc9db14061da22fec9c305e9175e4f181f08a5700f41cd45238cc6166434344b5821a0d044fc43bf901a0da2179c4270b06187216dc19d06d507c60ce83688353151c3e8872908cd040634486ae81e314445de40cf85422a2a063c2a5151502260448881077e23b40788861018e06a447080cf0936180446d40cf819e23940f88101018e06a4470865b11ce195c47782cb0fc623ac0788861077e23b40448881034e175c58184e911b60ffc2d1853483e3031c0d488e10cb6239c32b88ef16be031c0d488e1095a196c47383bf11da03c443087e311d60224440882b11ae2374067849b132a236c2ae858b033e23a424286ef03e1033e07888610112220406381a911c2195c477868b0202196c47380cf05960efc47687e311d60bcc47281a70bae2c0c25a88db0c96168c16b85fc8203031c0d488e10cb6239c1df88ed01e221843f188eb0112220428888e90202148c4ca88e503220b6c4e78bf111750b6e06381a911c203c443087e311d6195c477865b11ce040429189950112220428888e90ad61a940d38c348203031c0d488e10cb6239c28888e90cae23bc16587e311d603c443083bf11da022444082db0d86040447281a70a5606442eb8bf10d522f1445d42db818e06a4470865b11ce1444474863f0cae23bc1df88ed01e221843f188eb05e6022444080cf11be26a435788e505b61a1c57c85a311b5040604488810fc623ac2b580c70352238432d88e70cae23bc0678101077e23b4078886105e61b0c4728197054a17fc5f98bf10a7a22ec16e803918f2030c46c40c7913e022444081cd077e23b444f865d11ce031c2d188db0112220407888610fc623ac06780d5053a2e5c4fe8738818f227c32e88e70cbe238432c88ef077e23b407888610fc623ac179810101122204067875d16be10fc34581cd053a201432580c711b20e6401c8538900b1974473865f11c2022444080f110c21f8c47583bf11da1444474847f0922125447188e511b60e840328b9717162a823aec89f0cba239c32f88e1020202243ae80ce8fc70efc47687e311b6201444f865f092a2382402c3bf11da1f8c46d85a9019e237c0d488e10cae196c47788e70d8220123f1c0f10fc62182402c5e90fde0b6c16f87270d0d03c608080cf100a227c32f88e101ee03c446c48058202033c07a80ef11b11f8e1d783bf11da022444087e311c2195c32f865b11de227c47386c10b3a273c48c88ba8fc702241df88ed0202033c0d4889f0cb2197447788e70b3a17a43aec67503ce06a444f865d11ce1a8c0674675873200e429e41a9820206a406743bf8202033c328865311c2227c0d4c0f301f62362080c089110204042ae81a911da201464541bd8aba28a20d4c1010aba06a4477865511ce162c2ce85a311d223ac46d80891102195c47080cf0cb2227c07c886100ca17fc32b88e1019e196444f80f910c20bcc044888101aa0a940c78b7b17e21db445d8715061631e4081812c835304042ae80891102033c0de86c111d60a941df88e10352236c2d1859711ce23a432e85ff113e03e443085d90a4b2dec641861a83530efc47081bd0d86239436088eb02021a0433a80891102033c06a8427035223a42c588e70cba227c07c89f110c106a60448881054a04042ae85ff0c3a1f844e58a3b0352152435d88bb03da0cdc16082fc877f06f436088eb0112220415286c311ca0404340855d019e035432f865b113e239c15d851503ba162c2d182e111d2236c35385ff084e14ec30e84d106f22f0c3f141bd82021494470865b11ce168c46d858b11d2197c44f81dd0a2a20b4475855d001e005c0448881019e03fc14e81bd0a76173c1df849f11c90efe2688427032e0efa0dec8db06f2127c24681bc8a4b20b447581010a4a227c32e88e70b46236c2c588e90bfe11fc24888e3166e17e61d08bba8a4b20b447580cf057603e443082f30bf21d744c988e70a2a077429289e516bd264e044888103a2033c07c8861031e022444080cf01aa125456488da8bf320b447580cf01f2218417982bb0112220406a82df08aa124422e849511ca17e446d8acb03a2239a416c1010aba022444080cf01aa16742d488e711b6197432d889f11c203e4430806503a2063c14c8ac68ebb1abc35a86890eb904060808861105a201424c88ec905b0404430880511da003c470865f0cb6227c473851503ba14e429b840109420e6a402c0cf0ca2194c47080f9113d04060448881020223b4326864f0ca620b447788e7113e236c28a81dd0b0a14dc2f48a2911d50406080899311dd04ce0328c808203040447588050265)) (q (ReplayFast.packedGroup 6 0x105c2aa42b18562025c15a4c618cce31e21d8c56907612eb63338c608fd7160c3f54ba58b062e9239cc4f30e710df61b6837c975710345d640cd8cd60332301c40f0c05235e20488d68daf011436b4b6980862da259fc40d167d2e6e2068b9a9607003c5814521802e1482488c215175501b60ca8910806b01b401a4cbb861e32ea65cc58f19712bde00a8af684fb31dc13e473d8abe1cf2655c58d1955053e348814e80d30c3c0344ae58a222b922acc6630ab131b61628c6c95c714445714a978bd62a5a37fc0470dfd11d6336847499b319b466c4caf8bd232ba612c5e718492dce46f8b7296cf25245b34cb38d1e32ca3fcc04f0ff10eb602783ac8757013c1d54cf383760842562c135158a087a653c1e5194e14d2678c0f519df077c17249ff93fe0bba573c1f715cd1e861d087a099db229433f88ac955b249433f895e9147256421e8964829f053c1638017001a0fa44518aad065933ae16187ce99d308243358ad699cf19b4093406d8b4e01b256bc58f15ad311e35a8c470d6133962f386ae99c7078c1cc853c93a333244e84a4d8a2215445de83df0b7e29321d4c04f075102c60588073048d307e15f820706aa0bf25a7c9cb183e0bf233fc5690bfe06a213ec5a518e2078433f8639006214e429b845d169d00c6007803117e600ec125853904fa14441094541832213442a08abf81c62afa670c8170f822fc257bc01715ed337e3d3846699bb0de429c4cdb82f20d7266cc445024211e266bc1df18ba3356018824a9977199c65d4cd38852305a38dc4290a110e162b1871a86fb0df41c289a499a313cc233417d860205f417e4ccf82f611e2642c19d084e3212666c441199619241724ccb83b2077c1ba4cc9809601341804cc7848602c41594cc5848600cc1244af785822bda559c2c11565330e3e4861a994b082418045d5883201441e541278196049a2a7c5ff0baa157c652861b066e1f8417e89cb03da153a660c3430c121aea21dc1e304950ff61fe843a997f065c5f74ca58baa3292522c95103222912520c2bb14812fbe1988bef011132f634682b906620caa5e6c1df16291e560f08794966b13143584b2d92e21b044b64a358f4e2cc23e6c95b0d82255a311c4f30c4617fc0f68a348c4717fc2a786230f9a040c40982ff066e2a12566c4c519212ab61428258948b25444ad84f30fa123b62688c908fa31354648462389e617fc2a78aad0fa1153e2af854882ef0cc419e88ec824f05dc09343c381ca016c09b427f8582082c18041eb85820dca097c017001a079a058c2430162091a034c2090b32148c034812f03d609fc17e82fb0c8e012c2ab83a9078612841248a45024e188c65f427f8b3207ac2918209051a09cc2ab804f07520f0c250824913a2188c5e642738a4608242cc854f197a09fc311824883d708242cc85590aa62cb41d4864709422742097c06904e61664104800d0026005c09785590aa60f0c28881eb048d04be10482c305fa0cdc180811b02fa040c009806904e616642918b35019a1b1c36082ab133601441e185570a2204bc4b885c78cb222ba097c12f1162195445c412f825e21cc32a887a825f0644070812f0e2a1db44ed40cd85860bf41468301019a32f42e3861080d30824034847585862b32034c5991976148c1048069049229143118209197a155c23a830105f62f3615f8bcd197f02541594cbd8a2e184265dc2090b3215642a984750c8e0c0265cc51103c6076c1b9855680d31664291820904fe11d418082fb0c8e0b042a98373051a00cc03482430c460aca13fc0490412166459a85590aae18fc323851906020bf4606817d051a01a405242738b32082459a82b706020bf4025817d04fe09cc23a85590aae0a3431f85190982029460682ab00d2266a139c209056e0c04025859913a2128409d83a904e6155c0ef81d90c7e303213fc209056e0bf4180817d0096166459a812104fe09241e1855919722f321e1c3c3075132e62cc8209056e0c040258b350a46046c09082fd01863174171827f049207840be83550662029403783a90ab213042fb86c7056e0bf419b8cb912e2259c2798a3499731aec40b87c10caa21cc4b4895f032213cc4ee427f856e082417e830102fa0aac13f80c305c60484291859909820d741d4833109361b2a181c2bf0cc614442c58557177a1544105868f0b7e17243258ab70a6a0cbc068803d06e90bee18182fa83530e8427981a8996f25242f385ef16cd32d64a485ed0bca2d9a659c68d0d2230ba4e6c1dd139932c622380c509851d1e26584f10a0d09ce186874684e309cc1388548995f16243aa4cad8c1a145c2a9422f845e0f2a655c511153e0a2c5a44ca98ed2276a653c39b07be20aa5cfcb9f0c3d32962af8c8a9947025c0394ca18c0a297236bc1f303de1b5a64ec1c50a712b9e0868ae6993326c43d74c97947e2bd264ac19d004204d4377881899231af42e08506991f04341d0846a8d3b1a7435d40db81b6039c3684c8b974217fc34e4b878aae15440f685f7170d32062ff8bc298f7199c18789ba98ef199c1878c718b4a1a1a634c59d0d0d17e627c85ff0bf130d61a1834514b9180e30185fb14b9306e1b281a302692fce0188039048d2fc60c889dc8ab316642ac4bcd851a0d725d2c06308562e945cf861c83eb17fc1a181f517872e8450d854c9777) (ReplayFast.packedGroup 6 0x25142ff82f7191223143338337067a022415f80a3042a251429f8659129a032c67982fd062221ac0398d37854a34d60e68d129907320c30e49459282251466bc58b19ad322610a82eb07922504312858b128b197449e43c9958601ca1e3c9fb03e1026623f8d4680e70f2449e83c700e625142088417013216ac31586c10caa253204ccc8901322532644c3c91077195449e4099878e01cc4a280a30132104420b86c1055e18c21e4c09900e625142088417078e167431780a3055e25141e38417082201cc2ce862b0d8225341e488a9062a078429b864705ca1a8c69b43c9928a0f1c20b841100e6167431586c11a810f1e4a4864f127a01cc4a280a30132104420b83c70c560f2431843c780e62524327893d128a20ec1e38ae51282194c454864d129a0cc446f865112621b1449c833d182a1db45108c890b4214f41c7891d193315b43394c8980e62524327893d128a20ec1e38ae51282222c53ec2990ade2ba21e3c9490c9a253432988a90c9e24f4328893100e62514051809908220f6420b82df03c207740f282af0f0e29f431884410d520f1a41dc9490ca622a4327893d0c9a2534328893100e6251441d80a30132326435786b30d8a24e4644888b055e0a6453e855d15d132262d081e11912117c29e4c999292194c454864f127a19344a689450c7e3264699c1e119253266039894501460264208841711163264157862e99332524326894d0d1a237c2ae8c28964f0adc18482e4957b0adc18482e2937719b455e46a18672305230bc2b9014602841f183290656096454c81b505cd14c614c8ae888e30cc417143c788c214c401e83c707390f262d082ae80e701cc1e4894880e701cc4a283e107c611c449e8b910676167466b8941042a028c04c82af05322c9c36389390cae24c423f8499092a24d4435891d074213cc16d85f59932119a238c073042a185c4a283e1014602841f183d90a3e17d44dd85911a72199c699830b056e34d469e86a106ba14a417e8211002e06fc0d9864b05ca11c422a84489a7b199c18582b70a3e085405180a1178a0b8c01c81e903660d7417e4d358d1a0cc45a38d350659032e15f868d07c2028c050832f02a2032c00b8211060934e62c88941053234f446249bb8a3e0f8c1ec85f50d82085405180991a71189620980a3082e198c2a882b50a32083a039c07311150f261f083e30c9a193c5c8894c80e72514039894907c20f8c327893d1722193419d42338826028c20b8647056e0aec2a8821280e70f2430b894507c20f8c2d58073129a2e443608b27045608cc4dd863d0c4a237c32e88a91a860b82039c073062a3512039c3e307b21a4c2fa85ab19ae028c32c88a903c201cc10982bb14ea0b9422e8d378cae24c266bc413082e2c8e3318b2280e707842d58c77040618a41258cd70f0e003404c86571262125424c8072879325141f183d91a6e25342fa83c903c2351632c88a8879325341f183d90bea0f242d08d41115235146984d49866e0d8a6a2c9d9062a18a41214d418cb225321e4cd310b4218e432c88a903c20f2429c4d37928a185c1f083e3172218946a28d370c7a18dc6a086b10c9e2524699831505c6116c6a3c65b126134de32e88a915ba34da6a2c8df0d4e19744548d371a8716ac63d89d9164e23143328291126a34fc435849f197e24e269fc18f160134ee18080c30f0d189669d86249a6b2a6417146258d1a197445482b90652193c4a486c10146028463d835e8c2f25141f080a307c6185c5c8825b04b206d469a86251a7d35063608d369a7f028c04c864f12921b0469cc2af164d1896445868d07c6189469c89410c9e252469d86b10cba196c4548931178a341c14c8d3d8682159269dc3311a6534e62c88d378c9e252269ac64f12923494699c65d115134961988d248c2f25141f183d9129a17d430b8d318c9a252230bc3e30146096463f81b50b9e0264208841714ea167432c88a90792222c15782990c661b1c49c819709aa185a1e4c59d062a090c1238629079209f2408c515102134be0ed85f09a5b19744574aad92e62ab44b4481183b62042695c47f092a0ea2694c49b090a0ea2693c5971691349618a8a409a47195c690c65512a5347e44689530af6256268ec2810c21346e44882a512d9346630a8d150aea224a5a5c891110e223c43f889510b613cc1d0810d1695342e4488887111e342c44a4d17916a2e844594bc19782232a68acd150aee160c4924d1592ea15f44944d1381c2063c0554d11891a12841d44d0f862a148a686c6af08061ac234ac69505cd2c260318b089a1719fc44b4d0986960bba683c4e109ce2f625cbc5a707351c962c086730e4a2e5a682cbb90041340e1cc883e98db1184588859f18d934060ee82e699ff0a343184c3b8a7614dc1ff8c3a8bc7178c29b435b8b8a0d6a67ec6fb0e1a046267dc341119933e626a819719ef13cc6484c2f82fa0bf40e1828506b90cee2f585e3185d07ce2c182a500ca0da467b876d03ee07cc0f787150e5604dc09a80e701b6043457e877b08560cea486c57d121929a609a8a6905e933de56c822699eb19744bc45bb83da16ea636c6450a69318627086ac974b0c2c6304a4d8cc62932153c2a7174920ae2f5882a8a430054290427d862a09f20a7c013029d01a633580688a37146c6364c79809a013c2aa42b58826))) (q (q (ReplayFast.packedGroup 6 0xfc627084e716cd0a5e104830f08ea32ec2cc82bf183e09cc14b43e38a2232e401a80b0850f0a1c30843d98d121a2c5b343c98dd208921afc04d0aad0a5e50f8300846712144b3422f92fa25944958a9f12ed084e28383f10a11028e19e836481430afc1804099861e148a039c099129201cc328893080e7028404c894900e6028c109886b092e08ba109c099129201cc0518213126a11f4117c91d0afe19ca109c12b013225240518463095208bc33940a1891e247404c894900e615fc05186728133028449c8099092224c204cc213129a028449c86c301320f242918941052e028449c8233093e21ac109894d0d861a1c24d8667123a23141a082b5991e325c3d74233813216944a240a18142250466b893d046621ac24c8d46846702844a08407118a0a5c08680a11282101c04c8413082e15640f682970dd60d7a050c29700e619fc48e80a1092a24c2050c2b500e60a5c33f891d094221ac51b88c50cce0264187819d09e6118c0508337067a237c15f862305fe24f40818bdb134208cc07488a8856b01cc14b867f123a1284435819d14c22a1214bc935091a084c4a68935056a1b0c49c80730912247414b85ff0ad2084c4a686c31272122448e886b08fe24c403982a108990e066418368852f01cc213886b0826105449a847f126206743328099082e250466b84070ab2166449e88c503da15441c085750682191423c810305ea29a43ac875b1382018438087c10ed20edc57c829709ee1bfa15ac86b090a24e423f89310792122415a891c8793026418a865f11510ad6039842708fe24c4332809918e2150449e40a38132104c20b87f31382028c4a482b51282101c2ac81ed06bf27f446242b5814625243fd87050fe6270404c80730bfe0ad41878319118a21ac1a08af5126a1224242891d06be24e215ac2b5118a01cc2ff87f31476290a15ac0a312920ad42468935093e01cc49c867f0942247215ac0a3129201cc2ff8213129a1fec38287f3147621ac15a86c312720d7c48e848918c624d21afc0730ad2109c4fc42b58146252433380730fea26ac3f989cb013231dc343893d0b5e2e0448e83a1126a11fc2428931157e24e2051c7ff136201cc32988a90c2e0ad446280a31316237a051c2b5042625341ec8cb306621acc2e78213129a0cc415c83d900e61fec382861507c617c403982a104260f6465980a301420f8c1af832918fe0f244a0856714210f261e48098856b084c4a680730c2a02641f183d9060e0adc15a88df19660cc435982e103c217c215ac099060e1fcc51d831f0569185e32988a900e61ffc4d887f31476026430b88df05421fac4628307056b237c03980a30142048c1ae89410cd60ad23f5c33906c5185e3ff89b100e60a84109894d06620f646598d490c2d08be03985670ae62504117893c8f0f065c373478193622622351c42d182d189601e839c8a9f1b7c3c0441183be1f2215ac0990826105c10482fd0c8e156a117c0990b1e0ad42098411071e08bc549421390761a4c04c8d310a9e35140f0831519ae02642d280730c2a028c1f183d90be6331c4088212819f1ffc4d880ce8133026444542338132222c0f085a5062a0b9432382bb057a08cc01a87868b2f07b4684454f9a8a02644458307056e153c17281e11075153e2a78941080e34c22a7c0730132222c6a2830707c60f6415086930c2a17cc2cb82b70a9e24f4326865703c2252449885a50d45165e3338d308acb0d7417d44d98742119a203c099111608242cc82b48793163c15a40998132252432683c887c30bf467382fa879325341e488c5080e0f8c1f083d9066e0cf45b9868d057e1364194832b07c60f8405180a102a2005c12c44d987c60f841ec833d16e602644a483310ca622a2203c0991292291c03943c980e60a9464f8099129201cc0f9c5810ce5032e0ce82a514ae2be204cc099019622a204cc1f300e60a941e480991282101c4a686c3066224e446f819713e9101e0398099128215ac15285db080e2dec43584991262136434b89df1015101e4f580728133335c49e83c900e60a940f98407129a1b0c49c819717de026449a43c98aca25341e48941080f335c41d43c9842a0f242b2894d0b2e231420380728b2f028c18582b7178a20dc171456587920854051856519ae165c18582b7178a273417181e50fd5165e039856519ae250456188c48acb07cc361893900e60a941e48215127a15dc2ec88f5118a0d042b289410c4a165c48e84270c3e326c3f648f587c60f6403986150be2028c050830b056e2f14171803903d206d40d982fd06ba1a341968a990d6520de01c883b19ae27343f5c2111a751f2607a82e8880f17fc2b5829d0bb6186c3e489968793199c4628663079225020f9cc89118a0d0403982a503e624e43f5893515fe2dfc43541f3991223141a0807311ea20dc203849f10d6063c24d8491123a07cc4984c89819622a403982a5191221ac0c786670616273c2ae836b0eda1c5439d8be100ca247424a85a3128a24c2644c073093e12642508939126224740cb84d1084e295c2854aff95fe07c25e9c9c115e92dfe3f5893500e6128424c891d126219fc4a08cd7128b196c49e47eb80e60a9406588a90cca11fc4988489091a2474435858300ca2f4c0ce87eb06821adc4628af906162dfc3e241bb8376083a065c073054a) (ReplayFast.packedGroup 6 0x19ac1048c6f0236047c15b830902fa0bf46648abd05ca0cc40ec81df06ba0ddc14687f8815702ac13f889113de19cc2c286511246125c4a849ef8156000c4f787ff13621bc438dc64d12e11bc655e83310e3509fe0558d1d00061bc413f87c7166319cc61c864d0b0a125c496427f84fe040c09c8abd0662339c4478b311101339e044833d19cd09fe18482b70cd60bfc13f8337193e339c447888117ca33ac40c4ce78ce6065c2c2865106ca1da451d80211242125c4a746f1815634740018309056e34e4673811b02721bc24d7c9af12cd339e67380029a731ffc4d887f31476339c09c8abd0662065c3f18d3899cf1ffc4d88309056e19ac6734d39911e2f944404d1d8cd6000c08f8c6f041a0c2413f848b090202ac68e8d218ca2254268ec11f1a3a34846988c398c9a30e2698c309056e0bfc64f8cbb06b9348607780f50f12266c3c54d1d823e1ffc675c9b106120adc673c2ff066e305265dc03305c9327e18482b719920cc43468abd01de03d46064a4d949a226a38dcbbf11c91bc6326864f05ca25e40ee81e50fd1000e0558cd719760824055866b193e065c001889f067a1bc445684f31922134445584970e351bc624086f080070c34104866b0142047c001871b87522b5c38f4195832a1c6a65dc0ab1976335e32988ae96b70a8c5ad46e3830e064c3714cbb815632ec24b8c9f0de1321e1a28c8686df1e9c1b78cd111fd331e329864d117132ee0558c97193f194c0554bb785322eda64dc33d0ce626dc60a4c9790fa2294644c5850a61320e1ff82729543259c5f288ee8f2f2efc44f427f8cd609fa0c6c18d0a0d09ce65785e9073600f457240ab8cd602ac15b83090f2e08241398c6f023604e451ac9f905c91e5e0558309056e19ac3cb896f032e28d43988a7909e6134428387b90f4e28ec2348103154128d6055879712de065c44c8309056e19ac6418959090203e4171896509e6293c4c28cf913ba0cdc3dc8a3505fd293e0bb833101120a645278be499070c2415b866b0896128c08f8c6f05fe08341058c7105c60b94019835d066205d632b8984806702540ba8141006601d2638c0ef01ea1f3a60bc96f09a2065c4c082a516ff0efc56847978f2e277c24c8b7f17eb29844a84b7f9a22277c24c848d16fe295c55f4b7f8b22273c335894113be0c2415b8cc90a2215442fb8621156e1d540f28371023614a419b8b7f178f253c67c895a96ff2c9427986570d7e226c40c8aef832e0a6457747978942344424c8a430f2e15044a849ef8cd603bc07a81390fe2082c637479789420b3c2508d110932290c24689ef129e22344ab895309e634541528427032e2be43df87050f2d27be2508d110932290c2468b7f13de295a592c65712cd27be18482b705c60cc4044833d164a040c4f78b818cb6257a4f7c4f313de0082592c309056e0b8c1988c5d0cd631bc294820d04160d740f4817516492dfe33580ef01ea04e4637820b0cb61eb2598c4f313de2f9255fcd2112b5295e32b8c04815719ac0558209061a09cc42a896f14ae120424b8965075224ac2798abf1302065c57c87b90f4e28ec5f280891662028255fc30d041219ac2ca85570c8e0c040be813b1291295e13980569423155c2aa85171a3909ce18682090cd634442cc8272815719ac0558a110622126452b88af115a22ac279819709a2141c3dc87a7147611a45f28103113e0afc550c2ff066e008254cc65f12a1298632b897094af1264188866b010e2df424c8d110942290c02a4a4d8cae2232521c58b149928de3608686942325bc0558965116e22643358057092e28444954a1f97d23052508c19709e60a641b5865d0ed21dc44bb87c10a222be45fa8589130103b614c8bc68157123444c848d116e12344b7848112b20a640e6819701da02aa4fec4450242034c0bd8cd893f307640ef87ce93d70c1c10482b70a320764617494d94820b8c4a682e091bb1a2446e49418a3225023f5c0170fd5277e2c886c1139d26a607980fb1819268627386e98022006c3744997807614ea3c8c30d04121e444cb499b8b0a19ca4cbcad703d60c024a6c0390f9d1ba600c87e685e7004400c801b0f59088615285830dd21c1411085bb05e52526155899a928b02d431649418416155a029c20300a524f647b880a85e70a94179479180d60c3410482fb060224d45f9814b028109ce2ab85550c8e0c0417e811b051a09ca37fc6ff0f221f3a3fcc55b0ff2154a49cc5e70a7524d632382090aae33140f548df8b1e144454888df0c9524c6273883a923b23d44ba8579125123d62bf85731249237e10481eb15ad2316288838f142e2a542f385ef10d522a640585389117111432541eb858607aa435c0110032006c3da483b8032004400d87f0906f16142bd8924902300440f3480b87320e541f5801900360dc23fac019003600443d847ef871e32bc23e89628fdb145432542018e6608023f5c20b13a1185e15286168eb3006c3c446ff858233aa311c5850b0224a230bc5811419153e025804d05f5150632d89688a470a8416d44c3833a2a841b2407380e61fba155c073055500460398010803301cc00c401b80e6006a0a5c0730295130603989a8834301cc0d0444d80e61302052c0730149105e2a783a4882b14441ca864b0d1e1a445b343e38b1e0f8a209c4430d16130a203c443196d)) (q (ReplayFast.packedGroup 6 0x199c24c89d912d6254408e86d30276092451a8c5c849307842a0413b80a6276424c89510cbe22ba08ec48d12ba128449183a1108e0c34081811b023a04ec23587ab0e06293c12482ab12da1f2e2b48b5e84931f2c124824b0fe207b40f1838512d1293e2d285ab12d21cf44b649d980a602ac0018a4f177213cc24c8cbb18ba27640ec81df12aa1ec408d8529032e134419b8c9099770c34333849901de03d409c85290da60cdc398866093b313cc24c84a10cce31740f08cbb123e19fc1d0819712ae337c4ec87b913ba1f3265dc4a10cce123452b8add0cb627ca5dcc667091a0c345dc80ef01ea04e436987b4977312343388d1d18ba07845c04a4f80a6199c055830d000612645dc8499094212345278b311976197c48f867f12ae28dc0434cbb8b56197c65d4a4f891a293a598c8ad114a22ac2798b309977247c33f8956993733b445a4bb99166197c4aa4a4f8ce2347432f88ac93e72ab44ba405393e6014c4b780ab149e2ee261cc1d903be1fc25dcc2b712de0c345dc84a301f20b945f7c1e117ab193c4b44bb98902348251ac0ef01ea1fc24f9c05319ae25ba029c9f3056e02ac1868053023604e451a82b7061a193c17281d903be07843d64a7983b2077c330427183b2077c3da405393e60adc055830d000609c45dc8a7900e2196c4bb85a703c2014c63882e4977325f415b830d075624ac0cb8bb912ca128c27983a101f2119c17187a713d21ee440989dd004205dc4c24bb9856e0c3433686d318e21f1c51a427193e602ac1388a4f892e01c415b830d0ca2193c4a985a703c2014c17280ef01ea1982138c9f304e20adc055830d0006128c07c82e503c229ec52784f31737193c4af4a7b8c9e25ca527c0ab13e60b2c13884a3056e0c3407c82e503c20b8c327854914f6257c198899317ca02222a4c64d0c9e25e2138c2b701560c34001866d0902122c3698cc906020bfc1d581ed051209c4276847919b2332c1ba84cb81ea0b92138c3370e622554497883d11f6247c2b681970c9a1af4648895b1032205c40a84d3099630e44d887c10e060d9c1ae81950a9209c40b28ca093e71bc44f9895909023474279800312fa29e449583a110a6244c4a38a4e960713cc1d08a4f977213cc1d08467032e13cc3d787a713621ee41b28c870e8e0654109834314ba18146314a4d8ca622e24f9c6f113e6125c4fec653115527ce37889f309e6194c4558481115927ce37880030ca6208c45088a711662294455856d090222b41d081a91772119c30286090d7a1e9c0cb83450f72084c3a3819514b9200e1ba8802936719344bf47c7858627f2378c44b0ca2015a188c6bb198218145cd40ab81560c444b886f10932195c4a8471b97aa31ba188c6f10622199c61c8089067a02ac38d800312d612344ae84a112460e8444885710932254432d89690f8e03bc07a813905be1fc46378b0303da16742a589f312d91f1e3338c5d03ca07743f8811b0a5231bc1448d308e37199c5e28abd01de03d409c89b30fe11bc60558891000625ac188896f0ade19cc3ff89b10e360c2415b86f101de03d409c87f105322efc1b188e5066e0cc417d81b305c102ae1888003015622543e38899091a199c2508499111e221c27983a108ce27a44098be5011230e452647c7800602ac44a83110ca22234240849701f2223c4438abd09e60e845dc8be5051b220419887c681570c4400180ab0ce2123433384a109320a3468e8c9b123e255427983a117de293c4ad4bef832e238e14c8bee851b128414688e309e6195c4bf892d16630e840cb84d111db1ea466848e3851a1234592428d8cce30e4044833d051a13cc398c19711d90a363338c3901120cf4250848d108223fc4b08921032e1344648829906ce1da43b88a3b0f82330435d850b0c0a2eaa055c31100061cc414688e309e602ac4be898514f224ac1d08a4f832e0fdc4ee40ab81562cc2471c73111c6000c1888731051a293c64fc64d12cd293e24086118c9a256a146c611051a256407c8197149e2af2146c28d14fa255264dc309056e0b8c17080ef01ea03e409c8661136706cc63746118c22238e4b2848112b11846308866d14fa2582308cc390c222584471856f19351cc639887f98ca205d2398c31106120adc00187f9032e13443988a4f05c60b8463881dd18051cc60cb897d10a6244c4a38309056e2594398866d023e24ac61c8c6f05fe0224144833706ba084465d81ab01aa0a641b387690ed61dc451d86dd0f82330466989b28ff3112c3fc4c3986120adc19882e305c204e463781b3193d0c4661c8311115e25bc24c8a98921325b468d8bb0862330e40018909116e22cc188848d0cce128424c8ced115622d402a8c690d8234e632b88b8921330e469c88990932242269ccc390006197c53c8d3b091a126468e89551a72247a69dca7912fa2564495848112ca34e61d084f30beb065c14c85f506d534764b28499129d33ce1418cf299d71b046344ce78d661ac42f486cc9873335c39080030ff20a3624b828c976f194c45647f981561fe24f7c651129d1fe633986510ade255233ec5e90b3e14da308c48b051b2cac29840ab8ffe26c45db40038cd6000c15b8309199202ac1048c6f05fa05f408f811b027204ec4a489ef0ff20a343088c3903b219f261cc66b041231bc09c8b2693df1464677837684ff) (q (ReplayFast.packedGroup 6 0x22bc598854111c9347615e80ef05c915064a885410d2609f46aa8b2d179a25aa598c3191a4a0cc459887a30fe1316658e839a979b0a845d84a9980022a6249cc513127122ee0008d208e530cc415c8a410f4633c43f844238b1e14e2000c0010276000c21188bb090212646a5834101f20c4c2258497179a193432a8d1d125625dc279802103c2205c17287290c8e31642338a910742163c4be48bb8002126445d4d6399f222b25e6c9fb12cd22ee2118bcd0f29108e00084991ac60004225813b0006120424b88bb068227ec68e88ad1242065c1b2876d144219cc2ae85790afe15b44af89630846258245dc8d3113a23244608d7f09e622ec0cb8be5102e264c3e088cf15f223444e18d6d8b2a108a6b1c00109322f32645c8cf11a2232433f88c0979b2f34000844b0902194c4fd8d1c979b000c6b64001979a000c46383410002256c3088959091a33e44a74bcd979a12846454d5f82f60cba645cbcd0002197c32b8c8b068212341d4813b1172259c496865b004225e440b85a503c209f439486cb19a20e844bf851115ca188433185509917000c5e34bcd80021fe23cac8b90c9a22da000cd5f0f2a00041a0848d1ac51e566af813b0f2a00025c0c5d919151e561a081970cbe134418c848d09421e5439884f312422dfc4b186c104fa2e025abc5750bb2109c5ab4b3181ea2f323cac48d0942344459888b31aaa0152000c0011abe25641a0813b0f2a361c3e48331143e23826c3c00113fa25623cac341129e27f43e4833111c230543b4876d138228ec5108d090d7619cc0f685f70a86193c4aa87dd12a5108e2888794822f144c2f385368003357c3788341027604ac6c383310ca2251c48988530112065c50f8c150ed21dbc4e0875f147612c4516832506462dac0a3824f04a2094c08b87090e1a0f5436886fb0102108c000829f0df1361e18986511b05063627b818c8f930c4c52087a30cc229e43e44d8583be0ba26c1ca4118e20ba417182bd13f12dfe1508b7e8d7f103c20686be9abf04ec00188c71abe360c44e8d7f1a8a123439884f31191360e001865f118d360610285569aff0c4c19882b9148211c467880ef0f8535f6163864a9af7223c4fd887e9af32a744e08769177d35de4568d7593f622726b2c3291aca0cb26b9c2c505a527ee1a089fa9ae313844054d6f8596196466389849adb194c4694d6b8b161444331828b177a179c55b4d69872614f26b3c6030d7535960bc81509ab306d43e1400f8752003a039c6c100e5305e0fb8d08970b0a7c1b44aef83ba07943e74a4b83ba07943d84a3f815a142a3bbc3a70cd216342888b85051619f209dc0030eee126424b813b119622444b789230b0a25bc33987ff13620d045b1493189c224c209dc7770902000c0cb813b10fe223c1a08a4a8277000c3bb84990902125c09d8341032e2bbc4958a3f12412bbe57783410ee50efe15283bf15f12bbe1a08aef12c904ee0cb88d3119223042798585133604ec3fe88bb0f82194c28389dd113a131446a80f9066235744e1c64f11991dde0018777119622444a88c170942344454c88af0cae196c4b889691ab207dc4e18d650a81270e1a0833111ca2d8c4e18d089acb2b0c6abc69312da2cb4039c59d00e5305e3bb8d2096b319444b7477780061ddc43f888d068213440cb8b59091a33dc4474b59911a27be32888988eef000c3bb848d13de305c1a08b58982f231c5e3c65711a92d665e3819709a2195c67b896693df3444250848d13de0d046a288c711921a3432f889d062e0cc46ab8b5893df27bc60b8d63929e27ee4fd8c14982f065c268865f0cb6324427988ad12be0c5c6aa89c912c127be0cb88c71192134467b47779abe0d044f7895909a2065c3bb8cf712c91dde4f7819712b2357c1a0848b1256305c69d834105320da44e382f70ed225f42fb89c10cd2162428887770aa527be6af834113de065c51fc0211032204c4d88a3f14420da4177821d0ce527be4f78d5f0682122c328891f15df2bbc4cd40dd81d6037436b82ee95df2bbc3ff40458086011417a4d618cbe22da5ebcbd70ffd357e0018d429a8f07746a34d5d99ce2fdc3208d5b8d16202c2304d59801e25aa5bec66316f9003e331858b001d355e4608d55119e19fc46885e90d821aba6aac66316fa290a6a9c2b908e13546595897d0ae224aa145c5570aa206cc145452f8a5e1aba6a7c2b905a5003e2888c5f0aae003c0d98b529a9b07b42aa4d4b91a6193446a4d4983ca07743c54d4783ca1f0a6a2c341067a22ea6a1c8d30ca2231a667c445199e034a380c7010ff535063288d3d8c9e254a69dcc0312b112be257865b0c9e2562690cd2112dd0c9e1018ab30a2a30bc19381c2895f12bc4bb4a0394061ee2698c65d12ed341632e88b699370cdc682405793fa015a050c04b009a026c04e854f01420d7259bcc9b11650e1615b86670a520bf408181ed070a0e8459b4ced8cba224a66bc65312dd112625f8448999707343a68b62997713cc4b04be78bee1afa4fec65113f923162c688c497732f9c44f4b5b8ca622ca14ac2950dc60d945ad836a931f084c4c78a5c96bf131c4c24b438caa25da527c33105c128d632b889a93b305d44ac48478596194c02b44c78cb222da124c9b10fc504ee5f2811d968619ca055c4f1098d014e2d58a36800702ac186800300a6) (ReplayFast.packedGroup 6 0x13f43be87328d371a3415c8d5305c230e40f080c512d20cb42ec824d04d116a6333806915ba2cc22c3c33706820cf4465818581120adc3468331197a161c19440c99122063c06488cb053206141b045a398e625720c2c18f01c61db438a87691382240c49b8bcf01be3102064c89101c6063c14c83610eda1c5455c8923000b032419888e5031e224414c83610ed61b743b48a3b108a240c34980050d76131435485e1030a058c4e7814900f202042d4860312d9032618582b70cce1a4c33d8bc5007203fc00b80c3019207a429483010b460a2410889cf0a22353c325869b00091f560138b588f9b077c0ec801c88431344071833d08411e9615b82e503be07644fc86ff0242111423a80d30512336a3bcc42d0e470cf40444421833a1082013c221033a0a542168337067a022465e814301c613442f0815d05420a6439186dd0e2a1e943dd8137004e113a2c3c67b018a1de2216c19d01c61344210cc15085a0ece3b887c1033a0ecc2c342a98d7e31020c6c19d06d21dc43e0842101561db438a8c130ed20aa40c6850715a213cc51d8d6711fe122447847798cce0c2c5e280a1007206d46064731833a2e641518aa2885b1db43b887150f8228fc09b42a9855210b456f45878a1602ac3b4876b0eda28ec4d5871506d90fbe0ce83b389ee324206dc229043e07dc0f780db0faa196c2c3436d98261afc09b844f07de0db41d94729856e0c1c1714607856e0c1c6a980c5129917861b585e102b90ece1d983210c0d1aae2f485a10c5d181e217879d0f360f5430386ec852b088405a88af052a21f402b8029066e0d0419e889d0112199c18782bf00cf014c17f88b50206038c1508ac103460b6a014c19d005222d4033880d06c900a626880e3033a18541b2876b0eda1dc436e89ab0e2a1f040b18029089d019e268819d16de2b444568489114900a60148066804f009c033438b8bca2c1a14ac221016a22bc02b819d114e208c07184d10622067c06f88a5091222b45b787c50f76196c4d8800713560a540b1844f0ef20fd41c543118e2a1db43f14221800202d442e8871044221dc2d587290622216c56e87310cca13cc437431190e21344360872910e2206c43186930f9a0cc45b181a7011224443b48771032e287c3558a3b0f82324443786bb0a1612242fb841910ce18ac669841b0b220c4443a47cd80e62db23cfc1d903be1f9a110c00110e202d442e85ab0e5213441104729866e0d0419e885f0112199c15b830b0a520bf4198847105c2030c0d980390fcd1bce5618874844316ac00088711036218c11080d5032e1cc427884f709e621bc244886715a21ee43e287bb147626c44d58369089e0aa41bd8d668dd31aac3944393800221c40cb873116fe13cc1c94221800208845b6467b856e0c2c171462d99a227a45584221816a16ac000885d044219ec42d4221816a16ac000887110ba08841988089032e287c5bf8393975e21ba110c62d178a0b9c42f86470c7a0af415d8ac30fce21d42c5853916c61dbc1c9822110cd18b615282150c2a07940ee87e7057a0b8c185885f158621d4331858b1ad614441cf83630ed21dbc3d3822119a2219c3bb886e8b5700041fd4413866e0d0419e885f10c20afc3468331197a1abc3588d0d09720d6c37443fb8ca221e2056c5fb0f25019e227850b026e02b41f783b3085e019c379879e822f169408b43218d7622ec35e40b5816a021a156c7690eda270438a82ef026e07b40288244852f016409b40b5908e0004349865f10da25440ce82970f9a255c1568089067a028c3b4877114761f0401086bb129e17dc190859d0bd21224315862d083202d42858439098a0fe46468c26855b25440ce82cb0d1a0384076888d0b5631ec4638341182a1da402a8a3b00421aec2f48c27129e17dc31583fb091218b41568438852f197c4a8800110da0b2c42384130666067414b82a1066e0d042918d1301c2231c3b681cd0cce0afc38a888d061e0bfc08181308827197c4a8800110da0674165884701c223e4044833d182a28e450f80550ed21dac3b88955129e162c3af8a3b133e1f0428883250d761af416681430bee13b40e28d27156e247c5a98a9b0bde2b4400884c5082523e64a8886d052e0cdc1a088c70d1a0afc19581430652199c070819d0542148c0768d130ed622340eb86dd061e254c0ae8c1f156613145fb8258852f0b2c60a876914762704070819d054203b44468297118e27fc57a81ed129e199447c4297982a1da451d829691f3015417b8ba10bee28744aa42978cce00845d0894f052e2552267cc27190632ba210c4cf0842142a45dc4f70c051ca655b88748a8304dc4ca8368893313c435e437f81ea079417441678b3214646c0402f80c61b5a000c001005e25c41bf864d02cd0dfe000802f17e9098632382e484bf0d044e08a3b151100be0008541005e059e24c896e805f000c00088cb027622ec45785410e520c4c07c88e50902125c4ae8923005e25ac0b3896d131615fc51241679ada2f52017c341108a240c49b856d0ce61fcc3ff89c10ebe28ec4d88d09145a0c8c192816719821aec1b1836503f2040c08885bd04c2097c0a48153053e060c0a088f914ba01441bf802e9177150424c88ba966325ac4b68ac715331da44c448bb8002335a394c3130e511506000813b11760c642508d111532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac15b80ef18e22bbc10580e7185d02be002844b093e34ea019c033041a0d7203dc193170901d600281f513020ebc225896502720adc44c8299128e214c4898393075e354c17281c515de079405c811b00f61cdc3b483670306050402880750446025c04a81ed0ac901ee1d082eb0f4e28ec66f846b0d76330427c84fb022a1814384870d0e160f5437d86e300f6107c1bd806314ee1cac05741398bd21b1426082b701ea03bc09c813d15de039c29d8c3b07362c5c2198c6f05fe2e2c28741f591320e4c00285ff0532251c4298913090e25941d082a70bf22b1c3b487e106ce186c0c385dd0ba207d452e43938ada15c444c436d8bd2130464943118412166433384851a52156450880cd126a2742131c0050cce098c188887684c70014361848510de199c24d88670742273c2ae82b706da0c04081846b0f561c0c131436d8bfe0e840f68bc286231b1c6348b6c84c70e843e540ab8bfe15a40554221818a0cba0a6c14d014903264c28c710d1a06d419440ab874211ac586854c80ef27e444c406783c23522013c66b15d500160148067089602d4457865712e20cc4472800110e2063c0138005112201dc481893714261da43b589c10ebe28ec36e86bd0156232c2d48b588157038c1a4832515ea0c8c0a484fd04a6098c3d9816309ae0f5203bc33d01562392033c029000a224422580b5115e0004033865712e2009c0e28b5910e20c545e28b1501ce0b840c788cb011218f415e8add01fe25b41508bb106ca25ac3b485991382165c5f9400580522d64014800110e2112c05a88af019201dc14c82150cae25c41988089034e063c07183610eda1c540cf8923000a232c69f848912b901de0148b59005201dc0e88969089602d445781c5178a232c06482150cae25c46ab8073158625ac3318ab70b1614442f385ef107608840448b630ed20aa64e08a3b1a1216ec35d42218d160ae46a78a7f097e154c65e832d051206ea0c6c1dd13390326014844b016a22bc19e88e500ce02ae1988a6080cf112c05a8029115e0cf447282b90682232c19b806716b101de2258029004e2982033c30b178a199c294867b05fa00e406181b30fe100a622580ab00ae000422580b50156217432b80771172019c0148001089602d403b80ab0cae22e4033885d01c60632033c85d066e0cf41a0889f113a0afc33380c910fa0c3c03340c9868a0d0c1a0819d114e228407184d10622073c14c81c70bc22e6409880bf16d2010a055c0ab00020fec06480ab815610b20c6c73113b613441d940c981920c2c18a80ab0cae01dc0e28001089621ec42d885f031a0cc45b18769034e27040e88911153a1ba4439418d8002032418a885b0cae21ec0558077031a21dc2688392831b01cc11040c98156195c00080c90112063421082a88643170457c42a990f6216c60a8a1f032e13443b8886f0f8219942448add10ce2b4443b42a3980e273a0c6c0c90112108406480890156195c03b81c50002112c43d818d10be0a8c0d3829903a2065c48889c710e61aa44ea88748547218c40d82e1057a0aec3f3801f182a287c3b489c10ebe28ec1778a2d064a2dac0f780bf1505063600088630cae21ec40d80c9011202ac03b81c508962f1462e866716c603540d387690ed607440cb84d1122228ec25886dd10e61aa40b18c6900f202041908876819302ac32b8077038a0004073842d10f502ae19e8089000201dc32b80ab031a0d0422580c913de0c1c6a1429791aa0c1c44d40c980ee195c19b8001015616ac06484d1038a0ae419882e701aa32f40a1819d05321782132c7c1181508860e88872831b0cf404481c50192039e15c8a4e81570d0419e8337038a022415c80ab062a0c2c46a887f066232f417380e709a20d0443f88d1054a03540a1885f033a1782073c07303a233ea055c2b9038a0b9417080d5066221ec46a818f0a5213440818ac10e261c5436e876d02c609941b54077889602d401382211a72195c03b8315061602ac06dc34111a901de22580270cae000443d80b51a7201dc15c877880ef112c0138657000221ec3bc844b004e195c000887b085a134432b844b004e036c44d8221000221ec0ce8859066e0d0446a8667183e0bfc5598103034e038c56087110e261c543d386dd0eda1ef44d7816306d6142c5a0812100ee0a4420c80a5110a1fa206dc44b016a009c1108d390cae000443d842d066e0cf41a088ef11aa0ae433382ff0206038c2688ac118ce0cf447782b9066e0d0446a866705fa07b417f8103033a141c2798967091224b403282991589010e0218cfc8157088405a80271a72168c268889b0156260c152818c8157245c42b830b11aa036c3388615053202aa06dc19d0f721f144e08a3b13621bbc0f880db05460aa206dc0e7052d02ae1f7819d0a1602ac1b487690eda270451d873b06da039c154805f19a6036a1b6c76d0e2a1dac4d5876914760674398836c8b47009c00082958cae21ea110c0270ff103263288984804f00041108295004e1f540d3858701c603240c785a911960d943b687150d360a844b68add0cca168a34dc18f06ca1da451d875f138216a44658315042a211c4b6869b06622112423cadd0cca25740868aa48d37063c1b2876b0e9e1da451d875f1382085434d884591ca34241a483231a7e048c4d683250d7a09440a481ff0efb) (ReplayFast.packedGroup 6 0x19ac38546f38cd61bca3accc0b131d081e1048206864f0b041934351858230ba188c3511711026604c83108c0f0cc430347318cd627aa37fc66d0dfd1c3633588de8e17163c3c8403183c600c2080c6c502011c261898d828df70cf450f46f385821faa211c51108451ba61898cf082cf198c0b3463d842a35422ddc4e31261107e335894086770ebc68c43198bd20cea0ddc28303750ad613080af063202ac15a865106121e8c0738aef18050fee335897c86330cc415ac44b0156015a130c0ab07f50666328819882a30afc3468331197a0c2455e83290f46153c07380f5036a0f940a8809f1331058626b808102c10666055887901560cf4044834111a602bc37880c9857e0cdc349817706122af406482e08273063c0718130822b0c4c08a800481d319344c040af8ff202ae00280e9056a02ac05786c7048604e4111865f1166198c4ea8d29045a2b5a09cc65f000a03a415a8261015f02ac07482b5000a112c057865f084204e445983af033102be05582b5000a112c24e80ae8157197c29f80e9056a169428f8005089602ac30a86c704860c64610818309822c742b2849b07350c6600280e9056a02ac130cd3904871b1c18c40ab81d20ad400280ab0d86121463b8261083e090c21088b50dd22272210c6c30633126c13e42438d86126c13e824284c31b0c63b8485075e09f445a88ad113a0d0431e8243893e2172055c0050156126c32b892c81570014242824302560ebc15a80e901562c9418c8261006a07b4238842084c314fc44e8c8f13da345a01ac5a5062a078405883b304c200d2238c5690742320218cc341178d02ae2108243164a02ac18c43a383c22f1218ccac7147902ae05584208487001424280e906320ad42d28005074611c41d0849f10ba21dc42f81e10ad20d046408ac703da1da41218291151511c624f886e874703a418c82b5000a199c24f885d10ee21bc0f082b70ad202ac1d08c8117be317215ac0e9000a295c361865b074625cc15a8975093e31ec4398485119a33ec4af810d0936249464789190f5d0e8e32d800514ae1b0c0748d0f0cbe22c215ac2b5074502ae074830f0cce0cdc19e8089057e02ac17f42b58cb6001452b86c301d2121424d895f124a127c4398471119a33ec15a4471862a199c4e784710b7504e609c849b114904e63618d0f02711ba61a0863d821a0a84319c18f01c62a92238c2b701ce11c41188bdc8bf32bd44e08a98883f126c490431986320c5442e40998d8e0262209c65910b90c46187831084672e7440c422b8caa21ca074c005089608ac11980e90936003e209800e81d303a4002822b083e08ca1d8c5ff0761107e225841f09361b0c2fc8089112e06645e688948bf31a341988c470d5e343426f85e7096516ee5e680888b532e8450d873c84672d54074c005093608cc0c782330b5203a407645a984660014115844b0b7614bc452800f0b5114be361844b082606642fc892712522b0c1528bb1118202244e7830b0d1a14ba209c6c3082517e636186330bf21a3435786b109be31d46124633866217e22ddc2330256001411586c3089616ec31988a50b82022419e844b0d8604ac2e080890c7a249236dc01900221d6234dcbdd007206cc0f4463d8d86063c071829903a20d843b6873b0c7a230469f8485124118f633389cf06160adc2ae8aa68c670014115844b00aa112c361812b0b8217e60d180888b831a3419882b90d621abc68684df0bca0064008801b03d203fc17345bb8b760b3e16788a48b7708cc32d8c7512e9068e0cf81a317f916ae19b8d450d1a0ae465e83290d621abc68684b90b8a2f622d4cc75116908ce32f8232801f1b0c2ce85e9090a13041d485370a6a00f41cd83df09ca20ac58b800f1282079a119c005093e08cc002822b0d86112c42e8b6d082716742f48485139e13040078ca70a6d08ce32f823284c719744924233800a112c11982630546127c20945a38ed228ec35d85fb0ed6160c0b586db0bba2692297c0e7066214ba209c8770de6217a151c485001d098e002849f16d908ce002822b0d86112c24f885d08260c2c1318d2910ea290c5b6422b8cbe001411586570466118c2d1887b1136112c45c849b125a0a8c46a8ae712fe003c60242a38d8e0a8a2d1c49f000915961ef882a86f71b1c4e7859d06f50ee63c688190772119435e44d189a21db20c4c189187d15360d68c3689fb2bd44b344d18e2a1cec5f044bf956e2ecc2a944b1864606c40ff449d893606666948a42825b0664625805f0eda1c5439d8bf9025911ae3c08818885b2e9c3b08c0e845728d411584218cae260a115c22b000a195c24d8c751259107e32f887c8747112c02a4295854a0e8a115c005093e0a52103c207045618cc31a85e50c250fbe3368ab30dfd0ece5f980b081570bf408181ed01550dee32a889286db0784111427f8d5a143c345850282030f0427284df16ce32d4080416b8d3a1da43b7875f14761c1419286bd0c3e05240b5842b083a180a111c6c506d907d631b86390d8a16842f481830e9231620c1c6c50b4217a426085348283127c09ec49d125504e624d8926806700140198115856e127c4be866b04120c0408d89f90cae261413f80e713d631c2057c65712fd00ce1d782b7000a195c057849f12fa261433581151aa60b94577811b18de00cc17f41158a22)) (q (ReplayFast.packedGroup 6 0x11fc2ae887310de065c27983a103520e1466f86050c121e0c3dc8b090eb205940cc88e305c5066615b80fb01e611545ee87e7037e0a246b9835c83271244438818988fe1254437867f10cd06164ac8181892604ea0b1c49f027504f633383fa822b045410a813b022a0b2c019813c822b045434982b7059600cc436887910ea198c0b185911a561a1c32a88730a221544310860d0a6a202c22e89e50d220cd417141638d26124436589d5045504561658033022a000409ec49f0926256208ac2cb006621b443c849510ce1244438819709aa11fc43783a109e623b2075c5ff0bb6186c34e87e1066e2d3a064c0f503ca0b9203ac56d0ac22492019c0ab116e032401988d30cae261403a80ab000a01fc4c08101066202244a3891310a6112c4be80eb113235b469d409193821d7c51d8d0906461aec13c85bd0122182c39a87de81d701fc5df87690ed627043af8a3b0dba28b4684834706460c9435d86bd02da07bc2de81470292182c1eb87db0fbe135c04086d50dc203ac0c9816280eb02ac002807f130204041988089089635e444c836d1a7500ce0558879116e001406480330302121c055897d00fe2604002807506da045203ac0ab10f2001409e80ab10f20c2403a8c0280670c2405580050a7e00cc09e4181815605d2064c0ab116e02ac19e80890682234c43c80c902e905a63358209060901fe328807f0cbe02ac45b40ed916e03b444c410b831e11da062c3070cd63292057c307015e19b417082e31482153c09080391819029e346833105720ca465e8307014e0b841718a410a9e00e406283e6815f0c1c4eb407f8ca201fa053c30718fe0bea03fc1690a7e04e4231810b0156234c0028505068201fc05380af0112284c3b489c10ebe28ec1a48325135a1af40a4877d012102be0b481390156029c44c80af180619a4288858f03c2353c203853682d3042c05588d312fa0a8403f818f0682294209cc0ab12ca042c05588d300fe04341a08bd30e2204e20a9cba112f9042e03f80af0156029c44c810b05420c1c15b818f01c60da43b48a3b174225f43358aec82170cdc19e80890c0e32f206ec337067a0612053c651014d03460c7836881830cdc1a08d45197a0ae4346833101ce354c1948039018a3562053c005014e02ac46980c112ca02ac1a0807f054a063c1b4876d0e2a067c06e40c1814e02ac469834100fe0a940868632814f01fc0608c2b0156030405380d10112001403f81a301bb120c49540d19226214c4b2807f054a063c50980e3154a1da43b5876d021628ec36e89ab0e2a1af435d8bcf09f20ad4301844f07ea058a053c153015602bc03f80dd02a602ac42a80c112ca03441ab8355014a029c03f80af1226214c152818f01c60da455287690ed61db40858a3b13561c540cf892b1806163412a8379056a113a068c0ab015e1a340a9866b056e112c65e80d10c96144469d4161927200ec1734153815625f4060807f054a063c52840c1867a022406080ab00fe02bc0a9865101b905561758c3d0a9a1cbc0c440dd86621a3433582b70256112c601851101ba353c1738445088603fc65b899682a71944060866b015e1a3415b844b066e32f4068864b0a220452068c0d1089104560558c0281830cf406080888227004400d8c0c81830cdc0578331197a050c0558651015e1a3403f82a512fa17fc2b5818f0182038c35984c50bc1030615285cf0a4901fe328807e812312c4684407f812204540cc80ab11a602244298913128e030408987690ed627043af8a3b0dba34245168323064a26b409186bb036202fc2de814903fe1cb439786d107aa1b8c03f84d701d6058a089c0910156045446986151319030604880890156045446989471226214c0cc82a506c61da43b5876f13821d7c51d874f1a1228b419183250d7607bc13680bf0b7a052406080eb02aa054c36b86df0f32109437c85dd042e2e4a060c0ab022a234c048808903320a941b1876914761aec3af83250292050c19185bd049a270451680bf1a120c44561887906b2001432d876914761aec2fb86bd09da09b408181ef03da1dac4d58215128e244c42a88530c2a168c158822f051e06840c080a5014e1b5c59f82b5070e113a048c6510cbe06643b08769138202ac08a88d3015e22dc1988261120a2b0c4be82a5057228ec35f876f0e0a1db43b5874f0dba1a34002815b0122061c0af811312ca030406a82e718060376334851111162bba060c91310a61cec346861501ba03040ae816100fe131426686b30b9e29fc0b485771729044e27d81130df905a66218b8d0c35030608780c082bf27040b482f082b70cc415c868d032601e406e80d505ce07145c982670b9e0934359832d098a050c0af40dd8d1a058c0ad84c502861acc19685cf17f5024648988d30ed228ec35f89c101ba1da451d885312260ad44be88d30ed626ac048855d0aee25dc12a8379089d095628883310eaa14e465b814f15dd02463b6873b1886244c42988790ed228ec35f876b0e9e0c7c048874304aa1af46b384f9090e259212ac3cf0bba020412a826a856b133426b8d6684c3226443c8709116d05062e786b2822b098405582b502821d843b48a3b0ca2022409181150de11d860cc89888283194405588990cbe066414a8261000a02ac45b830900660502103c231040d0c9e0ed83268e17) (ReplayFast.packedGroup 6 0x15441458c5f0a6e14e451782c506b10e16348864a8693090c1af847f06f6299423f824306f60d7c420819d13b61da43b5877113a61f041a4437b924625744658ae712d50d7e23f826507520d041a2834310fe227446088bd104e232446582b900ca067416788cf0cc6162c288855105162adc517853906b316fc32583558d22202a167c4f3074215c418182e30352106c2148ca084871964333847f0752090c2c585110aa217dc16782f5831e29641b242cf88fe0cdc17a8317111e0b3c456431789e633846314243848611fc0c783650ed21dac3b6877113a61c5439d87c118260d2418b8890869328ec35d86bd09aa0dbc01086970a16258449085b919822eaa18bc923115e019414c8bac848711fc19b82f50486221c447889509e60e841fb8bf084870cdc14c818f04860dac08187690a521e9c45288ad116613cc26c42f5915e2244167c52902060a64121c18f161e019416741678cc6059c5de87c30d1e090a0b1c5110b16199c0b14295852a22542c18926852b15a42b588868497124404340eb938203aa121c4411af903ae3b48bfc81330a94288858b0cc601942c18785044e07140f684be810f021c05a8087037e000c0958099015622ac4a8827d006a067436581ed01d6022419e83650ed2270468488c7066a0e8a075c12b062a078401a804d12a2067413e85a505720b9426a80eb118e00c41a084a50cee2d4c5a880ff19220eac32280c315f503ae18a82b905ca035409584a501d60cdc1ab8365055608ae3b6824b0e2a2ffa075c3150a522d0409082ab19aa03fa04cc0870006026432b891f115625444468065033a03ac46388fb125e276c3b4876d0ee2270438a8299033a019406f806d188103ae14c8b630eda1c5439d8bac81330cdc1a080ab123e22ac4a8888d118e0194294819d05e9021e0df80030132022419e8087045603aa04cc08701320a54115c317048608aa18bc12b0156247c4558957006a07b424e848512aa11c44a74295813203ae0758295054702ac4464295890a0a8c055891f118e253c573895481d70c5c32b888d0cae255c14a849d12a9026619b8341013202ac46340998256199c15f834918ee0c3c04c86c70156247c4ab89550ad203aa1a4c349111a21f403f837b112d0d260c783170156247c455895700ca14a41528103161d0c5e363859d139e08aa0dfc1bf19ea19640df41d383a60952132cba7126e205c0ce8264808f011c02083ba819b0334233431186862da43d04255831e03843a68364837f06fc23f8311117206fc001896704aa226c18a831711aa036c08684910e7225c218bc3111172095444d8967125a25e418b897109e60c54034897f0742326c1c24255862224b40018967037e019412a88d50922085c4b8433f954604d212ac31112f222e418b8971125a259c001819d0afa019412a83370e72040c0e8822484ab000c0ce830b056e199c2be80650a520bf408181d103da095409a4317892206fa188c1bf0caa22c423f895f000606fc248896909e60c4467d8a628623257c00181bf0622224c2488969124a13cc5f880690f7225cc3d384d881d70a840754311924a000c032895f092225a40ce84f3042e298c46683370a520bd60818299161d07c61528b7115a607c210dc2170dd62bfc10d82f4860713bc26487a885c7142419f83ba856b22444478a5510fd0ac6456889d14aa22ba147c0fb01e60072136c8ff117a085c48142678afa1b3a130c1d1105909561e48716844b199c15b830b0a520c0419b81ed06ca26d4112422b815622aa10bc341021a32520dfc0ab157d00ce28985e2800700cc43c819900050686346833283131b1461341859a6222da0b2c5110b122b9429a841f022b00f41b840cd8d6e151a001c00300ae00ce0b28032805f01740174033800600cc42d80ab10da124423f887110de104c43d80cd13f6217a066c49508fe0ea424888710cce0c3c0298af710ee062443a85990412156450880cd198a1f9a019c85d015621b4248847f092a21c44378867022a00cc34284f310d2218c40d8197160621d43f1865d0ed22eec439416386be0c0a019c85d015621b408a80330826058c43d41158cce198c42f811510e9058e10a847f092a0ea40b1818519d621da0c2c49110e211fc43784f3092a219c1d482a503122b2443a85f70a22162c2a84163866e0cf41a0886110be0afc346866701420bf417f8127065e33cc5be8302806719744394003859600cc001816312b221e4189818082c70c5c436830b062e217c1a0831502c6216a001c2cb0066000c0c2819912b1036e06080da830b0594001c003059600cc4368879030a216c42f8341092211fc438886f034221ec0df86fb10c106fe0738d5301e61e7a0d0c49110e211fc67c886e830b217c1a08163892221c423f877310dd04561a0847f092a21bc58c886680070b2c019811502c62564249800282c7059408ac115059600cc436887910b6199c24a886702c621ec56e849110ee01a4438847f10ea19fc437416390b6199c15b847f0a4219540c980a910e504561658033042a04540b181848333124c0004163822a08540b14165893e000208ac2cb00660454436887910f6059443a8b7d10ee0a9423f849110e20adc43786f3032632fc171419381f603cc3f34165892221c4333886310360adc0c98877092a1b0451b886718d2))) (q (q (ReplayFast.packedGroup 6 0x22ac32e895281b71a4c18a80dd01b502ee05d80eb015611fc48f40eb8176030423f80ea84cf038455d40eb81d6090e24280b48183037412186830181099607089e10599090e1a080dd066216aa0bac3a90d1a0d0419b80dd057216ac06083290d861b0433c86810376161c64585570aaa172c14340cd919a197444e40bb8176033444388a5053234d2066c0bb01d6197459780cd1125046643e88b10afa019413040eb90fa099c45840cd8532344a05dc34101ba0cc443f88c1119216ac36186c10b0e23440ce84f3054a0b6c4068af8806300c44c284c701d600c449580bb11a60334231811902ea2564451834110a6244c0f082250ed21db44e08a3b0e561af435d84ed0bee0bc4177810308f607b413c896f0fba25f41d58605174215142a18479175626041db86390b423372112ca13000506fe2f5853c823300c444c80bb11a60d045b1876902ea256401880bb11a60d0451d86bb0bee2704066800301d624ac54e82ef12fa07b423d85110cd22cf42a9896f073e16240f88980819b00c405d88d312ca28ac00140bb806226142638031130a03ac066866d0176078418382b705c20b94193865712b203ec07987ce819b00c44c284c701d600c405d80cd075233a44be817512b2000c09581e1060e0adc17280fb01e61f3c101818f0766168452d8980819b02ec0758031130a0cdc19e8089057e033432b8959098e078418381bf07dd0336018898502ea256426380eb006202ec1d48ce912fa24ac0018965067a022415f833703c20c1c17280d501f603cc0c787cf03fa040c3d040bb8062033404488990232089419e80ba844b00c44c280cd011224ac001889900ca251c429891312ca0ea419e829904ca2efa08cc031019a022400188991256068c4ac40cd806222640668225059e02ee1758003031e00c44c28b630ee21f043b687150ed6274c3b48a3b08c624ac03289471226306c09b80bb0d7a05b408c847b0e1e25bc26a874704861a5a167c0311256000c4b283a900ca26144a3885312260a645b182658ed21dac3b68a3b0e9e274c38a873b0d7a1aec27c85f7035a0a640c780df161e04dc08386df04861a5c26d81590f3216f413542438bbe174c3cc41ad838e06b410f855d1a9a18f2112c03113b103360188899044a03ac1a18345066e0afc018892b000601941758985128e04ac14c80cd12de067416d8b0f0ed21db43b88a3b0e2a1cec3e08abb01aa02ec12184630cda10f40218c3d19a618f426284151621090e495894710a6244c4b283a909e60b3c6318af912fa04f42fb89810a222d12066c47b0199055634788f6819b0a64018892b000625941d480eb06860cdc15f8065128e214c0c78b0f06d6040c3b4876d0f4e272c38a873b019a14fc288866b02aa0c142ae858303da15444c0821f0c1a3274405843f08290336495897d0c7a0e840664225806224ac00189590c0222620dfc0fb05c906a628e894c81d700c4043cb43130900c600181bf0062021c4b880eb0486022411281a8849702ac4ad4243844a25c44b3824314aa2352121c97112ce13cc1d4892d0cce0c3c67482bf12fe298c115c3a109e6067419b82fd05fe07b4081846d0f5e1eac3d386ef0e061ee409a8509076a152a075c031113603ac112c0ab08fe256a075c0030062021c4b881bf01d602240d4caa1067a201a075c0ab12b625c44b384f3075224b4032819d01d625fc331858b0a22155c0f681a911aa0d040868a68835314442c5866312e20afc0d482250eaa090c18c4225872a114c659864a8353260c0b18337077d03ae4b384f3125a01940ce8857122e252c1d085710cfe2b9c17181a91306235420c841b085217dc302859d0cce0afc531819d066e30d425684ef06321ebc31786ef0e820a4461e4087806202ac248895a806306fc0018087049608940188089045611fc19e812b01d6276c53186590ed213cc18189c11192165c01a40eb867a257446580eb15e908ae19e80310256199c187847f01422bdc16285c713b61da432c8a3b177100c623f822b0256099432c80310607227452a88ac8063169413e803503c20c5415c86cb009a0b9422e803101e614e453a837684cb04ac4ae88cb0682043432c88af006a284c0f685fc845704ac3338c77061e1b2c23f80a115ee34ac674822b058a099432c8d6284cb067413282bf066e0d141a182ff0206196445688231142229445984f307420c0c23687af0f4e27a437787b9102604d41098c6300c23282162c5a503c2317422e80fb01e60ddc29c422b82561694333830f15ee028415f82c5115e0d2431f851306b20cdc1ab82ab031e038412a8365038a08aa1acc2bf05fe0bf40938c7f065d0d2654887f10882192c3478691101620ec17ac5eb0a690b160f08c5d056b03ec07987f084871a444f242258496021c0df800308fe0ea41218089067a089415a82f50cc60b1217ac33d06f6276c531876909e627044648a9d12c1089619e8225112233e444742258cce0cf41d48225058b162c28885510bee0bd2112c33d0cb20b140ce89db14c61db4279871512c224844568abb0ae2019406a8c1b18ba040c0e28224858b196449188af12ba25ac4848571056e0c2c0328667067a063c5098c1b1362040c1dc8529044a0c041bc8289038a29d410842438cb211fc1d48243058a04ac1af834916950b16331858b0a22) (ReplayFast.packedGroup 6 0xb405d8003042e02ac032895312a206740e9402d890a003a015c91f00fe24a2007c0bb0062000c05180a10112003c44780ab0231003e1d4802b0156003c05a802d01b603044ed80990ed22f2449040db8d8216743318caf151a1164405868b184d03062f486c10b3a030435685bb08b21e3a060c6c10c7e1a2434585651075026604c827900ca17a4360859d177e1da43b689cb14761cac63286bb12d617dc5914099915a25744ed876d0e2a099a016c059005a24844918be917c501664b1827912d900b60968be3005a2f2c3b4876d0ede28ec39d8705004202644b5400f801e124405580c0805703ac015859d0d8217a44e7826313b6036c3b4806500be01644e0836f12362454460426392ba232c0abc2991a7d036e0c7836518361da43b687710ebe28ec38a87c10d762f0409b85f7021a18ac192895d0832055c285402b81d6036c136802b04c62482136c9630df625b2015c0eb0b0600aa06dc0db042d03ae075800f8922003a075c52f092203061d4816314862f2c4aa40a18d1a028444780ab111a0304448819d18aa21fc33382bf01d61b0461384e709c2114447b84b281d7223c44884f3110e0ea444b8d0b15f2162c288855104da1ee2060c0ab09222232050c0a102ea0304075426d94762f9a060c4910d1a019406086c1184e13140e4c18f06ca1db43b887150f8204dc07088ad141e22ba060c0c1092204b40c782a50b0601940e68ada8373322c465402d854a160c03288ff108225740ce842703e22b544f88adb070200b406c81c90bfe105a075c1b9114903060dc88b481431a340958331057201cc06080eb1242085c494892301420a9457f88c081d701cc06083a90256036c0508d6b06f6322c075896315ce25ea060c6c3059214bc3588d0d0d5e137c2f38808814702ec01880030182028c0444119911a124414340a3823209b40c782db01461da451d865d12be2f944b442db915a1bec45740b5816a22aa167c06503a50a5621384f3098509b608c849100a905664af865d1159046608c81591242124437d892284c70a9424889230bae2f920acc26302b209b44478287912209e60ce8bb484db01940c7826d050e1bec60d810d119509b60c786c10cce0c2c4e7855d05320a520acc26302b2223c44b889109e62f940ce832082b3098c68a802b80ca063c1678adb06d20cfc3b4876d0ee228ec38a873b0f821afc09b8bad044e00ac136827917822d84086842b0dea25740ac850a859f0a9468d82a78df6258a14ac4d106d10a1e0e9895e84f3225c4b188d100ca04340c78b131459098e24881198232085a121c0ab12a1036e0b180ab111a253c06d8950842f02ac48f41d780ca063c0e9c29915b224320b1c0ab12ad0466055888d12a601942be888d0712254a060c0c102c603040c7811919da06e60e6825482c7221c45281d3124904b645688af01b713cc0ce83be81830304346812b06620ae416480a101b604b43608d0d0d5e1ac40c785e509c2006400884b3003621ac3c48065021a0a6419f412d8d1a0cc406082c902560ae405080db025a221c490892912460a9457f412d8d1a0cc406082c902560ae405080db025a224468d895d00ca04340c7833e825b04b444b896300ca085a096c33b025a3154447412d833a019415283bf15b613cc58d40eb9a160dec561819d19760efa06dc8cd10fe2304465857d00ca067413040a18cce0c2c5e2867b01422f740d989a88183015409580c1015622344a788c7123e043403284a5111a04ac36185c112ae063c152833e81830ae4198866706162f1434d867a817700c40018337067a0d0404480bb0182036c121868d0156075c06580eb11921244465819d09e604b43608c27098a341c0708507022e1f140e28753059904b61d485a519161444548816681d702ac0eb868d0256199c18782bf1566307c17f818f0206049c0708131065e1c4c12c899f022e071416640cb918e02d43618c768183000c018833d011202ec06580c108fe05d2065c00300620cf404480bb0d1a0d0409580eb02ea04b443f88c111920c6c0b188cb09e6032c468859d0d8217a46138a3708b218e429a4163800600c419e808901d602ec2488174825b0cdc1a080bb01d605d4131868d0cce0afc248812d0b3a1b042f48c2709ce138422c84510a7a14d40aa81b9102104b60c782bf0cce0ea419b81631a1604b4494896312f625b403284f30742038409b8cdf0e2104b6685818f06860cdc152829504f2246c478892101c2344c5bd8025025a07243b68b690e2a04c213cc2a500ca316c56582a5031e2574481896b01c2344c2ff82a7004a072418842638d1a227433382bf092222bc13186c1184e139c270845102aa2e3a131c3a902c62cda0bac0ab111a22ac05a800f1a6e255a075c33102e902ee1a080bb01b603ac121c47f0cca090c44e88ab061e01fc02988b481d702ec06d8341066e02ac0eb80eb04c508ae4638c7b12ad075e13c88aa81d70cdc1a080bb01b603ac13c8343050e12440eb82cf0cce31ec11542cf8cba2332115c34111a2258c115896c850f0cdc1a080bb01b603ac13c83430d261b0c36081d712c62cb4468866704570c3c15f8069045625ea0ebc18f05420dac012876d0e2a038468981370262075c0e58061120e24ec5b4895e84f32274333830f057e014c0138b37092222ba075c0db0156)) (q (ReplayFast.packedGroup 6 0x339c26285070f8a26c460a8003033a13cc28387c5000e26c419b834111a60afc195814302ba0dac0708299116e016444c4041801e00944b78003033a00b449589650752251c4898031066222dc4fd80e111a603b4674897d074218b42798055074203840ce8041059a07540e5831080ab0674030829f085201e40ca86f90f7d01062798cdf0e9500960208025001e22dc00180e1031e00b41d48965006203b41b282550ed2071451d8bd30446014e469898119d2054a012c00f0682234c02088b7000600c4070818f0d1a00b41d489651256251c48980ed19d225f40128981030617a411186c50e92078c4d1839a804b03840c782a11a260dac01281cb0ee20c44030842b00f21bd2020c00f00621a34016892b00060ae41988101130204e44ac84e30d6632dc150814f15de039c17380d5031e0dac020876d0266226201ac05512dd00b600789771a0a00b400789650062014c4b7802912b20164198803480b3000c0398a5511a5014e018802d001e24ac0018965128e214c489812b00a6022419e802b00b2063c04c88d3021a2c0457a8293053e1d5c3ad87630e320c8c1928135026209440a280bd18f9026636284e310aa0adc1838099199a0b9423081df073a17b458b8433040e0bf40be82ab19fe0d7204cc307056e1b1408080fb01e60b7c3e78521040618e431b81c30162268c2e2862704b6328c120405980a602240078059130101ce15b830703510166007833d125625dc2ba88531226000c15085d9031e05ac1b34053806200b4007800305720cc40808981027225640d482a1031e0106007896500060c1c25a88d2806b1bec044402d801e00b4001812b095100b6007892b000622644bb802d01120cf40eb402d801e25dc68280310d1a003c01584e312ee24ac44c857d000601941d4896502560cc415c81010d6629fc4c085b50b9e0a94016897d0aaa07b411380350e6e1cfc469403592fa215409e841f0aa226a43228c1108c222fc312402d8e7a17fc661402b9a76003e015847f006a00ac00780bb0062000c1d4809900e6010404480530d82036c63d82b1005a0164490402d84f200b202cc93311fe21044ae88c912c206744ed89ff0ed21db40fc81fb138228ec12f87150e5628b435d86bd078618142a28bab15fa01841dd40538752016405080c100a60a542fc88ca80a725744648053033a27fc33181ed15ad02861d48ce9019a014e4ae896113b6278c091404187521a3402980a10d82036c61384c509ce13840c780c106ca07243b4877100821f040658a0f17a6232a065c8ff12ba23244b0886b0a0e142c4ff85b703f62eaa050c053014203ac2d283a90196198c2888a91170e059a065c0cd01430ea44b188c901960a843318ad703da2712029c3a90cce0c3c6748053019603340508928819b26243b4877114761f045e8819d09e62a1457c8926819724844ae896312c20a840ce84270ad217fc1c04099806a003c05d8031000601cc04c86c118f6032c158402d805a232a065c0cd005a056204cc09900d20304065896301d725b462a88d08183030446040cb80d20564065819d09e62be43dc8a3b17a62f02065cd2d12d103064908c55124502864b6897b09e60e8466f8ca8813327cc696865d166d01ce248802a805b04340164035805611fc018800f0056124418a80bb000604ac1d480730b4a09f401a81e10d8207b4026811701ce022404c80a10cc603c2050c1b914e2342204cc6670a420b12039c0030062003c0158491062a02ec03986c118f62b745be86370132022406089210142248a060c0cb0df624cc47f884112be23244b0856313b61da43b689c10ebe28ec3958d09145a0c8c66086bd0d7607e4082825309e21514056cbab06fa0eda04cc3311aa6116c35840738062003c015849100e60264136808881330c54692828f1aa501ce018800f0056124405d800300e6022404c892112462f940ce8a188143315c46040998922030404c853f01961bec4af8427033a1bec509893311fe210446484c30ed21dc405084f114761f041d286bb13221dd405640cb92ba297c46540c1875202642cc844c81332ab42ba85d905422e04642896a80e7124418a83311a4a039c28e81df187209c414a878880ab109c261402b80560154055848501690156015800f017600c400183a9015602d44a788ab0d8601540658af513821da44c4816303ea060c2f4822300a600f4260822d07362b5c2b2402d831e0384535402b801e00c400183150056108413e81e10d82039c04480ab12a2255c016895508462adc5a986a700760ba2016c19d054227d2015c00f017600c4001802d00e6199456e8099005502862ba842714261da43b684c313821d7c51d872b09e2342451683230d760edc08281b10bf60df204cc0ab12a625444ab8575013101ce001812b094900b600780bb0062000c36184851a1e085c055894f12a625542d48a5f0455003e00780a1001e11fc0168031000601cc0ba40a3815602d2039c02d001e199405d80310146167436085e900e631a44e7833105b2022455b80ab118e35e44aa40a3800600c4007802d090a02ec01580a30112068c4ab8951054a160c21381f1033a0e041cf85ff14862552051c06506620ae4055895712a20a942c189f1033a269c56d402d805a003c050c0ab08fe223204cc5d905423212016c00f08fe) (ReplayFast.packedGroup 6 0x167c2f486c5098214d41bc867d007a040421a86350c560a04148800301c6063c0bb818d06da0cc416c8361055e1dac04a80b313560d7437f8acf04fd00c60078d3a805b295423e89648053003c5af8029001e2614001803512de0674004847d12ca13cc3e8833d0112003c01a896f0052002423e896509e600c41c7898500060674364885509aa277418b87b90f7617dc3d389d308d21a5c08185cf0bb626042cf853d005a063429a862b03ca03cc43285130862203c5b340358012123c0144031801e021a016c18d15de35a43e7402993b2003e00484890012125401480ab118e253c001800f14aa090a014c02d00d200240168667061e125400185af005202ac4aa8031049628dc24d81630486028c2ff819d178a19ec1d18a7912a60a84061855f174900c6004802d092a00a424d80a30746348a016c009092a00242448003005a0a8c00780290486028c01880ab129e231c1a0829915fd00c6151812b0cce0c2c5e280dd056e19ec5ee8031036608444ef816301560a941e3894e805b00242448009006a003c01640358012125400180350156253c44688c706820434007821b048500d60148009000604ac3338bc506160adc33d803917ba06cc24d80ab129e198452280c3097500c61858667056e2f7404f828917b614a2014c009091200a2016c495014500ae53380888053002424a800f0146003c121800300520cc40448a670156253a014c009005212541254029801212540048489001e000c055894f12a202d42798a55033a298c46383370a5227740818a02801f126c004c0030062003c4898853128e24ac01288b7005600a40048089067a01044b7819d13b61da43b5876d0ee21d7c51d899f0e2a1f0419283230d761af41e1802d0b7a09dc2788bab0a16131401a81af059a197406a8d5d12ed00d636a84d30f2500b606c80bf026100ae0128333001300c40148003001e009445b800910aa1a340c780e1005600b4020896f00a6276c12a876d038a1c540988103006a26042d085e919261c9c29e8ae50c8e14541cc83ab181a11746674035801e24ac001818f004a22dc070804112de014c4ed876d0e2a04dc03087710f821d1c3b48a3b10a6244c01a899109ee359a029c00f008225bc016802b004a22dc001803101c2063c3468009005210f449583370682234c33682bf0e1a0b4c47b897d0756145402989810b4217a402a812119c61f3a02ac2bf0cda0c1423c8c7f1abd014e29182a107610106004847b005100b60078025030900ae0078025116e000c070818f01d900a60078057004b003c4958853122600c4001802512de0674015802d008201cc4698341005225dc0f0805301122ff43b4877113821d7c51d87c11a120c8c19286bd0d7609d40a184ed0b7a2eac400850b196e131434a845d08dd014e34682b919ce0b9c1f8845f127100a60298089001e00b4015804100e6234c1a08215004a25bc495894710a6244c00182250ed21db43b78a3b0e561c1435e8b5709e200a2029c00f005a00ac02082b9035200c4346807311a60d04001892b004a25bc0ce885510a6244c0958c15034e1dbc3b887050f822d5c4c08053098a139c1f885070a1616dc20c8bab04de116c17381df13f208f411b823b010a0e2c05b814d0659014e15c80310d1a003c016802b008201cc4698341042a000c012896f033a0f043598b47196a18a40a7807705ce0354156402d801e00ac012896f00060024231892b128e244c018812b11320104016805501120cf40294055887a1a3415c8ce707e20554336831d0a3a2bbc170402d801e24ac001889900ca00944b7819d12ee15f4130402b8006003c495802512de0674018800908c6251c489833102ee02240158041087a30543b4876d138228ec38a8053113200b44698d09145a1af435d81ed020613b42fb87dd12fa0eac51c8479130218e46994053982a1da43af80550eda1c544e08771033a019414c8ab901be01b458780d7122a014a02ac1450649014e58580428083003c012800512b100ae0078031066202240bb8003125600944b7819d0012251c429891312ee00ac60a82cf0ed21db43b7877111321c5439587050f821d1c5ab802d0052234a016c3070cda1e9406a80fb01e604c43e781030da500a651d86bb0d7a27040488d09145a158c66085450c0a07e408280ac804b00c4004800f004a04044c0807f005100960078009004a00a623d8958804b0094007803106620224495800300fe068c4c0836d11310096004847b00550026007803100062594012808914ce25bc014810100122602014c029004a0cca004c009004a0224007833d005a0ea44b2800313120a845d8876912fa2f4c67488d280130094044800f005222dc19e83a912ca24ac4298913000622640328bbf053207346658ba90ed21db406c80e50bee27043af873b035a2bd41918229043e00241278393040100a60128089001e259401486fb12dd00a6001800f0062063c0128089067a00b41d4896506ca1da451d802911322f4c1b6805280530094044833d001e000c0c783650ed228ec35d85f70eda1cec38a8031005a24ac4b283a910a6244c0328299033e037c0d68c1b026e2c044ac810701aa138c0048733005226040c486410d12356a014cba1135a160c2a64025805a003c001896500621a34012896f0052067427989590082)))) (q (q (q (ReplayFast.packedGroup 6 0x194c412816702d7193c425416786620054009800b0fe2065c5668ce682c7215400a801302c6138c24980410ca6063c41280e706621ac432786c510962144529806682c70054005801302b700b433041559052199c42a81550a9e19ac058815b060e20842b78a0a82b7053442a41558a9e199c42a881d061205363298824828b19643ca406b80d610ea058c0b1000504f6032826481632d6c0a68155027a25fc19880b1001e25f4467816301be05144b586c512f60d04150836300aa1db44b98a2102b505160cb8155027a25fc0b18035001e25f40a285ef14f5051609e897f02aa058c01a8167001e02c43fa8145087e0cc434682b905ce2a54299803d137a0e74169847d0cdd051609e897f02aa058c01a816706621a3405888cf001e25f415c80fb01e61ec40b58329066e0d943b4876d138228840a2864f112a0bbc4b981d903da1f620b5c00f12fa03ec07987b1027a25fc0aa8163006a07040da816b0bd229ea0b5c13d12fe05540b18035001e25f44bd85f115e2157436c8b3282c7055409e897f0d1a0cc415c84e109ce1fd40b180fb01e6359412b87b082cf04f44bf800f12fa179c53d416382aa0ae409e897f06620b9c007897d02c6078453d4163827a25fc0aa8d5309c6003c0588001063905560aa800282b3167c50b415591d205544b5814d0c9a25fc3278973092621d40ac815b8ce6123c5958b3306da25ea0acc7ff136202c446783391425055605888cf11d219344bf8339127e242c4268c150ca21da43b6895513821d7c51082f105de19cc08181ed0c9e1574191832512e609340d88143028e05240aa8a4b02b2094c3ec87b1003e0e6407d89a512722a541f687f482b3191c15d853907321ec20aac2bd0fad054e14e8aae828b193c4b985e903e625ea05fc2b702a21a3465e8329015e33cc1f040b1801e25f44d980bf005a255405880f3028902fe43a80bf12d6124c0a640b18162053601689548163003c4be80bf12d6053406a80fb01f21ec443a818f02a60c1c0ec8203091e21d4058855d155619cc08187ff05f626c437783370a81054e007897d029a03e443a80fb0f6222540a98a7b0a2a28243b68a210ce6157436c8b2a829b003c4be82b7029a21d418482e502a7292c53d414d827a25fc0a2c14d0ffe26c40a2414d801e25f405f896b0ce6193c4b980a9091e2caa0a2c18f17fa23a419887290fc6225209ec00f0c9a25f205fc00f12fa26cc282800110ea06740028955056e04f444a814501e6110405f89610df623a4198868d05ce053450784c50a6626fa0a6c2490f8902fe05f87c6828b003c4be8505027a00144aa800110ea067453d8895001e25f45258617053225ec57485e90aba23f4595413d801e25f4282800512aa0c1c09e80fb01e61ec40ec8a4101ce23a437d89610c9e19b41938972827b003c4be80a914f504e618482b7002e046c38d82fe80e301c42cd82468267144455a412d8b4e35a2093c1c7039e2692090c325064605140a38b648233194c38f4117854219cc3fb861e822711cc1d4410b8d1e0d52083c65310b90406329800281e32f5c33940ed805a21b2075c57f15d1039627089a0801f19c400740a9856e0c1c05440e3869a0c8c13b86ba81c318fc289825d04b20a1419540df8d1a1ac206ec68f1ac9036e0f281dd06e903662b7806681af0adc1838cee819b10742158d66819710fc04c40c1858e088205fc47d075502f640582f48177100c2f940b78b42091a057c2bf065602bc09380a6816b11e442140ad984a2e442f2897480df01bc1e540ab856e3324183882081471d242f787548143239419c88ca81330fac00c81128123079417340878a5614da042c38d037d01de00180738c9a21ea036c64d000501664a980558c9e000a029c8b3074e22b2020c01300161f9a018cd41000500b63288002805715240014009856e0c244dd4003801e00ac469800300620024020802d12dd00ae004803108fa003c01588b700060024014803100aa123c4b7819d071e251c42983af12ca13cc07080ed0b4e014c4c085e90a7a071468982cd04aa0a7c1498751068a1bb43e0805880a703840ce838f0542148c689876d0ee2071438a87c1152604dc28483ad0ba900ae0078003001200a40188055091e25bc0ce844b056e014c039889905320dac3b887c10056131427383f1141e0f644b288a30cda23da015c00f00060024014803100aa123c4b7847d19ce2594346802a80a7000c0958009001e00a40188055091e0e3c02985e90b3e14f450b82df0a260fc46364069828613b440040598f36016202ac00f12ee010402a8d0480b313cc2848213085d0156029800f12de1854001818f005200c40078947122600241d7847d12ca13cc37d8089066201cc44c829903a20dac3b4876b0ee228ec36e874f0f82056c28487470426141c21784c50f3a00d41ea85cf04d216f435c4053801e25bc4c086cd001e00c4004847d12ca13cc01482a10006063c029810b14ce1dc404487c10d1a2cd428340538052003c0bb833106ce2fa404440418062123c00440358d1a0cc435940318052003c00483af0006256403f89810062147c2f4859f006a234c1a080050d8a10d431a862b05220a040c783610ed2270432f88b7031a0db444c820f15ea27241174035801e2564002800f12b2358401480310012003c4ac807f1302) (ReplayFast.packedGroup 6 0x409d88710c9e25a4448867112e2092c457868d0662339c2dd8a090bce144c3b686af14421b340ac899b1245024607a8090819317a40d440a186120adc064400180022f540508871005a25440de847d04bd06f612588af03c2028443881bd0ce221c40168951048a1b6412fc92304bb15fc514424592e2092c45786390c7e191432385130a2a09142dd825d08c1028601689510ce225c412588af12da0284327896903c217a42d0853d04bb0e3c25440a1849622bc4b68971014218fc12f40a1849622bc12e8307119625c4130833111ca028416c8871005a254421e896d0c9e2ff44b487690bd21684019875f147614f42dd832514da3004405426184c2092c457802d12a2099415a8bef05cd098612588af12da09844b8426592e2092c457826512d909764b68971049622bc12e82658c9e25a4131c5151a6509764b6802d12a225c412588af056a097417282618c8e097e6998bd484bb092c5f788ae84ab22442b78901071e069a026c689009a05ac2e64121969a0482128c16704a107fe6848a2d03fe04146044251819a0b04325424b801e335a0b6c16d0d79092621e81550c95036e27384e11845002e00580da822b002c08a416580160592123c00b1005074e00581d2839f002c0e74245801626a2121c00b18d5090600582aa8477002c4074237801623ca117c00b06e108ae0058376844b002c1f2422380160f9a110c00b06e9085e005883082bb002c1ed414b8016052a052c00b014904e600387e70002124c0ad400780160f6c1f283e7001e2d9c0038138814f26c435040078016085c016866104421ff43e087ff13620dd41bb83db07ca0f9c0538007100616ec0ce89db141e2ff41a087b516e61f0c3368d4e800f002c00389b107b60f941f380d5031e2ff40ae836516e6050c19b8cbc814f002c016866104421bbc4d883db07ca0f9c262880301aa063c5fe836502622dcc19b834102061f0c05387e30f15037e19880de827304e433942218ca61eda10fc29d0c3501be2d6843700dd086e0a680cd02c6024a10bc64d0fd104e6005855d06e20f941bb864d0c9e194c3f487ad0f6e14e429a8c250b02019a05fc53f017d04ce29f8138816304cc058407180e202c2051c0a3016108463ee80b0841f0aa4058420d951a02c20b4c169016105960b280b0818b03140584027804e02c2105cce90161082621180b0840f133c05842059ada02c2100c28b016107ee3bb80b083f309cc05841f591ba02c20f8c7310161075e50e80b083ab1fbc05841d3929202c20e8c70d0161073e38580b08397231405841c987c602c20e3cd0f0161070665c80b0837f14fc40241b9969202c20dacbbd016106c63aa80b0835f32ac05841ad995a02c20d4cae50161069e65780b083472b8c058419f989e02c20cac53f1655062654980b0830b2a7c0584183841a02c20c0c205016105ee10580b082ef0e9c05841758c1e02c20b5c60d0161059e28c80b082c7082405841558cd202c20a6c595016104462c780b081b314fc2d840cd8cd602c205bc58d016102d62c980b08157156c058409d8aaa02c204dc5530161024e2ab80b0809f1544058404d8a2e02c2025c5110161012629f83ac808314fc309403f8a7e0eaa017c5890161005629f85b28017002c00140138ffe26c4524400b805e002c3398093013a026c3288a730c9a2164327884b0ca6209402780490026157400a838f0796123c01f885116760ff42c08067163d00fe2ae85e9195e14f406c80b0802b193442c864f1096194c4128835165215fc2b688511ada213a005c02f01260274327884b0ca620940268049002600fc159800b1042019c020400b8c9a216400a800b0026194c412833111b202ac01f88510672291a020c2450aba19ca01fc0ab002a004c005864d10b2194c412833111b20ce404d802f012602743288a730c9e212c0268049007e1fc460a81970ed2012c41080671ada16840588041048d012e055899b09ea20d4427838f195d00fe327884b0c9a21640178093013a026c3288a730ca62094247836d165219ca017c7f314762704327884b0ca62094055804d0092004c1a086bb0d7a0bc417785f7009600bc0588a9d1742208403380b710a100be0b687fd0e0e1fcc51d80ab009e01344178839007e2cf463c858f0b1a210c2ae8589104220d427c811108ca214401780cd0775012e51d80ab06821aec2fb8093013a026c3288a730c9e212c33882eb0082213c63c858f03020c72020ca3b01561af427689c10c9a2164327884b0ca6209402780150096004c54e8ba11042019c42883131926010431c864515ea02d2055c09d0136005441480ab063e0534333885506ba0cf42a78653104a0c24183804110423114414814d0cd602c433388550ade19ca0a6c0ab063e20a404e809b009a012c1ae8305056e040441240ab9052027404d80931642055400181670156012c00a82bf0006027404d8093009e1a340168a73087a11ec23c817b09fe0fa412c832d06620532055c04b009a0054009800b057e0c140018337013a026c049884300da21640b18041005a29cc329818f104a02ac529885102d613142718cf70fe105ae01a85e902d5058e025804d000631bc0a641559052026c049809d1642199c336885502aa0cdc17c816302cf193442c41638c6e215400a80130016210c0b187f109e6)) (q (ReplayFast.packedGroup 6 0x6c603685e912b501c602581e1062604ec0388d1d030219820c6c1c710da0c2c25089590062012c54b802f059614dc0d8818d03c20454156806d12b60c04012823d11c20b1437d8447129e04cc0fd430b800600c4025802f061606c404383ff00da0c02185c5e90c21071e018830b040a256c0e3864d12b10c2e446829900060ab41308c1886070aa4142880885eb07b41cf80aa828f051c0a482f48603000c4ad86711a7a005e00b8c2683af03340eb42fb867a291a156c2ad1a790be6154828504610ab61568611004a09e410342ad805e0a24326895b004a09e405182ac84c319c410a855d0ade16042c28d1f12ae247c0258a9704c20a2430882ad804a09e4613827305522022130c56f0ce2085468f804b0b0a247c2c08957152e1574326895b0bd219f40d886531156063408a823d11c20cf45df87691476008435d894f0bee06e211ec8ab066200d40a782c4845307741b941f5897a0ab20d1c033115104ce15b80cd0c9504861c78271152a0062031c5f7009d0096007801783ea005c031802503ba015a031c1f5002e079402b40258d121a2c118815d03ea071400b868d0c6e18fc001810100ba0854012856f00c600b44708299177e2ec43b4876d12ae270439d8a97182e08a448f88c700ca04cc07640638202005c0fa826100bb04840f0802d1119009611e86890d1608c40d1800303ea071400b868d005a20f447d88e1123e0cf42c28299177e1da43b6875f0e7608a4031805d0049048601688aa804b00940904127804a049a17ac02513490b8e0128c348087009402142dd804a285216dc0250ded0b360128a5c84db00941ea4267804a2452132c02515f9098610a81e684bf082c0b184750751075e0b181d684ab15fc443423d802e1a2c344851f0bde2e4403f880883eb000c0fa863f023a17bc00b868d005a23844468c930162255c1258bb083eb047431f85ef002e14dc2ae868d005a30b208ec68b0d1208c200bc68b0d1218fc405823d023a1a24345880b0c8209940fa84e708c20954001872103ea139c344868b101609943208461002e09560ee80f302b9005e0fa84e7002e1574344868b1016190423086730ffe1d4c4d880d5038a0b34346879683eb1a24345880b04ca006400d8138802f005c08e86890d16202c31b86410c7e147c29a853903ea17bc5c8869f0d320714259829d08c20b7407c868716ea1c9465b4017823a1a24345880b0c7e005c29a853903ea17bc13281dd04a9005e344868b1016190431f825f0a76099400b82610f120064273846101e603f2130c25f002e18fc344868b101614ec0ee80fd8202229200bc6890d16202c31f853b04ca1904130801703ba006c27380fd08c1099634586890c8200e400884e708c1098634586410d1218fc405853b023a0954273815d08c203cc0f342558d161a2412a425f823a1a2c344851f0b9e17bc5c88019003600442598789053a02dc13b847d0f6a13cc4dc411d8d121a2c405863f023a14d429c8a910bde17a46978254823b1a24345880b0c7e047411ec53b0bde08c600c801b002204e208ec5a1022216940f181db046208f40f0811c84ab006409c411d8d12047427383f10ca6307208ec55d0d121a2c405868d0c6e190432184610006194c44f88b50f6e17fc0618301113a047462640fd892e03f20fac68b0d1218fc29a85390bde06ee00d8810811f078468e408d809607840888536805302dc0258a16804b00944a5864d00520096012808d052a0952012c003004a1ff43e08264804b009404686730ca215b4497847d123502360478933011a1ee4132408f9266000c0478651125d023e012840d04ee246c4c98ba6811b10342058cde81170a94392402580aa098448d8267114e0f4c1e883cd011e023404586e50096009434581bb1112000c0fa858503ca07741128447057a097c32541f587a6022c04783cd07a2023437281bb1112098448d80c91286160c17141bb84c2246c13388a703c2081405889430b9e000c206840f081215fc1c1402587a6022c04783cd07a20234372804b04ce229c01288890222078429c80b10802179c136402584c20f4c045808f079a0f4404686e503760ea40aa891b04ce229c012858505c6250c0d380c9007a077409c82db057a11140fa41bb84c2246c13388a7004a06ec4a1857f05c70a84216425f819a230c08e825e8377012c13388a70bd234cc0d3802f05b608340b5804d019a06ec04e42db90160952130c02d125e1034205849708fa09dc434893307ee098205ec3dd017902be0a880ae828b1a4c0a242d98a0a128a169c50509550b3e28284a68593141427542c58a0a13a215ac50509510ace28286cc8563141421c42ad8a0a13fa155c5050a01000628780008553137c00042a389ba000214ac47b00010a2e2438000851310d4000428788660002142c4e500010a06286800084ff124c000427d89c6000213cc6c5000109de247800084eb100c5bc427382d62a3a138c5e7142d09be2f781a284db006c00c80110ecd099e0078653128d09960cb8c0a84c30674605425f86821afa12ac02d125d092e1508956848b013c0da85bf0361083e1a5820e837b0adc18382e480030004007864d12dd04ee2d38aa8800b012c3254001800600044488971000a254409d88e5067a2efc3b68a211336248c3398a4704aa25b209dc00512a2) (ReplayFast.packedGroup 6 0x19c401f82b300da21ec2f4877e80e717942f68230807f000c0398003007e00943bf403f807e040442e403f81da09f402a8873018221dc001881b10c600fc2e785e70bde08c415084ad087e09dc433857f00f6012c099885f068219cc08b869d0fe6107421589c11476180c0b682f080f7000c2ff861b13ce1f9201fc0ed04fa015443980c110ee000c40d8863006a218419e82a1148e00fc42d8819102a07844d887650e0a02c41b3807b064a0c8c2ff8567030e0524129824f0c3a1a741f982cc818309e4613408d887a110411083a90382035a03bc08d00a601da046c00300e6000c33882b301da0234053c17903e60392046c8770006041c0cb800301da0cc40f08861054227d40c480eb10cd01be00181070bd203b419881e104c621840c9833d037a00fc42f80a71031014e42d806f0bd2014a037c003036221da01fc0030d760094076803f00e209e443b85ff148e023442d403f8d7a13b4076802110de10f402981e101622e8443b8d330b42098c31c85130a7a064c405838f037a200401f812480a703b4001885b05322ba42b785850052219a024c00f116e19cc2ae800f116e193445c811900ae012445a85810afe159c43e88a5009609bc029813b04e2032c6ba82768093003c45b8119004a015c2f4804904f201c2024c00f116e04642f4802500ae157402488a50ada161402580c910fa2c740ed87b70442074444e89fb068222b40aa819704920b1c44f820f146101262f480250aba003c45b8029071e05642b78a870a7a145443e81e30f6e01245c784e1152a08f423e8cb105560ccc04f817f04b20302024c38f0bd200a42738a8108fa0124037808280d7000c035818513f620dc10cc2770061061603681f700d6118c00185850ce215740f681850c4624b41d4809d02d627ec13c8206830b01ac0018581030a086410e42298ca622d210ec02d12ad08664fd8276835b00b44ad418583ee01ac00189fb04ee00b4156406b800616042c2855d03ee07b403581ad18a201b4049892112ce075407a4093809605540c28093125a009406481a7007a040445281fb0451081e0d38207002d06b62bd883710e6122c4af406b83ee000c0f68219043a19342bd8671042a01ac41b895f005a11f468f406b8b0a1604338855d009631441158155030a06b4496802d004a03240d38d1300d6202c452824909c20b5411e422b9242259c01681d500d5081e6b8820683d706b40b58155075202720b3c16704550516007814480a70e3c456805302aa07aa103c025040d072612f8163039107ae0258244836b139c41f411d823a01c205fc331017d051e1928b4d028d01864a282b0802b0adc322863b087a110421f800b0a6e14ec405838f0732088c1d4801502f601843ec40cb804a033405b804b036a07ac065800483eb076c06b41f38d1233920b7c16f08c1073e336811e824b049423c418b8d1a0094473416f887a0ad2055c18b06a602aa0afc1910dcd042630282cc815704240af84f702dd01862e480aa80b7016c030826480c7173c296852700c618620bcc0250d61056e0128004814b05cc052411f85821fb2077c4f304ed035e28a81f281a717bc2f3801880130bec08f848b0902002401f81cf0061002617d848d0902035c00482c301a603bc02b40d785f6047c3368481061a1b4c0ad82fb0902123406b8056818b0adc062400980060bec004848113f9034e145811f088a034c66c817903e90bee0018101115a2e6c05480f901eb00b44a740d781ea035a16cc8b50b4222c2110c4410441026e0f6855d0bee150c0aa809a85a7140c000413b83c604ea167c025047a0acc358423d8bd21aca0aec0f301f605720fdc2bd111507be17882ef020a07bc368409b8096026a0f9c5a70db1071e19c8a3283730784019408f8626023a038c27d0d5901ae1308958809f27f4009c0030c2201ac19880130496255c0278bb111c101ae00186110006004c4ab804f0ace00c401286b10d5e179c5788302809f000c308800300d6247c0278071111a06e414281c70eda28844cd41b980620094001801312ae1ac419881f280e300c40098957000601ac48f857f00960784088820916a200ec05488c704960d04513406b809e00c40258003002602dc035888d03c201c4058886d0c2200942f3824b05f2063c358836b06621da44708a3b067a1aec2fb81d70372231c69f894e83e70bec470406b809e00c4036895b04de01ac3ff89b1038f00c401281f30bce202415486b10662071a0f9c031047a071e5df88e080d7000c00981f312ad013e001801312ae00c40258671009e0e7c0fd8177123e0b4c2bf8427038e22340f08111062602c429c8b510b9e0de403583b705222e7a0c6c9cd031907ee33883a9059e01c40e3888c809f000c338803103f6223402782cf00e20b62027c03103f622340f080b1009604440098155009e16fc0da41fb8006004c0e3c9570363160414e8ae8831b1e8c1bf8660802700c416581b10026167c036895b031a223402e8c930a7a0f143ae418d831a238400182611851063601881b1047a071a009c031000606c40c6891f002622340fd88e10c2208f601283310d5d07ee001856d1851004e001818d123e15b401881b103c2168429e80330a6e06fc32383f9073600ec37480a910da231c0098672836306c401841c780da256a0c6c031031a))) (q (q (ReplayFast.packedGroup 6 0x11ac4468031000619c4027803f000229bc19e86bb024617dc088804b03ae0a840a483630ed227041078d0902aa07b404e83a902021c74455401792b6000c18f8087111a01641198003000219c40278a6f067a1aec09185f70222012c0eb82a102920d8c3b489c1041e28b40aa8016810f256c470833d0ce2013c0358a2506c6276c1528a6e80c301843154073815a0c644c1406b8aba000c2c2856f0af61604043806b012a249408c80030a9201a615b803112ea033410a800101de01cc21f868b04a2001c24b8a9500a60e440ce81e905ce0cc40344073800200c40778073041a0e7c2fa407380e60004018823109ce00d437d88e6812f10fc3458132812b01ac00185810ade16142ae804b00da029404a89290452260c037826f04e2032a04ac06b00da0294001856f0096025c165809500520e3c0c4806f0632077411080070266036625b8460812b15bc2c2892d0166069c04a80c8812f01b405280030ade161407e80290bd22932049c2bf070901ae049806b00da000c2c088d10b0a23042b788d5034e0e3c04b40b38b0a188c04fc0011259024e04380030b0215ec4ba88cd000627ec0008548810f021c04f806b80d627da043c003010e327c001856f0af6021c4af85810b0a03644904087800615bc066857b0b0a157404386930166009408986230126069c06481b3007a045412180ec8227000c2b7858101b3075404b40b3806211f44924087814a11f40018585010d029604b8002813f000c2bd856f0b0a157410a88c1119223340aa81770096080436c8097805a098204ac03d004a012c1c788a503ba088409c8133057a230412489fb1241021e326892c8107080c1d9407181e603ec3da4041833a0d943b68653006f28840244017929e0434463400184f2003c00082a9002e000c08c800104f20aa40078017006200dc13c80010552037c0078017008101a63f1876914762fac044404180aa239c19e8bfd0ed21d7c51d832500d22faa01bc05304fe003c13c80010552005c018400184f20104039809704fa047403882870c7e1904346808700020254052812901661ad41ef816d034a027c0b8803708c228041cb822f066609ec15781d90302070a01bc45d080a00dc04140a584fe025a04ac087000202cc0a58073012e09f413c811d162e05b402080a501b204fc04a40d9829609040b98168814b0bf417f81830149025605982af013e0692000c08700e609e404b80710d1a18fc13e811d050e09dc0208001052a044c281809f012a036410d82ae81b30364315814d055d036614885f71a8a0bda043c0870006036408c412982e60a5409440d984f201cc04b827d0d6a010408e82870c6a0534002800304fe014c2ae8a0a812f00c4043c04104f2003c00b85e9009600bc142827d05f205e40434041801e09e4020801704fa015c0208279001e005c13e802d0025010610c8279030e08c417c85ed0d6a00c403881a1030e08c42f68279001e00c4038868d0c7e0a1c0df80d905f205b40c986310082025c04f829504f209fc0d282d2832708fc11c823504f60b940e1815c830f09e41ef85e5023a00c20c2c5610ade224a0bfc6150bda2e442bc86da82f309e414480b504e505b632186ac809f013c4ac4149918e01fc468400580060a34002802d111a09fc13b885b110e052412e8018829300b44468005029209f43388279002e1d120a4c31f06690016016888d0df60cf4326888f182a226c21e87690eda270451d8a210d7619cc3278893004a026c684887f056e19b4002847d032904f620d82cc811b082c0888163009603340e88a910119018e1bc87fb0e0a1ff43838ba300c504ee15d87ec824b109c1de41178fe6272c3e5400781f203cc07d8007032503b62228004803707340c8813c8033030444b40118036006400880eb800e1f9a072c8c1038e248206bc68d0651017e02f829a8183030443b80d701da260c07588b506620392076c00f01d103ae0078653130103060078981018219344c140c1801e260432988b5005a255c060818f060e23441a080eb05660d943b4873f01d903ae06b800f1302194c45a83310d1a037c35780db0bce03aa060c0d7001e2604329802d116a255c19880c081af003c4c080eb043a003c4c08653116a078406b88eb022e234418381bd051e080c28a83510cda0a9a08bc33d001e26044fd86a112c61da43b689c11476288417786bb013619ca06bc00f1302194c45a88eb01ae039443b802d031e255c0608307022e2342060ca410a3a0a3c06040e58626104407240d7843a09fc43b88eb01ae23440c78117838e03b614a896281af003c4c08653116a23ac19e8a130eda2884076828f05be07c407580d7193224a2076c00f1302194c45a80a901d7193c4ba40e594821e8c00e40c18f9a0ba2058c0131155029e2e7821e80f70cc415c80df1a1a1abc59c835b05e501de15d8d0080df079405b8aa880a7014c03d88610202217419e803f182a26dc053405380da21ec01f805510e601dc037805280f7000c03d8106814f01b443d803f000619c407686730aba193c4398077059e014c0dc80e480f701b443d833101da000c058807b014e1dfa058c06d10f60cc415c868d01da000c01a84e101ca02c417380c103c21dfa060c03f032e01b443d800310b6014c582857b10e502c615c80f30326095c6b2407b8006) (ReplayFast.packedGroup 6 0x46c570404d8d163182022c4570732090c49e402d857a2e0a010c10d122e0bb40fb80450ef6259c23e83a5161224b2006c00d00420132006c00300a204ac02682bb057a03ac016800d0c8e0e640f2853b0a721574027827d09c22bc4612404f809a04ac15d82bd01d60794323802d001a0e6429c855d0a7601440c780030ce22bcc03782a300c203a4027406f85760af4075800705720cd415d86490c8e0e640f2853b0a720ba401f8685059230441f485a101750146095804d05760af4075802d001a001c6818020809b0404026805080d304040248a070ffd013608082bf113a0d040264051913e0cf4026c101188a012201ac101115900c6032806f0e02266a015c1011171009e2bf892d0b02226c2b989790ace06b4080818903c222e2011c00302320086013802300560084028800300d61db4510803100022474339403180d61db4510876914761d7c0018499006219cc327808911ea01d448e86bb0d7a0c94483832301c613b40a1824d0b7a0f5c400804d07da08c2010c027004600ac03482b90d1a00c4001806b0ed21db451d8a21006a03ec079867300ea2474327816700020084124895e80d730541b180010542006201ac00300620cc415c82e71aa619cc2ae8075123a193c449807703be08b409c81eb029e08c40bf84e7006901a6013802300a3000c41b80f0804f008c01580030682009c4e18337000601440a88053031e1d1441b8b0480a30cf40358002804f0d04015800313860cf419b8307056e009c05f8088804700ac01880690432008c183805106621c8c0018031092e014c4ed87690c9e28ec03f4023805601a402a8023043200c424b88cd0682014c03cc9db0682288c0014023843200c40118055119a27ec03c4077857601da028ca410a3a001c6c281388047000c3278307056e009c19b80c5020600c424b805302c603340be8219004625d40e9847d00a232544af4023920e21240ce830705420da455287690eda1dc406a875f14761c543e08d53189204d447380231322051a03bc1d905cd01a601580030c9e224c001807700a60864034818505323062034c19d00f625d401880b500d101ee00186710c2a294c1598337067a062c03d88e680d301e44fd8069119901fe010807988fa257a03bc497006101ae32788e680b703540038137026206ac02d406180021854001806100da013c2a440618546004a020c04b026500f6000802500d617a401780a302d6018201bc003114a046401b804b07ba1a341d78077116a000406481a703f200f421f8237008209246bb4077806e012c03f800d087e010444e80cf009101060668092806f12b4450882300060104452856d00ee17fc15080370c3a186c21583f30ba20b8c17b4037806e1f9203bc003008222942b6851f1142208c45a8001002601243f987ff0ffa28ec4d887c1182a065c3f1834110fa227416c807700f2078c04040418a3e0fa43468003010a22d46108a050002004c24b838f142e11f442e8a950c72191c28a88ad0cea27ec02082250476227419b80c3065e0c141418258810b000c03f8567001a2bc413b40818a3e0e6429e8a95184203dc514885c80f3000c2b684ad04762004276834f003200045748c87032e084c149829f02121ae203bc003005a00340fa88a50092076c101851b0a2a147c29c85371016042c21f81cf115a0e8408b8c21198d011602281ee80e700240e4406f8afe0492035c00f040d017623e81ca80b3012c03740578b4206e2027c51f00e501362f2804c807f057445f40098012082c23183a88077187430d84270bb624b200bc3df0179004e016800d80da000c338805712b6004c000821d007e223400b88e10d1a0cc415c803b0f92014c02a895303c200340738035060e29fc463804f0ed2270451d8ba115ea0bbc4a781ed0421013e4ad801711c20cc401f888d00261f24029803b0002092c06840138006194c33880b10566185400b88e112b600fc4468013095d00ee4ad801711c20cc401f888d0d1a0cdc1a080af118d004e45581e106620ae417380b10d1a087453785e91a66098c2d0823d04ea14f4162803b042e12e4070400d83c2004c17c82850d4a016428989390a6e00345cb403f800619c425780030ce2015c4ad801711c20cc4001803f043a0ae402780d7066e291a027c95b002e238419882b9009e01e402e806b00ee04e203cc18d05c227340f280ea80d720f447d895b000600fc10e801711c2004c33882b3009e016401a83310d1a05045fb85ef101212b4126806b118e017418480fe80d70a94035834115161da43b5876f138228ec3a78705189209a413580a7010201e40938603021e0bc202ec95b002e23840018331057201ac0488c3080b30ae419882f90552037412b866103ca0582027c95b002e238400980030ce200fc15983310d1a053c06982810d6500fe4ad800100d614c40014017800619c418f804f067a256c00b82b3020222ac01f812b010e276c44687690eda270451d8a2117d61aec010867309da03d4257855d013600942f4805d1a6608140dc82ef0c8e15b446382d1060e02a4096808505c203fc11886a9196100fe0018671009e256c00b810111560acc0298031007e223402e8d33011e0c4c13186470996198201fc003002e01ac2984017800619c4027833d12b629bc00b8a47000619c40278a6f067a)) (q (ReplayFast.packedGroup 6 0x9401886ad003a0aca010c0cd004a005421f84e104a203a4161822501ee03c200fc01504fe0054014801f092e00cc6bd802f004214c2018c093014608c2017c01f005200540198d7b092e005c01e85310b0a0b4200fc01f0053120400a4027892e0052004c015092e002200ec0bf025e02f200bc01d002d005600780148037024c0518098802b0054489801b0ca6228200dc0270036012c04b800b0126028c0084027802a0076489864d122d005600181010036009c0668053002a007404980a3002210fc00680e8803b0004012808d04ee00840058a291169005600d8027019a009402580150126028c00e8029056e025c04c40298b9e208c02a80a5053a1604256803b0ce6227c3f987fb14761c144d68b6b05b900760518093004a0234025887d012e12ca00ac01b004a02340148c970017009404680410882005400580c88037006c4318913005e245c00e800104ee243c12e88f0803b006c43188bd005e245c012804b13f6016447f401b8006009c00d8053000209dc00e803100ee008418e8a0b00c100c6013801b00a609dc0008031118209744684031804e006c00e82770062014c000803900420c740738a290032258c0ab88ea807309dc000821501820974490834117a61da4035401d8062014c0288277000200e400e80c08073000401082290ce61ffc4d88101018e21f2018c053004a012c02c401d81fa15fc33987f30e7e00d200dc027008a007400d8053006200e443f8c89118100e604d8095004a27ec01c803f1912223a01fc09b012a0714012804b02aa09240fd82d700ce045411182470116029c06d403980961e2449082bd0491006e0138045003a00c4028810713f60094025801b04922eda00dc12f036e079c08a8039014e06d441f8a95004213140dd8673032216dc3f987ff0ffa270405587c1130e1d1c285801b02be1a8c4c888d7110e09b403a401b9252006400d88b48063012c05b80cf08fa00c404a803f13f602cc07980d6807f01c402e403188fa007e0278653113900760298045018a009c0648021009600fc00e887f118223444cd87f70061007606280c90042012c4fd86730fe61ffc3fe87fb13821d7c51d87410e0e1c1400e805f084e011c00f8031884e00c414e837900c5007e012804b111e055421e81fb1a9e03b4440878b0696038c5a6801f03fd017e0258833110e24840a98155087a353c46d834b145a099c24c8c49020a017c0cd807d024d007606480250096258c0aa843d049207ec076801d051e024407880b101b500fe02280c5004e0324010804b0ce61fec3828101004200fc45288b510fa0de414e842700c72ddc0434045804e0114029807700a227ec3298077009600944568059801a0922027c9fb176d011602980270186032c025808f01920304062804f02020112027c0c30196012c04780a3015e138406480c1018a009415980df0322012c514800d0afe09240728088808b227445289fb0afe109c456867302aa018a01fc87d10ba229401888b4805f00bc3268912805f1a4c00b402d80fe030200bcd6f002d009e08080168043188c00c862304a9005e00780210f2a01b44c282b7019a005c4c1803f00b2226c013805301f202841848b27012a1fa40278a46804f009c5144017819a012c0178017008a00b404f892d00b2088444d80410b0a32cc6194059819a0c1c039403f805202dc07780590442010401f85c30be500b601782b7019a012c04a817b033e070c01680dd02ea00ec12d409f8122026c04f4045805e012c032802901de016405687e9044203cc06c8c5280470114011403d807a008a020c0410045005e00b802281e3340c01140098012008a077c7d30045018e0318022811b023401140ed8276008a039c0730045016602c802281d7047c01140e982b6008a014c0290045005600a8022804b009401140e1847a008a06ec1a30045015e02b802281af048401140a18142008a069c263004503460ac8022819f09bc01140c98192008a065c1110045012e0258022816f02dc01140c58312008a017c02f0045030e1048022817f06a401140bd82ca008a005c00b004502a60548022817724f401140b58d56008a033c067004502ce6a38022816324e401140af9016008a02ec05d004502b618c8022814f069c01140a597da008a02ac0551841028e2f38022813f14e4011409d83c6008a04dc1e5004502560ee8022812717bc01140918732008a047c5370045021e29d8022810b14f401140818a26008a03fc5a1004501ee2f4802280ef07840114065871e008a030c023000a1474033403b887e024a010c02100da22e44c2887b0066226c24b892d0b0a14c413f4033804603e4025811115220c4c0f0808f0a720184172402180da22e44c288d5068200cc44d802104ee02cc078403391aa00cc1a0818f06ca1da44e0829509f900ce01181e10096044429c8395068200344fd896702aa092465988ef13b6083c3b4402d804600bc01940218046226c46a804b13f6259c0aa8077125a1614032899b0fe61ffc3fe87fb13821d04383870516ba00ec0108983005a092203bc077004500ee011829d009624b401d806516e217dc17a8226805b00bc00b820f196623ba010c2b9005a23bc00f8a2d1a120d1c010826480ef02dc3e981ae80eb0b6c482406f813e24a2030c2bb045d0146080889c809f) (q (ReplayFast.packedGroup 4 0x14c52488d4800f02a40418006800b00240058053000601b40068015004a00440708a7d00090046004800b00da014c006801500f6000c0ce84c509ce138400880810b6e03440ca86730a622ba43ff87fd103e220c4438293053e26c43e08c870e8e04f428540158012000c53e889a801b0024001800d0c2a01dc0168057002a01ec0698085000e019405780a905ce01341988d45182a0b443b6856d13cd005600482150006067448b801501aa001c077892d0ada19cc5558ae90ffe040c14989b10dde305402d833711aa0a5c0fe4015801202a400a88d48017004c004800300da00ac0008101001629f443e400b80a601b40158001020201243fe87c10ffe26c43f98a3b033a01ec00b8615005a002c01a84f30a1210641b582910d7217dc05a400b80a6000c08080490ffe26c410a86ef001a067401282eb0ce2118c23e866d087a03ac3258bfd00d201ac44f8293053e0d1401b80bb00160214273809d02de1edc06a80b9008604c200bc14500560004004805300a200561a08078801f0064000889a801718fc323808101310026009800f0006005400f800b001209fa005c0170042033415b801b001500260138017003e008406680250012131401180a70452194c3c388a48013009c00b801f0042002401483a90039006e012801a803b) (ReplayFast.packedGroup 2 0x4c0cc80090006014c000818f000a159c57940058012006414c856f1419000600980090c2a014c001800504ee00040ca86730ffe26c40368a09001d00060048003000a09dc000800b0c2a01dc016806d00de15b433987ff136200341838006801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h58 h63 h64 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,(R u101 Z1937 101),Z2813⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z3983,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u71 Z1165 71),(R u108 Z2253 108),Z3096⟩,⟨⟨Z490,Z4088,Z490,Z490⟩,Z1391,(R Z2433 u127 127),Z3394⟩,⟨⟨Z754,Z4162,Z754,Z754⟩,Z1726,Z2665,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3900,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z992 u28 28),Z2025,Z2887⟩,⟨⟨(R u71 Z331 71),Z4020,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u32 (R u22 Z1197 22) 32),(R u108 Z2269 108),Z3193⟩,⟨⟨Z535,Z4106,Z535,Z535⟩,Z1461,(R Z2564 u49 49),Z3452⟩,⟨Z791,Z1773,Z2686,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4038,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u121 Z1276 121),(R u101 Z2322 101),Z3301⟩,⟨⟨Z593,Z4123,Z593,Z593⟩,(R u63 (R u32 Z1560 32) 63),Z2600,Z3515⟩,⟨(R u65 Z856 65),(R u108 Z1849 108),(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R u22 Z1079 22),(R Z2168 u122 122),(R u58 Z2972 58)⟩,⟨⟨(R u14 Z452 14),Z4056,(R u14 Z452 14),(R u14 Z452 14)⟩,(R Z1336 u122 122),Z2361,Z3328⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4142,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2649,Z3591⟩,⟨Z905,(R u101 Z1895 101),Z2774,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u37 (R u7 Z1962 7) 37),(R u63 Z2824 63)⟩,⟨⟨(R u7 Z305 7),Z3988,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1172 71),(R u108 Z2257 108),(R u121 Z3136 121)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,Z1423,(R (R Z2460 u44 44) u64 64),Z3424⟩,⟨(R u32 Z764 32),Z1734,Z2674,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3906,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z996 u28 28),Z2029,Z2900⟩,⟨⟨(R u7 Z339 7),Z4024,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u32 Z1202 32),(R u108 Z2274 108),Z3200⟩,⟨⟨Z544,Z4110,Z544,Z544⟩,Z1495,Z2574,Z3460⟩,⟨(R (R Z810 u78 78) u96 96),Z1813,Z2690,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1021,Z2112,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z422 65),Z4042,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1282,Z2332,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u14 Z609 14),Z4127,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1565,(R (R Z2616 u49 49) u59 59),Z3531⟩,⟨Z866,(R u108 Z1859 108),(R u101 Z2742 101),Z3778⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,(R (R u22 Z1098 22) u30 30),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨Z456,Z4060,Z456,Z456⟩,(R Z1340 u122 122),(R Z2377 u78 78),Z3335⟩,⟨⟨(R u7 Z716 7),Z4147,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2653,Z3614⟩,⟨(R Z913 u86 86),(R u101 Z1901 101),Z2790,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,(R u101 (R u71 Z1988 71) 101),(R Z2856 u127 127)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3992,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R u108 Z2261 108),(R u121 Z3150 121)⟩,⟨⟨Z509,Z4096,Z509,Z509⟩,Z1430,(R u121 Z2516 121),Z3432⟩,⟨(R u14 Z771 14),Z1753,Z2678,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1000,Z2049,Z2909⟩,⟨⟨(R u71 Z366 71),Z4028,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1230 u86 86) u96 96),(R (R Z2299 u41 41) u61 61),(R Z3207 u122 122)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4115,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1533,Z2583,Z3503⟩,⟨(R u1 Z823 1),Z1825,Z2697,Z3733⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,(R u22 Z1028 22),(R u108 Z2144 108),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z431 65),Z4046,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1316,(R u14 Z2342 14),Z3319⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4133,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u63 Z1571 63),Z2641,Z3569⟩,⟨(R u22 Z877 22),(R u37 Z1879 37),(R u22 Z2757 22),Z3791⟩⟩,⟨⟨⟨Z187,Z3953,Z187,Z187⟩,(R u7 Z1135 7),(R u108 Z2200 108),Z3052⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u63 Z2385 63),Z3341⟩,⟨⟨(R u71 Z733 71),Z4151,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2657,Z3618⟩,⟨Z921,(R u37 Z1907 37),(R Z2802 u86 86),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z974,Z2011,(R Z2880 u64 64)⟩,⟨⟨(R u71 Z322 71),Z3996,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 (R u22 Z1193 22) 32),(R u108 Z2265 108),Z3186⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,Z1440,(R u121 Z2529 121),Z3437⟩,⟨(R u32 Z775 32),Z1758,Z2682,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1009,Z2059,(R u121 Z2936 121)⟩,⟨⟨Z387,Z4032,Z387,Z387⟩,(R u121 Z1268 121),(R u101 Z2311 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u108 Z576 108),Z4119,(R u108 Z576 108),(R u108 Z576 108)⟩,(R u32 Z1554 32),(R Z2591 u122 122),Z3509⟩,⟨(R u65 Z847 65),(R Z1842 u44 44),(R u37 Z2703 37),Z3758⟩⟩,⟨⟨⟨Z155,Z3936,Z155,Z155⟩,(R (R Z1072 u69 69) u86 86),(R u108 Z2154 108),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,Z1325,(R u14 Z2348 14),Z3324⟩,⟨⟨(R u14 Z670 14),Z4137,(R u14 Z670 14),(R u14 Z670 14)⟩,(R (R Z1601 u96 96) u127 127),Z2645,Z3577⟩,⟨Z892,(R u101 Z1889 101),(R u22 Z2766 22),Z3820⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z3957,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u7 Z1148 7),Z2222,Z3085⟩,⟨⟨Z482,Z4084,Z482,Z482⟩,Z1374,(R u63 Z2394 63),Z3385⟩,⟨⟨(R u71 Z745 71),Z4156,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1712,Z2661,Z3635⟩,⟨Z932,(R u101 Z1932 101),Z2807,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R u101 Z1939 101),(R u63 Z2815 63)⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z3985,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u71 Z1167 71),(R u108 Z2254 108),(R u108 Z3097 108)⟩,⟨⟨Z493,Z4089,Z493,Z493⟩,Z1392,(R Z2434 u127 127),Z3395⟩,⟨⟨Z758,Z4163,Z758,Z758⟩,Z1727,Z2666,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,Z993,Z2026,Z2894⟩,⟨⟨(R u71 Z332 71),Z4021,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u32 Z1199 32),(R u108 Z2270 108),Z3194⟩,⟨⟨Z538,Z4107,Z538,Z538⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2568,Z3454⟩,⟨Z802,Z1788,Z2687,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1018,(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z415 65),Z4039,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1277 121),Z2325,Z3302⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,(R u63 (R u32 Z1562 32) 63),Z2601,Z3524⟩,⟨Z859,(R u108 Z1853 108),(R u101 Z2734 101),Z3763⟩⟩,⟨⟨⟨Z160,Z3946,Z160,Z160⟩,(R u22 Z1082 22),Z2170,(R u121 Z3027 121)⟩,⟨⟨(R u14 Z453 14),Z4057,(R u14 Z453 14),(R u14 Z453 14)⟩,(R Z1337 u122 122),Z2367,Z3330⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4143,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2650,Z3593⟩,⟨Z906,(R u101 Z1896 101),Z2780,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,(R u37 (R u7 Z1971 7) 37),Z2829⟩,⟨⟨(R u7 Z306 7),Z3989,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),(R u108 Z2258 108),(R u121 Z3137 121)⟩,⟨⟨Z500,Z4093,Z500,Z500⟩,Z1424,(R (R Z2461 u44 44) u64 64),Z3425⟩,⟨Z765,Z1735,Z2675,Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,Z997,Z2030,Z2906⟩,⟨⟨(R u7 Z340 7),Z4025,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1215,(R u108 Z2275 108),Z3204⟩,⟨⟨Z546,Z4111,Z546,Z546⟩,Z1496,Z2577,Z3467⟩,⟨Z811,Z1814,Z2691,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4043,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1288,(R u14 Z2333 14),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R Z625 u5 5),Z4128,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u63 Z1566 63),(R (R Z2618 u49 49) u59 59),Z3563⟩,⟨(R u22 Z869 22),Z1867,(R u101 Z2745 101),Z3784⟩⟩,⟨⟨⟨Z181,Z3950,Z181,Z181⟩,(R (R u22 Z1100 22) u30 30),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3040 121)⟩,⟨⟨(R u14 Z458 14),Z4061,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1341,(R Z2379 u78 78),Z3337⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2654,Z3615⟩,⟨(R Z915 u86 86),(R u101 (R Z1904 u69 69) 101),Z2791,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 (R u71 Z1997 71) 101),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z319 71),Z3993,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 (R u22 Z1184 22) 32),(R u108 Z2262 108),Z3158⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,Z1434,(R u121 Z2519 121),Z3433⟩,⟨(R u32 (R u14 Z772 14) 32),Z1754,Z2679,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,Z2051,Z2910⟩,⟨⟨(R u71 Z368 71),Z4029,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1232 u86 86) u96 96),(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4116,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R (R Z1547 u78 78) u86 86) u96 96),Z2586,Z3505⟩,⟨(R u65 Z840 65),Z1831,Z2698,Z3752⟩⟩,⟨⟨⟨Z152,Z3933,Z152,Z152⟩,(R u22 Z1032 22),(R u108 Z2145 108),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z436,Z4047,Z436,Z436⟩,Z1317,(R u14 Z2344 14),Z3320⟩,⟨⟨(R u14 Z653 14),Z4134,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u63 Z1572 63),Z2642,Z3570⟩,⟨Z879,(R u37 Z1880 37),(R u22 Z2762 22),Z3792⟩⟩,⟨⟨⟨Z189,Z3954,Z189,Z189⟩,(R u7 Z1139 7),(R u108 Z2201 108),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z476,Z4080,Z476,Z476⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u63 Z2388 63),Z3359⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2658,Z3619⟩,⟨Z922,(R u37 Z1908 37),(R Z2803 u86 86),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,Z976,Z2022,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z327 71),Z3997,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u22 Z1194 22),(R u108 Z2266 108),Z3187⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,(R Z1441 u96 96),(R u121 Z2532 121),Z3439⟩,⟨Z776,Z1760,Z2683,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1010,Z2061,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z389 1),Z4034,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1270 121),(R u101 Z2313 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u108 Z581 108),Z4120,(R u108 Z581 108),(R u108 Z581 108)⟩,(R u32 Z1556 32),(R Z2592 u122 122),Z3510⟩,⟨(R u65 Z849 65),(R Z1843 u44 44),(R u37 Z2710 37),Z3759⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,(R (R Z1073 u69 69) u86 86),(R u108 Z2156 108),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z444,Z4053,Z444,Z444⟩,Z1326,(R u14 Z2349 14),Z3325⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4138,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,(R (R Z1602 u96 96) u127 127),Z2646,Z3578⟩,⟨Z894,(R u101 Z1890 101),(R u22 Z2768 22),Z3821⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3958,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u71 Z1158 71),(R u108 Z2250 108),(R u108 Z3086 108)⟩,⟨⟨Z486,Z4085,Z486,Z486⟩,Z1388,(R u63 Z2401 63),Z3386⟩,⟨⟨(R u71 Z746 71),Z4158,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1723,Z2662,Z3644⟩,⟨Z935,(R u101 Z1933 101),(R u63 Z2808 63),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,Z947,Z1957,(R u63 Z2817 63)⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z3986,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u71 Z1169 71),(R u108 Z2255 108),(R u108 Z3098 108)⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,Z1393,Z2435,Z3397⟩,⟨⟨(R u14 Z759 14),Z4165,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1728,Z2667,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3904,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z994 u28 28),Z2027,Z2896⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4022,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u32 Z1200 32),(R u108 Z2271 108),Z3198⟩,⟨⟨Z540,Z4108,Z540,Z540⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2571,Z3455⟩,⟨(R (R Z805 u78 78) u96 96),Z1791,Z2688,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z418 65),Z4040,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1279 121),Z2329,Z3304⟩,⟨⟨(R u14 Z602 14),Z4125,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u63 (R u32 Z1563 32) 63),Z2613,Z3528⟩,⟨Z864,(R u108 Z1855 108),(R u101 Z2736 101),Z3764⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,(R u22 Z1088 22),Z2188,(R u121 Z3028 121)⟩,⟨⟨Z454,Z4058,Z454,Z454⟩,(R Z1338 u122 122),Z2369,Z3331⟩,⟨⟨Z705,Z4144,Z705,Z705⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2651,Z3596⟩,⟨Z910,(R u101 Z1898 101),Z2781,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R u37 (R u7 Z1973 7) 37),Z2833⟩,⟨⟨(R u7 Z315 7),Z3990,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),(R u108 Z2259 108),(R u121 Z3138 121)⟩,⟨⟨Z503,Z4094,Z503,Z503⟩,Z1428,(R u108 Z2473 108),Z3427⟩,⟨(R u32 Z768 32),Z1750,Z2676,Z3660⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,Z998,Z2031,Z2907⟩,⟨⟨(R u7 Z341 7),Z4026,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1227,Z2276,(R Z3205 u122 122)⟩,⟨⟨(R Z567 u28 28),Z4112,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1498,Z2579,Z3500⟩,⟨(R u1 Z814 1),Z1817,Z2692,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,Z2135,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z428 65),Z4044,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1309 u25 25) u28 28) u30 30),(R u14 Z2336 14),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z637,Z4129,Z637,Z637⟩,(R u63 Z1568 63),(R Z2619 u59 59),Z3564⟩,⟨(R u22 Z875 22),(R u37 Z1873 37),Z2748,Z3787⟩⟩,⟨⟨⟨Z183,Z3951,Z183,Z183⟩,(R (R u22 Z1102 22) u30 30),(R (R Z2195 u44 44) u59 59),(R u121 Z3041 121)⟩,⟨⟨(R u14 Z459 14),Z4062,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1358,Z2382,Z3338⟩,⟨⟨(R u7 Z723 7),Z4149,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2655,Z3616⟩,⟨Z917,Z1905,Z2793,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u101 (R u71 Z1999 71) 101),Z2859⟩,⟨⟨(R u71 Z320 71),Z3994,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 Z1187 32),(R u108 Z2263 108),(R u58 Z3175 58)⟩,⟨⟨Z514,Z4098,Z514,Z514⟩,Z1435,(R u121 Z2523 121),Z3434⟩,⟨(R u14 Z773 14),Z1755,Z2680,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1003,Z2054,Z2911⟩,⟨⟨(R u71 Z370 71),Z4030,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1234 u86 86) u96 96),(R u101 Z2307 101),(R Z3210 u122 122)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4117,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z2588 u122 122),Z3506⟩,⟨(R u65 Z843 65),Z1837,Z2699,Z3755⟩⟩,⟨⟨⟨Z153,Z3934,Z153,Z153⟩,(R Z1049 u5 5),(R u108 Z2147 108),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z440,Z4048,Z440,Z440⟩,Z1319,(R u14 Z2345 14),Z3321⟩,⟨⟨(R u14 Z657 14),Z4135,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1590,Z2643,Z3572⟩,⟨(R u22 Z881 22),(R u37 Z1885 37),Z2764,Z3794⟩⟩,⟨⟨⟨Z190,Z3955,Z190,Z190⟩,(R u7 Z1141 7),(R u108 Z2205 108),Z3083⟩,⟨⟨Z480,Z4082,Z480,Z480⟩,(R (R Z1366 u28 28) u59 59),Z2389,Z3382⟩,⟨⟨(R u71 Z739 71),Z4154,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2659,Z3620⟩,⟨Z924,(R u37 Z1912 37),(R Z2804 u86 86),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z977,Z2023,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4017,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1195 22),(R u108 Z2267 108),Z3188⟩,⟨⟨Z525,Z4104,Z525,Z525⟩,(R Z1445 u96 96),Z2537,Z3443⟩,⟨(R u32 Z777 32),Z1761,Z2684,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3921,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1011,(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z392 1),Z4036,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1271 121),(R u101 Z2317 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u108 Z585 108),Z4121,(R u108 Z585 108),(R u108 Z585 108)⟩,(R u63 (R u32 Z1557 32) 63),(R Z2593 u122 122),Z3512⟩,⟨(R u65 Z851 65),(R Z1844 u44 44),(R u37 Z2716 37),Z3760⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,(R (R Z1074 u69 69) u86 86),(R u108 Z2158 108),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u14 Z447 14),Z4054,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1328,Z2356,Z3326⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4140,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,(R (R Z1603 u96 96) u127 127),Z2647,Z3579⟩,⟨Z899,(R u101 Z1891 101),(R u22 Z2769 22),Z3823⟩⟩,⟨⟨⟨(R u22 Z263 22),Z3981,(R u22 Z263 22),(R u22 Z263 22)⟩,(R u71 Z1161 71),(R u108 Z2251 108),(R u108 Z3088 108)⟩,⟨⟨(R Z487 u78 78),Z4086,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1389,Z2404,Z3388⟩,⟨⟨(R u71 Z748 71),Z4159,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1724,Z2663,Z3645⟩,⟨Z938,(R u101 Z1934 101),Z2810,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,Z948,Z1958,(R u63 Z2821 63)⟩,⟨⟨(R u7 Z304 7),Z3987,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1171 71),(R u108 Z2256 108),(R Z3100 u122 122)⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,Z1422,(R (R Z2458 u44 44) u64 64),Z3405⟩,⟨(R u32 (R u14 Z761 14) 32),Z1730,Z2668,Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z995 u28 28),Z2028,Z2898⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,Z1201,(R u108 Z2272 108),Z3199⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,Z1475,Z2573,Z3458⟩,⟨(R (R Z807 u78 78) u96 96),Z1799,Z2689,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1020,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z421 65),Z4041,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1280 121),Z2330,Z3307⟩,⟨⟨(R u14 Z605 14),Z4126,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1564,(R (R Z2615 u49 49) u59 59),Z3530⟩,⟨(R u22 Z865 22),(R u108 Z1858 108),(R u101 Z2740 101),Z3776⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,(R (R u22 Z1097 22) u30 30),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3029 121)⟩,⟨⟨Z455,Z4059,Z455,Z455⟩,(R Z1339 u122 122),Z2372,Z3333⟩,⟨⟨(R u7 Z707 7),Z4145,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2652,Z3613⟩,⟨(R Z911 u86 86),(R u101 Z1899 101),Z2784,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,(R u37 (R u7 Z1974 7) 37),Z2839⟩,⟨⟨(R u7 Z316 7),Z3991,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,(R u108 Z2260 108),(R u121 Z3149 121)⟩,⟨⟨Z505,Z4095,Z505,Z505⟩,Z1429,Z2485,Z3430⟩,⟨(R u32 (R u14 Z770 14) 32),Z1752,Z2677,Z3661⟩⟩,⟨⟨⟨Z61,Z3913,Z61,Z61⟩,Z999,Z2034,Z2908⟩,⟨⟨Z360,Z4027,Z360,Z360⟩,(R (R Z1229 u86 86) u96 96),(R u37 Z2285 37),(R Z3206 u122 122)⟩,⟨⟨(R Z568 u44 44),Z4114,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1499,Z2580,Z3501⟩,⟨(R u1 Z817 1),Z1818,Z2693,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u22 Z1025 22),(R (R Z2139 u41 41) u44 44),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u65 Z430 65),Z4045,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1315,Z2340,Z3318⟩,⟨⟨Z644,Z4132,Z644,Z644⟩,(R u63 Z1569 63),Z2632,Z3566⟩,⟨(R u22 Z876 22),(R u37 Z1876 37),Z2753,Z3789⟩⟩,⟨⟨⟨Z186,Z3952,Z186,Z186⟩,Z1129,(R u108 Z2198 108),(R Z3050 u127 127)⟩,⟨⟨Z469,Z4063,Z469,Z469⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2383,Z3339⟩,⟨⟨Z728,Z4150,Z728,Z728⟩,(R u37 (R u1 Z1672 1) 37),Z2656,Z3617⟩,⟨Z919,(R u37 Z1906 37),Z2796,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z973,(R u101 (R u71 Z2000 71) 101),Z2869⟩,⟨⟨(R u71 Z321 71),Z3995,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 Z1191 32),(R u108 Z2264 108),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,Z1436,(R u121 Z2525 121),Z3436⟩,⟨(R u32 (R u14 Z774 14) 32),Z1756,Z2681,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1007,Z2056,(R u121 Z2935 121)⟩,⟨⟨Z386,Z4031,Z386,Z386⟩,(R u121 Z1265 121),(R u101 Z2310 101),(R u63 Z3231 63)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4118,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1553,(R Z2589 u122 122),Z3508⟩,⟨(R u65 Z845 65),(R Z1839 u44 44),Z2700,Z3756⟩⟩,⟨⟨⟨Z154,Z3935,Z154,Z154⟩,Z1067,Z2148,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u14 Z441 14),Z4051,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1322,(R u14 Z2347 14),Z3322⟩,⟨⟨(R u14 Z659 14),Z4136,(R u14 Z659 14),(R u14 Z659 14)⟩,Z1591,Z2644,Z3575⟩,⟨(R u22 Z882 22),(R u37 (R Z1888 u5 5) 37),Z2765,Z3810⟩⟩,⟨⟨⟨Z247,Z3956,Z247,Z247⟩,(R u7 Z1145 7),(R u108 Z2206 108),(R u108 Z3084 108)⟩,⟨⟨Z481,Z4083,Z481,Z481⟩,Z1369,(R u63 Z2392 63),Z3384⟩,⟨⟨(R u71 Z742 71),Z4155,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2660,Z3632⟩,⟨Z926,(R u37 Z1913 37),Z2806,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3899,Z35,Z35⟩,(R Z991 u28 28),Z2024,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z330 71),Z4018,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 (R u22 Z1196 22) 32),(R u108 Z2268 108),Z3192⟩,⟨⟨Z529,Z4105,Z529,Z529⟩,Z1447,Z2541,Z3446⟩,⟨(R u32 Z778 32),Z1765,Z2685,Z3696⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,Z1014,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),Z4037,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1274 121),(R u101 Z2320 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u108 Z591 108),Z4122,(R u108 Z591 108),(R u108 Z591 108)⟩,(R u32 Z1559 32),Z2594,Z3514⟩,⟨(R u65 Z853 65),(R u108 Z1846 108),(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,(R u22 Z1077 22),Z2161,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u14 Z451 14),Z4055,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1331,Z2358,Z3327⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4141,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,(R (R Z1604 u96 96) u127 127),Z2648,Z3589⟩,⟨Z904,(R u101 Z1892 101),(R u22 Z2773 22),Z3825⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z3982,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u71 Z1163 71),(R u108 Z2252 108),(R u108 Z3095 108)⟩,⟨⟨(R Z488 u78 78),Z4087,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1390,(R Z2432 u127 127),Z3390⟩,⟨⟨(R u71 Z751 71),Z4160,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1725,Z2664,Z3647⟩,⟨Z940,(R u101 Z1936 101),(R u63 Z2811 63),Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
