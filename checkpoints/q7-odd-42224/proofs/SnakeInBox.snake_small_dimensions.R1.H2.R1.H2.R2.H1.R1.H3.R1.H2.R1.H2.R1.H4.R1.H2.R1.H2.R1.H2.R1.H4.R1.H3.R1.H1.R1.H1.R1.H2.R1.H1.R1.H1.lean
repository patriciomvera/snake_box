import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 3342661) (lf 141841429446662) (lf 141841429446662)) (node (lf 130304812884139) (lf 16107864176) (lf 130304812884139) (lf 130304812884139)) (lf 1044949476249747652) (lf 68727060930667)) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (lf 483379) (lf 6107619411) (lf 132507192074417)) (node (node (lf 12819095703) (lf 94569274638376) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029098) (lf 69825364418591) (lf 8389615723)) (node (node (lf 100616656707747) (lf 109964048269376) (lf 100616656707747) (lf 100616656707747)) (lf 7084410014100092207262) (lf 108203214755541699262988326) (lf 3383707))) (node (node (node (lf 882795696314450053) (lf 3424599) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879702699) (lf 139653010145376) (lf 11879702699) (lf 11879702699)) (lf 1925315) (lf 132507057873125)) (node (node (lf 1252047977422446598) (lf 11274616839) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 65425170161703) (lf 1761367) (lf 1007735)) (node (node (lf 123708011454609) (lf 138549740404776) (lf 123708011454609) (lf 123708011454609)) (lf 532541) (lf 6510338141) (lf 68727732019293)) (node (node (lf 57727649128487) (lf 14362894422) (lf 57727649128487) (lf 57727649128487)) (lf 869299194305052832) (lf 62129454243881) (lf 3391779))) (node (node (node (lf 92919001325701) (lf 3424613) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605737) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 828750302635278472) (lf 14362402902) (lf 828750302635278472) (lf 828750302635278472)) (lf 855785096552530070) (lf 8255168603) (lf 2056403)) (node (node (lf 1351717) (lf 102266795671606) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 7181492323) (lf 140204578824383)) (node (node (lf 8560118009301034123428) (lf 13893173320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 128108608430249) (lf 3457325))) (node (node (node (lf 9961593105864873607174) (lf 3309935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 2214813709) (lf 12483493946) (lf 2214813709) (lf 2214813709)) (lf 136902151184553) (lf 139103322218715) (lf 8523800679)) (node (node (lf 125905692565637) (lf 105565599039546) (lf 125905692565637) (lf 125905692565637)) (lf 69823216672799) (lf 107598678058756990325784612) (lf 8389402689)) (node (node (lf 129205167038635) (lf 15301640271) (lf 129205167038635) (lf 129205167038635)) (lf 1646665) (lf 1925227) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476249747592) (lf 68726792478765)) (node (node (lf 14026940553) (lf 3441021) (lf 14026940553) (lf 14026940553)) (lf 3959840803) (lf 14698602707) (lf 132506789224625)) (node (node (lf 1318945) (lf 11274838056) (lf 1318945) (lf 1318945)) (lf 9224227823600260169882) (lf 140202833862875) (lf 8255266875)) (node (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (lf 35738356260913) (lf 131407277777063) (lf 3293449))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 130307900350637)) (node (node (lf 100615985504407) (lf 12214919222) (lf 100615985504407) (lf 100615985504407)) (lf 93696104703966975552176150) (lf 103367511432038939215151126) (lf 1007715)) (node (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (lf 499757) (lf 123710025212065) (lf 139104664527037)) (node (node (lf 89464347826477860678582280) (lf 15302418532) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 581699) (lf 57731139051561) (lf 3260711))) (node (node (node (lf 110512261177481) (lf 3408231) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672337) (lf 8707854109071898083468) (lf 62129856929895)) (node (node (lf 828750302635278472) (lf 15301927012) (lf 828750302635278472) (lf 828750302635278472)) (lf 1515577) (lf 16846151899) (lf 1728691)) (node (node (lf 3020202019) (lf 109963377180726) (lf 3020202019) (lf 3020202019)) (lf 69823350956091) (lf 15772459235) (lf 140204511707326)) (node (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (lf 117111747289221) (lf 136904835899593) (lf 3457327))) (node (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (lf 132503030833297) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 10478164998020239933452) (lf 13423018056) (lf 10478164998020239933452) (lf 10478164998020239933452)) (lf 1116998273120780456) (lf 139103322218701) (lf 7986798647)) (node (node (lf 1026915284114751620) (lf 13893058618) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691405471) (lf 128108474425541) (lf 3195139)) (node (node (lf 1053937981860438178) (lf 16107044943) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120437257) (lf 109412288176133265261609002) (lf 3440955)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 16644751446) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824099) (lf 121510330785989) (lf 1085498367919390896)) (node (node (lf 6509830161) (lf 13892911144) (lf 6509830161) (lf 6509830161)) (lf 68723839311931) (lf 140202833862815) (lf 16980599003)) (node (node (lf 127005875364007) (lf 131954281152576) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421881) (lf 1044962122311188646) (lf 3260687))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 132507057823917)) (node (node (lf 118209782210711) (lf 12886007872) (lf 118209782210711) (lf 118209782210711)) (lf 101717107957911) (lf 122060220809414) (lf 811059)) (node (node (lf 12013838499) (lf 14228488236) (lf 12013838499) (lf 12013838499)) (lf 106115557187757) (lf 123709958095008) (lf 1139548161054572732)) (node (node (lf 101716705222823) (lf 16107724912) (lf 101716705222823) (lf 101716705222823)) (lf 1630403) (lf 136904835916005) (lf 3457321))) (node (node (node (lf 7379454313395251101828) (lf 3539303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91882494649641645491191824) (lf 778319) (lf 69826438291503)) (node (node (lf 6107389979) (lf 2031623) (lf 6107389979) (lf 6107389979)) (lf 4362543145) (lf 9224371956933029675162) (lf 1024117)) (node (node (lf 6778331173) (lf 117659958689846) (lf 6778331173) (lf 6778331173)) (lf 69823350956079) (lf 15772442787) (lf 8523849841)) (node (node (lf 58827831894059) (lf 138551887888456) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 136905372803241) (lf 3424565))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 132504104607889) (lf 123709085524113) (lf 7584211053)) (node (node (lf 86441664369572614550798358) (lf 14362542166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665770) (lf 1135028616763703500) (lf 16712106216)) (node (node (lf 56627600613411) (lf 125356808634426) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117047) (lf 130307497435301) (lf 3260675)) (node (node (lf 26941055131685) (lf 16912449615) (lf 26941055131685) (lf 26941055131685)) (lf 99135754527527676485877768) (lf 15906726059) (lf 3375425)))) (node (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (lf 1925325) (lf 68726792429613)) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (lf 11363716799950966112292) (lf 134155184283858) (lf 1007733)) (node (node (lf 123708011454623) (lf 125355600674856) (lf 123708011454623) (lf 123708011454623)) (lf 4094124077) (lf 8265145767599913156766) (lf 17114816699)) (node (node (lf 8486322024707362447494) (lf 13423370312) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557171361) (lf 62129454243941) (lf 3277079))) (node (node (node (lf 1188989885118226438) (lf 3539297) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941189365801) (lf 139654083887216) (lf 26941189365801) (lf 26941189365801)) (lf 14832771277) (lf 139104127590605)) (node (node (lf 88520954929289) (lf 1695751) (lf 88520954929289) (lf 88520954929289)) (lf 105015642841239) (lf 53332287348809) (lf 2007267)) (node (node (lf 15235080355) (lf 131952938975276) (lf 15235080355) (lf 15235080355)) (lf 105565801365676) (lf 1859683) (lf 8523735103)) (node (node (lf 97318121808009) (lf 16913031292) (lf 97318121808009) (lf 97318121808009)) (lf 55530505183301) (lf 132506789404873) (lf 3244331))) (node (node (node (lf 5167751181) (lf 3244397) (lf 5167751181) (lf 5167751181)) (lf 106114751783081) (lf 1827023) (lf 132507192090855)) (node (node (lf 119857371898002) (lf 17046757502) (lf 119857371898002) (lf 119857371898002)) (lf 101717107875993) (lf 6510321741) (lf 16712114389)) (node (node (lf 125905692565667) (lf 131953610063926) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 55531981545509) (lf 8523751489)) (node (node (lf 102816082665643) (lf 14362001487) (lf 102816082665643) (lf 102816082665643)) (lf 127008023060679) (lf 8855486620552901755048) (lf 3359031))) (node (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (lf 8855301943827497287824) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 14966595743) (lf 16107372656) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 69825498701911) (lf 16712007864)) (node (node (lf 56628540137507) (lf 138550948364346) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 9003074083391570215076) (lf 3350935)) (node (node (lf 90673421238059478307602444) (lf 14363033686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 128106595147913) (lf 16846250155) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 2031828) (lf 130304812884133) (lf 130304812884133)) (lf 936859236700815496) (lf 62129722712109)) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (lf 417827) (lf 14430150867) (lf 132507057856721)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 8389615707)) (node (node (lf 127004935774371) (lf 12885549120) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588483047582) (lf 108203214782563847118569510) (lf 3178761))) (node (node (node (lf 73735) (lf 3473751) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 1925339) (lf 139104396091627)) (node (node (lf 87421443301523) (lf 11275395112) (lf 87421443301523) (lf 87421443301523)) (lf 93694038668630720082395158) (lf 52232641470487) (lf 974947)) (node (node (lf 1008894837821472912) (lf 139649252048936) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8389140541) (lf 6510288977) (lf 114852565098911132447113276)) (node (node (lf 57728185999399) (lf 15033172035) (lf 57728185999399) (lf 57728185999399)) (lf 869299194036617376) (lf 57731273269289) (lf 3457315))) (node (node (node (lf 110511187370117) (lf 3457381) (lf 110511187370117) (lf 110511187370117)) (lf 26941055115281) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 87971199107208) (lf 15033171975) (lf 87971199107208) (lf 87971199107208)) (lf 828762948696850582) (lf 14967087323) (lf 2056371)) (node (node (lf 24741763391523) (lf 105565330604086) (lf 24741763391523) (lf 24741763391523)) (lf 35738356244535) (lf 6913024035) (lf 140204578693311)) (node (node (lf 8560118005452542083208) (lf 14228717640) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377215173) (lf 136905372803301) (lf 3506477))) (node (node (node (lf 1187975) (lf 3375473) (lf 1187975) (lf 1187975)) (lf 132503030833321) (lf 53331750363153) (lf 140203907735727)) (node (node (lf 221197) (lf 12886147136) (lf 221197) (lf 221197)) (lf 136902151184537) (lf 139103053766869) (lf 8523800663)) (node (node (lf 774711505958748292) (lf 13087752250) (lf 774711505958748292) (lf 774711505958748292)) (lf 96114251527134608856825886) (lf 107598678076771388835266596) (lf 7584096321)) (node (node (lf 129204361715875) (lf 15302516836) (lf 129204361715875) (lf 129204361715875)) (lf 40136939708425) (lf 7449976939) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 125358687682646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1044949476249731208) (lf 68727060930661)) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (lf 12550856883) (lf 14430134419) (lf 1085498367919587536)) (node (node (lf 4362346527) (lf 13087604776) (lf 4362346527) (lf 4362346527)) (lf 1548349) (lf 123710025195679) (lf 8255135803)) (node (node (lf 100617059360931) (lf 123158187999296) (lf 100617059360931) (lf 100617059360931)) (lf 4362592317) (lf 128108608413863) (lf 3162383))) (node (node (node (lf 1122439) (lf 3244383) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 139653278580836) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 12482723847) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730989123407757334) (lf 103367511405016791359471638) (lf 1007699)) (node (node (lf 87650737709102135901454371) (lf 13087637548) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107757) (lf 123710025113761) (lf 139104127525053)) (node (node (lf 89464347826477860678565896) (lf 15435874371) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 680003) (lf 62129453998121) (lf 3309863))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 1695823) (lf 69826572574823)) (node (node (lf 101165808427144) (lf 15436144742) (lf 101165808427144) (lf 101165808427144)) (lf 4362543159) (lf 14967070875) (lf 1126034062429536434)) (node (node (lf 6778298403) (lf 12214460470) (lf 6778298403) (lf 6778298403)) (lf 35738356211759) (lf 15369789603) (lf 140204511576254)) (node (node (lf 32438747504683) (lf 126457259802696) (lf 32438747504683) (lf 32438747504683)) (lf 125908377182341) (lf 136904835899561) (lf 3309873))) (node (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (lf 106114751733905) (lf 123709085556881) (lf 8855513644349823500462)) (node (node (lf 2214846487) (lf 1245263) (lf 2214846487) (lf 2214846487)) (lf 1116994424628641944) (lf 139103053717709) (lf 7986667575)) (node (node (lf 1026915284316102788) (lf 14228602938) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117051) (lf 130307766132933) (lf 3219847)) (node (node (lf 1053944579064430763) (lf 16107823216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48933166948361) (lf 16040960235) (lf 3506491)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (lf 1695949) (lf 68727060930605)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 134705007206597) (lf 1085498367650955440)) (node (node (lf 6510092321) (lf 14228455464) (lf 6510092321) (lf 6510092321)) (lf 4094124077) (lf 140202699612375) (lf 16980598971)) (node (node (lf 6715398561535624495238) (lf 16644571200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421873) (lf 1071984270166769830) (lf 3293455))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 139653412798566) (lf 16040583343) (lf 16040583343)) (lf 6241755149) (lf 139104396091597)) (node (node (lf 6715326495144419672198) (lf 1597575) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091751) (lf 122060220809366) (lf 679987)) (node (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (lf 139101174472891) (lf 1013431976714698912) (lf 1139548160517701820)) (node (node (lf 97318121824393) (lf 2031683) (lf 97318121824393) (lf 97318121824393)) (lf 1728707) (lf 128108608659657) (lf 3506473))) (node (node (node (lf 7379454317793297612932) (lf 3228009) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318524526761) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 102815008776339) (lf 2031751) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 1810525) (lf 958565)) (node (node (lf 6778363941) (lf 123157516910646) (lf 6778363941) (lf 6778363941)) (lf 69823350956063) (lf 8634112179769926238370) (lf 8523849825)) (node (node (lf 10994736874783114616866) (lf 139651399532616) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 132506789159081) (lf 3473717))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 7084346957107568115856) (lf 132505178546321) (lf 7584210993)) (node (node (lf 10805829787) (lf 15033630816) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665754) (lf 1135030266232471756) (lf 136905574121656)) (node (node (lf 30239724216359) (lf 126456320278586) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 9003074085041039229124) (lf 3285391)) (node (node (lf 33538393350187) (lf 16913129596) (lf 33538393350187) (lf 33538393350187)) (lf 99135754527527676485861384) (lf 16040943843) (lf 3408193)))) (node (node (node (node (lf 11074117765) (lf 3440973) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 1794255) (lf 59930162339885)) (node (node (lf 945853788618670227) (lf 3211649) (lf 945853788618670227) (lf 945853788618670227)) (lf 1499191) (lf 134154714497220) (lf 958563)) (node (node (lf 106113677861009) (lf 126455112319016) (lf 106113677861009) (lf 106113677861009)) (lf 68723570860077) (lf 9371954918371161129118) (lf 16846250171)) (node (node (lf 8486322024707295297670) (lf 1695811) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7121298999747529801888) (lf 57731273498697) (lf 3522845))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 84122371432581) (lf 84122371432581)) (node (lf 62125695688749) (lf 16913465468) (lf 62125695688749) (lf 62125695688749)) (lf 15906513101) (lf 139104127590573)) (node (node (lf 101715631349911) (lf 1695879) (lf 101715631349911) (lf 101715631349911)) (lf 100617327796375) (lf 189122443157576) (lf 2007251)) (node (node (lf 12013887651) (lf 16644407340) (lf 12013887651) (lf 12013887651)) (lf 138551351550138) (lf 6913040483) (lf 69827243663423)) (node (node (lf 128104447385737) (lf 17046683715) (lf 128104447385737) (lf 128104447385737)) (lf 1459208065542299714) (lf 132506789404841) (lf 3309867))) (node (node (node (lf 95117487743109) (lf 3211631) (lf 95117487743109) (lf 95117487743109)) (lf 132503030849705) (lf 1958095) (lf 140203907735787)) (node (node (lf 119859250970779) (lf 11275534376) (lf 119859250970779) (lf 119859250970779)) (lf 136901614297257) (lf 8389402717) (lf 16980549861)) (node (node (lf 95119098552453) (lf 16644489270) (lf 95119098552453) (lf 95119098552453)) (lf 69823216705583) (lf 107598678076773038304280644) (lf 8523620417)) (node (node (lf 129204361732267) (lf 14362992726) (lf 129204361732267) (lf 129204361732267)) (lf 7896134315035445444742) (lf 9150634525732254580904) (lf 3408183))) (node (node (node (lf 3288473609) (lf 3277175) (lf 3288473609) (lf 3288473609)) (lf 8855301943827363070096) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 10671579287) (lf 2031768) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 53332690001951) (lf 136905574121656)) (node (node (lf 56628540203047) (lf 139650460008506) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866527) (lf 1892455) (lf 3449251)) (node (node (lf 103915728511147) (lf 15034122336) (lf 103915728511147) (lf 103915728511147)) (lf 114912455598217) (lf 9224444023324234498218) (lf 3178821))))) (node (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 16913170556) (lf 130304812884109) (lf 130304812884109)) (lf 8560226109437932765320) (lf 68726792478821)) (node (node (lf 10805715081) (lf 3391869) (lf 10805715081) (lf 10805715081)) (lf 3959873587) (lf 14698586323) (lf 132507057856689)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 9224227824150619963546) (lf 105785658223678075989245982) (lf 8389615675)) (node (node (lf 100617059377319) (lf 13893107776) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 131407277777123) (lf 3211529))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (lf 1053962173398220994) (lf 132507057873069)) (node (node (lf 100615582834835) (lf 11543830572) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730989123407855654) (lf 47834326425623) (lf 974931)) (node (node (lf 1008911880453079184) (lf 100067101294636) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 4362575917) (lf 106389051217826615441096736) (lf 139105067180221)) (node (node (lf 89464347826477860678582308) (lf 15033983072) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 869298094524989600) (lf 62129454227529) (lf 3522851))) (node (node (node (lf 92919001391241) (lf 3539301) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672361) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 101165808427158) (lf 15033491552) (lf 101165808427158) (lf 101165808427158)) (lf 855785096552431766) (lf 16846135515) (lf 1859795)) (node (node (lf 2751766563) (lf 12214362166) (lf 2751766563) (lf 2751766563)) (lf 35738356244527) (lf 106993846205060452603936802) (lf 140203773386943)) (node (node (lf 8560118009301034123400) (lf 117661166649416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853765) (lf 132506789388489) (lf 3522861))) (node (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (lf 106114751766673) (lf 123709085556937) (lf 140203773485287)) (node (node (lf 761883) (lf 1245251) (lf 761883) (lf 761883)) (lf 136901614182553) (lf 123709890928845) (lf 8523800631)) (node (node (lf 1026915284316102818) (lf 109963645616186) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691405495) (lf 107598678076773038304034852) (lf 1729451533659799616)) (node (node (lf 129205167022243) (lf 15435874383) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453641) (lf 7315742763) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 745549) (lf 62129722662989)) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (lf 12282388643) (lf 14698569875) (lf 1085498367919587504)) (node (node (lf 6509830175) (lf 109962437656616) (lf 6509830175) (lf 6509830175)) (lf 4362575931) (lf 140202833862871) (lf 17114833147)) (node (node (lf 127005338427555) (lf 125357211287616) (lf 127005338427555) (lf 127005338427555)) (lf 4362592305) (lf 1071984270166999238) (lf 3211535))) (node (node (node (lf 1237127) (lf 3277151) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (lf 7315497029) (lf 139104396091621)) (node (node (lf 118209782161559) (lf 12483354682) (lf 118209782161559) (lf 118209782161559)) (lf 93696104730988573316399126) (lf 103367511432038939215052822) (lf 1007667)) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (lf 1024061) (lf 123709890896033) (lf 1139548161054703836)) (node (node (lf 92919941079177) (lf 15436636262) (lf 92919941079177) (lf 92919941079177)) (lf 811075) (lf 13282160193960349040712) (lf 3375401))) (node (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446953) (lf 663631) (lf 62129856897071)) (node (node (lf 1269787) (lf 16107044871) (lf 1269787) (lf 1269787)) (lf 3825655849) (lf 14698569883) (lf 2007157)) (node (node (lf 3020234789) (lf 13893025846) (lf 3020234789) (lf 3020234789)) (lf 35738356211743) (lf 15772475619) (lf 140203706269886)) (node (node (lf 32438613270563) (lf 131954818023496) (lf 32438613270563) (lf 32438613270563)) (lf 7822338331541218279556) (lf 128108474212521) (lf 3375413))) (node (node (node (lf 1433735) (lf 3506545) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 132505178579089) (lf 9372022478413690945710)) (node (node (lf 2080595991) (lf 1695896) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 1135030266232520916) (lf 13798732086115580952630)) (node (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 106115691372719) (lf 130307766132901) (lf 3227907)) (node (node (lf 1053944579064422562) (lf 2031695) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 99135754527527676485877828) (lf 15906726115) (lf 3522875)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154468903) (lf 139652339056726) (lf 3154468903) (lf 3154468903)) (lf 1679555) (lf 62129722466349)) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (lf 837769598262853778) (lf 1098999269653364932) (lf 1085497268139327664)) (node (node (lf 106113677910169) (lf 117659019165736) (lf 106113677910169) (lf 106113677910169)) (lf 499771) (lf 140202699612319) (lf 17114816747)) (node (node (lf 8486285992611741450374) (lf 138551351017536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421857) (lf 1071983720075411622) (lf 3490065))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715651750) (lf 16644964464) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 100344827939109294114897932) (lf 139104396091565)) (node (node (lf 7895918115861830975622) (lf 13422362631) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091735) (lf 118211594469526) (lf 111830139851395718072385586)) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 123709957996704) (lf 1139544861982818492)) (node (node (lf 128104984289447) (lf 2031811) (lf 128104984289447) (lf 128104984289447)) (lf 1859779) (lf 128108608659625) (lf 3522857))) (node (node (node (lf 7379454317793767399558) (lf 3441003) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 106114751783085) (lf 1712335) (lf 110621361578709332567638062)) (node (node (lf 120409073901723) (lf 16912539772) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 6510321755) (lf 16980582645)) (node (node (lf 95119098552483) (lf 125356540198966) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148527) (lf 1876069) (lf 8523849793)) (node (node (lf 10994736881380318601250) (lf 1736783) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 56630687899719) (lf 136904835670185) (lf 3506485))) (node (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320616) (lf 132506252353681) (lf 7584194609)) (node (node (lf 10805829783) (lf 15302066276) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550600218) (lf 1826911) (lf 16712106168)) (node (node (lf 56628003282983) (lf 131953878499386) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 9003074085041039229092) (lf 3293443)) (node (node (lf 90673421238059478307651620) (lf 17046683727) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595147973) (lf 16040943787) (lf 3440961)))) (node (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 16644833376) (lf 7449600047) (lf 7449600047)) (lf 1925327) (lf 68726792233005)) (node (node (lf 1237015) (lf 1245191) (lf 1237015) (lf 1237015)) (lf 34638441930791) (lf 1098999269653364932) (lf 958547)) (node (node (lf 123705863905425) (lf 131952670539816) (lf 123705863905425) (lf 123705863905425)) (lf 8389107771) (lf 9371950412022486253726) (lf 16846119099)) (node (node (lf 1384489) (lf 1736771) (lf 1384489) (lf 1384489)) (lf 869299194305118384) (lf 57731273498665) (lf 3440927))) (node (node (node (lf 92918464454789) (lf 3375461) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416622121) (lf 17047683198) (lf 35737416622121) (lf 35737416622121)) (lf 14832738501) (lf 130307497500845)) (node (node (lf 101715094462601) (lf 1736711) (lf 101715094462601) (lf 101715094462601)) (lf 105015642742935) (lf 1794139) (lf 2007219)) (node (node (lf 15235113123) (lf 138550008840236) (lf 15235113123) (lf 15235113123)) (lf 138551150198956) (lf 7181475939) (lf 115457101795695841518534718)) (node (node (lf 128104984289417) (lf 17047249022) (lf 128104984289417) (lf 128104984289417)) (lf 1459221259950268482) (lf 136904835915977) (lf 3391789))) (node (node (node (lf 112159850864772) (lf 3244399) (lf 112159850864772) (lf 112159850864772)) (lf 132504104607919) (lf 1712209) (lf 132507192090799)) (node (node (lf 119859250946194) (lf 11543969836) (lf 119859250946194) (lf 119859250946194)) (lf 136901614297241) (lf 8389369933) (lf 16980549845)) (node (node (lf 125905692598437) (lf 138550679928886) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 107598678076773038304280612) (lf 8389533793)) (node (node (lf 102815948431523) (lf 15033172047) (lf 102815948431523) (lf 102815948431523)) (lf 8486430125394151096454) (lf 9150666052579047833768) (lf 3424567))) (node (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1466419) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 12819095707) (lf 16912679036) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 69825364451415) (lf 2056315)) (node (node (lf 88858040197222780681601030) (lf 12885450816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833775) (lf 108203214782563847118798918) (lf 3482023)) (node (node (lf 130304007577771) (lf 15302557796) (lf 130304007577771) (lf 130304007577771)) (lf 128106595131529) (lf 1941613) (lf 3195205))))) (node (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 17047388286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1044945627757707400) (lf 59930565189677)) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (lf 3691405347) (lf 14295916691) (lf 132507057660081)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9224218816401005428890) (lf 123710025195735) (lf 8523833403)) (node (node (lf 127005338443943) (lf 14228652096) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 131407277777095) (lf 3227913))) (node (node (node (lf 319495) (lf 3539287) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 16644866148) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 139104127639781)) (node (node (lf 118207768879251) (lf 12214255623) (lf 118207768879251) (lf 118207768879251)) (lf 93696104730989123407855638) (lf 103367511432038939215151174) (lf 974899)) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (lf 68723839311917) (lf 123710025212113) (lf 139105067049149)) (node (node (lf 89464347826474012186542088) (lf 15301640259) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 565315) (lf 62129454227497) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 3359079) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 15906480269) (lf 1957999)) (node (node (lf 101165338640520) (lf 15301640199) (lf 101165338640520) (lf 101165338640520)) (lf 855784546461073558) (lf 14967070931) (lf 1859763)) (node (node (lf 55528088969251) (lf 13087719478) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 15504023779) (lf 140204511707358)) (node (node (lf 8560118009301034107016) (lf 123158724870216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 132506789388457) (lf 3359023))) (node (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 270349) (lf 1597592) (lf 270349) (lf 270349)) (lf 864792845495894168) (lf 139103322218709) (lf 7986798679)) (node (node (lf 1026913085091496068) (lf 12482895930) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115691405487) (lf 130307766132963) (lf 3162371)) (node (node (lf 837765199746654370) (lf 15436734566) (lf 837765199746654370) (lf 837765199746654370)) (lf 48933166964745) (lf 7449960491) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3539273) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 131955757547606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 876635) (lf 62129722662957)) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (lf 12282388627) (lf 8043744303020015894674) (lf 8892402629997261095088)) (node (node (lf 4362346513) (lf 11274936360) (lf 4362346513) (lf 4362346513)) (lf 35738222026797) (lf 123710025162911) (lf 16980599019)) (node (node (lf 127005875298467) (lf 126456722931776) (lf 127005875298467) (lf 127005875298467)) (lf 96716463925156082222497824) (lf 1071984270166999206) (lf 3244303))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 16644882534) (lf 12819226791) (lf 12819226791)) (lf 5167947789) (lf 132507057823949)) (node (node (lf 118209782145171) (lf 12885426183) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957927) (lf 122609976533143) (lf 811091)) (node (node (lf 11476967587) (lf 13892943916) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 123709958095056) (lf 1139548161054703804)) (node (node (lf 128104447402149) (lf 16107044931) (lf 128104447402149) (lf 128104447402149)) (lf 1614019) (lf 132506789404901) (lf 3408169))) (node (node (node (lf 7379382255801213173892) (lf 3506535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695639569) (lf 647239) (lf 69826438324327)) (node (node (lf 3959676955) (lf 16107233392) (lf 3959676955) (lf 3959676955)) (lf 35737953558569) (lf 16846119067) (lf 8389566565)) (node (node (lf 55528357437477) (lf 14228570166) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956087) (lf 15504007331) (lf 1148555359906676926)) (node (node (lf 58827831877675) (lf 16644636744) (lf 58827831877675) (lf 58827831877675)) (lf 8412634141899923931268) (lf 136905372803273) (lf 3391797))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 132503030800529) (lf 132506252353737) (lf 1974385)) (node (node (lf 4228112407) (lf 1736856) (lf 4228112407) (lf 4228112407)) (lf 94902964506261946789871642) (lf 1135030266232520908) (lf 136905641238713)) (node (node (lf 30239321546787) (lf 123157785346106) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372703) (lf 128108474179749) (lf 3252619)) (node (node (lf 1417261) (lf 2031823) (lf 1417261) (lf 1417261)) (lf 99135754527523827993837576) (lf 16846266603) (lf 3277119)))) (node (node (node (node (lf 11074084997) (lf 3293515) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (lf 1794253) (lf 68726792429645)) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (lf 466981) (lf 120960574963908) (lf 974965)) (node (node (lf 123705863954585) (lf 123156577386536) (lf 123705863954585) (lf 123705863954585)) (lf 8389107771) (lf 140202699579551) (lf 17114816731)) (node (node (lf 8486322021408760414342) (lf 139650862661696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691389105) (lf 1908841) (lf 3211543))) (node (node (node (lf 1188972292932182022) (lf 3514795) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 132507057627309)) (node (node (lf 7896026205551422750854) (lf 13422878792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642841255) (lf 122060220711062) (lf 2056437)) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 123709823778976) (lf 2089087)) (node (node (lf 101716705222821) (lf 16912449603) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 136905372803303) (lf 3195179))) (node (node (node (lf 3020038157) (lf 3539307) (lf 3020038157) (lf 3020038157)) (lf 132503030849709) (lf 1695943) (lf 110621361574202983892762670)) (node (node (lf 102265185853586) (lf 17046683655) (lf 102265185853586) (lf 102265185853586)) (lf 136902151184567) (lf 8389369947) (lf 16712114405)) (node (node (lf 125905424130211) (lf 126456051843126) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 59930162520133) (lf 8523751521)) (node (node (lf 96218878664867) (lf 1736911) (lf 96218878664867) (lf 96218878664867)) (lf 98531217785703672605851654) (lf 9150666052579048063176) (lf 3522869))) (node (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 8855446076609906966728) (lf 111225344864161882050265136)) (node (node (lf 12819112095) (lf 15436284006) (lf 12819112095) (lf 12819112095)) (lf 94905178115550791936065562) (lf 53332690034775) (lf 136905574121656)) (node (node (lf 56628540153895) (lf 16644522042) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 9003056068993060733092) (lf 3326211)) (node (node (lf 90673421238057828838834188) (lf 17047347326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 128107132035271) (lf 15772442795) (lf 3522881)))) (node (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169894) (lf 138553498501216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1794243) (lf 110016382146554406048989228)) (node (node (lf 47832447049751) (lf 1245319) (lf 47832447049751) (lf 47832447049751)) (lf 31339772698647) (lf 134155184283844) (lf 958515)) (node (node (lf 123708011454617) (lf 16644374568) (lf 123708011454617) (lf 123708011454617)) (lf 4362575917) (lf 1843297) (lf 2072701)) (node (node (lf 57727112241189) (lf 1736899) (lf 57727112241189) (lf 57727112241189)) (lf 869299194305118368) (lf 62129454243913) (lf 3359011))) (node (node (node (lf 110510650499205) (lf 3391845) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (lf 15906480325) (lf 139104127393965)) (node (node (lf 101715631349897) (lf 1736839) (lf 101715631349897) (lf 101715631349897)) (lf 855785096552530086) (lf 6241869851) (lf 2056419)) (node (node (lf 8338730055520019054755) (lf 139649520484396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 138551351550124) (lf 6778806307) (lf 140204578824415)) (node (node (lf 6789194545579406164104) (lf 13422420040) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 136904835915945) (lf 3440941))) (node (node (node (lf 112161729912964) (lf 3285391) (lf 112161729912964) (lf 112161729912964)) (lf 106114751766697) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 270363) (lf 12215058486) (lf 270363) (lf 270363)) (lf 106115288604825) (lf 123709890978005) (lf 16443547861)) (node (node (lf 125905424130181) (lf 139650191573046) (lf 125905424130181) (lf 125905424130181)) (lf 69823216672815) (lf 107598382910851810972958756) (lf 8389533761)) (node (node (lf 129204227498147) (lf 15034081376) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489704943750) (lf 9150666052578913616040) (lf 3473719))) (node (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (lf 450611) (lf 1728595) (lf 132507192074449)) (node (node (lf 14966579355) (lf 17046896766) (lf 14966579355) (lf 14966579355)) (lf 7010609527555859234970) (lf 52232909938719) (lf 8523849851)) (node (node (lf 88859811120685952352403462) (lf 13087801408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 108203214782563847118798886) (lf 3547567)) (node (node (lf 103915460059301) (lf 15436775526) (lf 103915460059301) (lf 103915460059301)) (lf 128107132035209) (lf 62129722712165) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27dc38789bd140e294458086c10d6e2d625d3c2e514c92e9636086b709312e8e3868a070d6e1c3c4de89f714a21b0424c4ba18d821adc24e4b9f886e12525cec5bd0de11df63be87b0844308840f54b9b8d6e1bca5ccc5af0ae92e5e142834302ee2dc455281a89027204c2084b95907e1eba5c9c0ad09692e4601981aa971f1d8c51c4b8d815a0b025c5c2e30de92e262e486f0970f1adc5c2c2dd0de92e0e19b8732970316d42ba4b7f84da1a525bec0b9037d2dee2e9869496f3060415f4815878e15e23b9c4110ee620523e8c17306aa0a923bdc7d10fa61dec3be888910861c8c354855c95531b5c5544b7786260a0453c4b3f8a8e16d459f4a81822e2a025bac0ad05852dce2a383d90b6616425b8c6e902ee0a925b7c025004e0aa25b6c59d02ee06925b5c6cb0612121407d80d896d305dc2d181a696cf1b5c2e186f296cb138c5a04b6389ce127a40fc891103d05ae1458365060505960b2800702d52d86368832b05312d7e08d826b05be0e8a3f7c79110be1fba5aec0f916b7022c03a4b59878e12525abc547078616cc2bb4b558dbe057c1e5857696a7197c3498b3506ea2d46288874c969f1b6c38685470cca189c2c787490bf615d40c1818706d605740f34b4d8cb6188c3454b4b8cb215342c64b498a0e12242584b47815201d25a2c5090e8d2d0e08f85369683121424a4b3f82ae15d259ec25b00e92cee31085490ae52ce602183c5080d2cde35f874895d31c345744b3584e2097403a4b3388e601d2598c4750a692cbe045822700e92cb6140830d05312cae29d855c948b29141524b2987be17041ed4b278e0e0bc2592c6a90d5a2c8e2b08b2194b60a6258fc151144d1cd63728359054d1cce39986b70e692c7611781c496370f0c2b94b199022104258bc5110e952c56187897895cb0c345724b1386f20dec03a4b11931a18b44c84b0f8a1a1d2a586c155037d2c2e0ee830695ab0d9c56a4b0986ee0b02583c2e50baa1be2582c5cf0de12c0e362849888cb119429b4b018e1e1c442124aff86e60dd403a4afd838a04b40e34afb86ca0b0257cc18500e92bde36a86f095eb0c7c191893c95e7151c2b94af184c618d434a4aef86fe0b02576c43f087a1cb2575c70d0e592ba632f874895cf1b4c4fe4ae586860e3a571c71906112b861ec84b495bf21ac4454add8dbe0f0c2bb4adb86e21d2256cc3af0762101a56bca5b0ac12b561b4807495a71b5437d4ad1830a0db41624acf844a219607b80748f371df43e9477f8efe1e6a3e0c86b0f811ef63de8864959b096403a483f910e20fa565c1c7038a04b40b44ac98c6a1cba563c48509312b162048407086e0f42561c11f01852b06362849a8f7b221c3de4abf8db618ec39747f38f9e1fca3dbc8810f6d267e4cf8014957b11bc2044abb85ca0b7c4c94ab9917e275c03a4ab788de14da55ac48701352ace3df884190fa21024b1c963115a0052558c11f01912abe50b8a2b14161434556c70d0e8d2aae13686928f53217c3d44aa98b621bc2553c34314bd159e2b386ca954b29543d64aa381fe0362550c06108221e344408810953f0edc24d4a9d8b861bc254dc70d0e5d2a662738498906b20dc41a4a978ade126a54ac4830969212e43e884a95270f2c24e47e38efe1f8a447c891111d2a462a385b50b1d2a3e24886ca951b120c25947dd912a21f43ee4a8b912a208643e882095131a6c34b8a84950f117433b4a8582ee15fa3ebc77f0fad29ae24184b08edf1dbc53589ce9507121c24c476f8ede243417289ce9503047403a476f8e8e197c3b78597139616744e789c914ff1b5c3784a7d8dae1bca437c86f0d6929ee1368115074529e60a6829894e70cac534c15305311f6609a819a8edf1dbc4e747818232048403a476f94d225243b789d10e8e197c4e586470e960d04539898106d6259414286d1062e1e0448682e114a61b644e147818dd20b340bb82a50fb21f7c3c0877d0f9a213414c857f028205440a68539139224b42e18a7894e70b2c47483410dd229cc53582e5121a1b44191827f02ee0a943ec87df0f021df43e6884d053215fc0a08151029a14e44e4892d14f31b5c53bc6310ae929d61378045038929ce1a086e90b8617444e4890d0a7605dc2bf884d0efa1f7c538c27f054929a653489ce94df054414c4a6d948e2222442c887110929ae53289c294d323a44e18a6785ba299636c86f48edf1dbc36e89c2891b12343654a638dd214ec0a781770aba15fc530c83d108f22444234a5f8dd20b3c1208177071e0a943f88a5591221f62529c5d10de51dbe3a3865b138226644e78a550cf2294a3b6c0010ede1db252ec55d14b71f4c52cc86b108529563a58a550e8e197c4e589c11332196c32386f314a60b242fe86350c5a24b44e481530a761b4c2ae883d10861e043be88470fa629644a4837106ee26044b2831f05020a6252cc2c90dd209fc2bf829902ee0c7c48682e1130129563a3865f1396196c2cb89cf0de6295431689c90b3a295e48682e511d129564e0899914a71cb452889c28fef1dfc3fb4a5189c613ac2124a4f86e20ddc19c4a4d80ca019c1c04a4b89ce1cb2524c045018113c621184f0948f1dec3e84779882220643bbc0010ef21dda3e7c8870f9d29160bd81790ed701843c687698ed61da4000442188420052521c17b0c9a15fa520c3c30929) (ReplayFast.packedGroup 6 0x1b7c2bc48bf9232182c48e48bb8d6e1b0424d48b38d7a1b2424e48a584fe0a9a448c01110f1221e1d7849c9103007402e487f8022215a43ec5b5169d21ee1428aa68df71b5437d4015919e0052439c8c510e521c646a887090d7227c435486991a621a242fc8a910bd215e458885690f322fc4cf485591822152429c8cb10a52136464884c9077236441d4837914620da417c8a5105d209645b882490ef1c445da487588ae2ca2212c8bb08490ec601883b08fb300bc3ec43df88ae0f7a1edc45707b50f7622b83dc87af113c1d483d6884b22cc212401380261092004c009084900460088424802b26c400a4873934a0052438c9b9002921ae473801490d326d400a485f928e005242bc97f002921564d0801490a726b400a484d9352005241dc9bd002920de4858014905f24ac00a48259332005220fc41f00290ec61d8801487670ecc00a4415882a00521d7c3af00290ed61da8014882320bc2084061905e0182000c82f00011e2641787888ee3217c3b8454590f2151240ec87910a51ff64408b188ff322043fe478b90fe1e2a095c7f902551ed63fc87b48f8b1fe43e247a590fa1e92404c87d10111e8e44387a28f1f221c3c747e7910e1f9a03ec83700f9206e41b8824901b20dc406479f90d61e7a3cec86b0f391e4e4358792902f21ac434480b90d621323e4c86b1015087e448821e8f2b22443ca46ed90f61bb235ac8750d691f1e43b86b48f4b21cc35a47a390e21ad22f4c8550bd11e8642b85e88a8b20ec2a24435903610d23cfc81d0869104640b8410843f1f1c10f479d8f92087a095c7a502551e563cf812a8f271e8c095478f8f4204aa078c79d01e101f63ca807c80c31e4c030478b8f1601823bac78f00c100063ba80008ee31dc40004a458dce291258bc36b162d2be616c8af8975f2fa45f9481188a620425cbc3ad175d2c961678b968ef71b3c3bd4ad98d322c92553c30f154d2b1656c8ac494c716745314ae585962b9237dc2e30df5290e3748a4294e71b3c5394a7b85be29ea5dac48517692d8e36a8b6296530ec45944735850a1cd2558c2e3156105fe013817e82fb009c0be4545875a151232ac4530ca9194e22986528caf114c32b450588a21412281c4510a050ef61d383bc8073008c01c4037804600da1ebc02907ad028601280a095331b7454c4bdf8b762f7a627c377189d2eae1708baa965f116c5974b578dbe2d5a5aec45916b9316e36e8b64879b0ebc1e6405180560142026c02b0099013e015804e80ab00ac02a447b88aa11ea23cc45508f111f622a847c88ef115423b40b5805a02d205bc02d016d02ce01680b28fb308a43ec4199805e06620cac02f032919ae22d866a832700bc0c9419b805e066a28dc4590a35123e1d9848e879f0ebc1e74553876a154a28ec4590a39146622c851887bf0ec41ef43db87620f6a336c45b0cd9065e017819687bb0ec41ee40538056014a5f0c22d17c13166238807498af14ec2bf4c5586e20e8a629c50d0a6131461ec858c8f231e440304c4f8e321d3a626c03d037d312e04e84b49893077c1044c4782ee3116323857e8fdb1fe43f64c4385e61f343f2c8910fc92b3e0458ace9883152c09f4c3f8d62157261ec0af058130ee286846f0a5d21be448886e987309a412b807483bb07741804c3783be04fa408c4110ca62044440885a986b011406540b181620b02619c6c30e9530c626284c30e9530be3318690985b012c0654c2b8d8a1b042fd4c298cb61d22613c8db02a223d2612c43908861a42611c1511449308623a8690827304e460fc1370d95307606c83028a030dac3a644fd8a0213f45504c1b8cbe1a3260cc6650e912c5e38c8b16966f116422a85348fdf027401980c286c70d8c3f780608f23217c3c843058cbe2cdc5ec42ff860a1b0c17f4c1782a224d260ac27f16e1300e31b869097e72fcc60143d1875e0f42609c33106d60e82608c5b90cbe1a4a607c65b181b18943484c0b85be0e92604c79b0349301e05384b2980b073c1784af985820afc0548af898071a4c34a84430bd61092600c11f09d92ffe21e843908012ff61b7836d00e92fee1a08b7097f32ec43bd829897ef054c0a6891897eb09fc53c4bf3875e0ec42004b5195fe2d42566c26b15992fc61be837f00e92fbe05680c897db00b401580c897d7011404844f1883213c25f4c45b08aa1a4a5f3c5470b1913ce2e2857289db13cc20b84ec97cb151c5ec4be384da0e8a5f0c5f503d12f7e35c81870cc2163a3fdc6b90cbe16e42c74767890213dc25343bb87761fec43f876700011ffe43c87fe97bb1b644c34bdb809607123c3c8790f0d2f6632f858c97af153c3654bd58c661cb2568c2d315a12f4e25a84b70912146a5c7c5b7171d2f4651986e912bd2f3e50a86eb12bd2f3642387ac97971b645034bc98ba21be25e3c321132d2f161918996903320642084bc38906126a5e0c76114412efe0a885a703552e2636b8b88977b0b9c37c4bbb8a7616745b68b950ab92ee61708ad2976f09fc1544bb589c613425d9c46307e1219616182c1045e219224fc6c90935125e24b86bb093d2ec636786ad0d621c8c421855c975f15042a18778975b173c37c47b184fe2d823cdc79b0f612eae35b8a5295bf0f542c0425584ca095403a484395be210a3c6c78d00c12ea61db849496030b8c5324a518e1a)) (q (ReplayFast.packedGroup 6 0x1ece3d988e09913211c2be4c4582a232223d9c7b312ea1b546228b0512c931163d98975188a2c644b94c4592d6299436a87b312ea25ac669830b1a5a258403e82c905ca0b7448289410b461ba40bb86f10b8625c429d8d2314de0d041a787cd12f62e8c4238c450e9134d600f83cc9a670f542be4d318b7e1bca68dc4f50e8d29be13f8a6e8f6734b44b087b31a35317638884e30e61249e62e89269a3f29944b54d1992d6299c4704cd392d23464311863319a6347c5f94d2f85c62d8a696c6d517162382695c26b074934a60a885608f671b543d986f09a2f08cc33547b38f662d8e36a86f48f6734a436a8b630f66345c2b5872b168225aa5b1c96b16c60b944704b638daa139c6948d2b0e620c2c4b882c90b2e17f403e890511c20b744a0815104fe0a643e98a590aca0edc5b14d2b92d21b04388870f092a10fc5f94d298daa25ac2738d27974a1cb2692c0f90a39348e164807d05ca24140a8817704fe0a944d082989a4321bc3e64d1f8e221cc268cc72f0e661c3c6694d138b4205dc32582a919fe15fa669c96909c6344a640c70d0d9501f603e896a915b0f5466948ab9036213a3d9c9690f661c443878d1717e613a439947b38e621cbc2708d1680fb01f4369897080fb1b34368897900fa1a7e24284e3093101f645683c70da225e436689691a2e2fcc387807d09221cb203ec969115a0f1c5f985490da225e43878d17078625944bb86cd0d3e1a6c34b88ab12ce2a644b78d190aea32042cb85c30b9625cc4ba89051a362584682872f12820cdc1668177124e053412281a50f5a1ecc52a884716e20aa45448a4301de192c1b18111006a01f268dc76312dd34664bb88ad0ade1b3437848ad8da225e44bb86cd12d2316c68b8d19118a346c2758bf309361b444bc870f115a121c68e86d112f21b3439783391602238268ec15902c2108268dc49d0d821cb268ccc5b12d21b142a48d130939345e4b486270c722fca68ac5470b21344e2758bf29a230364184431d863a2582687c22f04621d22686c50d0dea1aec2584d0b85a23262684c2291a11077614881dc9a1304d40f44b3d84de2cf2683c6f10b6e173c1ee4d0585ae1bd257dc28b15f5340e237840a9a0305dc5b8858319ff202c3ef4cfd8d921af424c4cfb812a02da67cc1370325316629885370a22316267bc4e508c933d626f85090a6133ce45d843d17492d1e16a8bfd057e0b040c88b46999f181c6674cf189021de2677c4ad0eda13fa676c0ad152933ae0f2813e99d30a3414783ae89ff204c27f87748ff3053c122860f17750a1e14387688f0b1fe43c24cd38dd2168c67486b10d5e2dc466984a699d31ba40bb82cf0b02214442787e310362dc435984a6980709a42368c0299cf1b7c1e18ac10aed33962868a6a95831ae45604ce38cce1d22670c1770351337e53c814d0fa61df45b44cdd85ae323c35e82c099b718646424cd98b22163466bc231032533562e486f899a7206c3f04cd186ae0d543ba4ccf8a7a32123e8c2850fa1333635785809997196c664c7150e8d331e409853f0ed933163db878c9987153c0c7858e998305143b447cb850a2dc2128c7cb04a132fe1b882c096df2dbc45341478a7e051a65ec4890d9532ee0a1816f034932e60b982a4996f152c2bc485b82fe069232bc85b0cad32d64f9801300120044438489193ae224262fc7110e1e23b40048c5e99671b6c316872c98e732b46394cb198e218cc4c84caf8c6a18fc6554cad8c5a18e4655c9eb00260024008801498e728944f18633002600246394c9f8c6a327a654c16d0afd329e49c862d126921fe43f8928994b0d043a44ca3848a09344944ca186c20d7c3c64147828e157262fc8ed0e1e1c4462f4c9f8c76289264ec3b3076a1b2a64dc3ab075a21ba64cc9111931225e44b880b0af932660048013002220da648c337192117fe2ff853d0ab913ce1e084f2992f27bc39987310c4618cc3888bb4992b0f042d98572912300244484c938c8e1d22648c3a5073e0dbc12a4c8f85ae1bca638c98518e132362ca89e6982f053460b4c8b8f3606aa1a9c80b0fa50d461a883530ee9322629d859d0ab9321e2b08807907e201a642c14f0ab9320e4a680130012004442f4097812e1b2a640c5470b6215d2545ca8b094d31fe113866a98f71ba40bb859d18f531f60bb8c7b8a7616025f9c00917e531e62de858e98cf1b6c5134bb580122ed2630c9ef18ce31823cac1cd0a861e5263bc24300ae07e263ac92f127218cc631c00918c531ce008884c98e3004c008800910ad31be3da880e90ff1cc438887330c7e18ac4c28c67002621fa636c0350ed531764b48c6718b931ae2f38c6980021eec0e94c678e621ccc38787110c7e0022632c5b70de5318e0088013105d318639887330e1e1c4431f8bb498bf004c008886a98bb1cc4399870f0e2218fc5f9c0130022258a448c01311212ed6009801110d12d3e0e5876a965317f42ae4b198daa2c0e2db86f095c7019413b407d80ae118c03e4aa7829e06aa4dec6e5054926e6332858c936b03ec04980b6936311d429b49ad8cca15342fd49a98d722c0a4d2c09d01850e6e1b2833105aa0e6c12a80a905160b024d0c7cf0fb5267e36f89998a921b2a4bfc28b06ee2b8a4a3c2930522107a495c6df14810a0e141876c9217110c473c43f093900f601e8090918b) (ReplayFast.packedGroup 6 0x1b4c6224a6f859a29ba675c55119d52fce38c87150e2e2fca13dc45708b6164a13ac27500ce09ea1f8c5a307e133363758ccc92db168c4b64cdf84fe337a703c3a71c0d1dae013876a9a271b946894d018dd2340227fc45109fd13f622884fc98b32cdc62c4d398dce34e2595c5a116550eee1d383ba99e30eac67848659be22192619c37f186529be3698a6e9aff16cc6bf4d198b9e3462683c0311a0d336e3678cda8f2b0a243ca4c498c523122626c26118992e662a38b988f6716dc3d9431d86460c72640c6d5190133ae1488cea992b151c64a44f38c5e13ca63accad18e9360e2dc8d829b171b645ce4caf8c5a362a656c62b195d329e3138cac993f327c65349ad8e2a26b24dcc54d1371318e4978c6297e725a45f94bb593de2ed26e3c02f1b8d2206220888090eb00c443a43df80620f7a1eec03107b931260ac8c489c4f27dc0048e269c9304d40ca4e478b4209340d24e458a6a390e261851c9c830694637c79b05310fc65b48c6f07e138fe04e8033018d38f66c980b69c770f2c24d4e39810a014271bc6cf0b3a14ec0bb827f059a05442b0883d108a295442387d70f6a0aa4538857f053206940d3809f043a0e2418b807b06c538d617286f89c6718ac3974e3188c2167c1f64d1f8f362db2666c2a91a3e1f7c255880b1999330666082989c5f210c3914e2d8786126a715c4df09ca004a714c75f1471389e4fb8013002220ea712c6d5147d388e21b847a9c43280c2418a109c3f14ec2cd855c81f70c2407d8d109c3b12e447d8a1119da280a70dc59f07aa34e640f88471a7212aa70cc28f10d1384e0c48e129c2f0d9470ac28b057d31360ad8c4c9c2716d468a4e1186660e7a707c6270e5d0f6e01883da9c1b1b4c0a9860f1bb5382e2a781830b1d2b7e2cd853b15bd382614f85809c0f0ee43bc4e0591fe238c3aa88fc9c070b0c08082be9c0323f419188e29bff29842be4dfd8e320ddc3a44d478eba1d7c4c5478f8f1e21223e3c81b0f8d17a632481cf0bd10ab63748d470559346e3238d1a9bf7161c3a34df99b6637d26fbc7490e8e041428c4df585921bd26eccdd911bd37ce24d8499087a0f3a6f8c02d005e0b0a6f7c1c1002e07126f6c5f30d9537ae0ad81c696f30a345bc4de982921db26f3c15f038d379621f86949adb17546b64de3887e0f426f0c3650739377e1b98ddd8cc61d226edc53b0b3215726ecc2cb11c5355e36c8d569baf116c22c87469bab14ec2cc857e9ba7012c0e34dd18092071a0e8c81303a21dd26e7c5091b9b1c5c3a54dcb8a9a19642ca4dc9851a063c1614dc78b160f726e2c6d912250fe61fc80c69b87236c16888e29b8336fc48382cb120536fe16882cd128536f600c83d09b770a341d84db98ec236de3b18a369b6b001400781669b671b644774db1865a0c844ca4daf8da21f3c44282990d5a1c8a6d6c2810e0a310c5b04b5b93de189c31c8bb481e703cc5ad4dab93de18cc3118bb4845f08ac117813e997b1c5c65e4da986320bca6c8c4250022004c1d983b11b2221526d3c0130022002421282951939369636e8498998f14f46634da385be09ac12c8bfd00ea368605482c49b3f02940634d9d815203126cdc3b7092d366633483730e91365e04380ca9b2b02a40644d93819603d40634a4b8dba292a6c8c50d0961363e0a5876c9b1b18d419c4d8b8b5e36262a38d878db615ca6c2c20f040e18940f64d838cb215346284d818cb215342c74d7f8a8e2dcc66b8c50966730446ba8b329afb1b6c3984d7b86e20e7c1ce8c33165d2f962d78be49af30f646764d778a1a1d1a58dc6df163535d632f8747020a1d224bbc07d12ed35ce66684a696a309c459a868116a135c6131868c9adf1b646a04d6d85c21be23b5c17302de1daa6a8c1030165351e67f85809a3f1ba441388230fc6202c15486b10b0125e62db89789a3311bc2008409003201340428087156e14d453ec4c3175d25e632f830517b2164c2a78975845e064a143c2870551259628684b68f67351c5ec407d80fa25943d989751ace25aa3d9ca7d12c21ecc3af897894fb23841718d1e920b0b8c37c47218db21bda03ec8e100fa1c8448248078ab6201c1f6472185ca347a2abc5cb14f901f64708d1f05c6258416487b312f20c8c6a8807d12e2155c2e18d708aaf3544378407d9a32250413f87b312f201f42d4815114de1f343e988470efa29644b58d6f0e421dec305855712ea35b44b6c6e902ee2da41f185808e4335bc1db8d1912821ecc4bc807d09a6125423f84830de225b43758d730aba1c844374d738f6625e429d89730b6e35c63af89749adf1ecc4bc807d0aca1584305853b12ea35b658189729ad70dc456d8589057d35a616d8a529acf1b645824c3f987e0a62595c60b02a22caa6b2c371166a1a0456d874d0d86040c5774d638e9a1c5c28c4c3381ea03e46194d618f9235526afc6d705b6172c3794d5d811a100a654c6471951356e2d38151034935661e184969aaf175437b4d558b3e0f541f84d5382a215926a8c6d912d530ce61982c09a9f0fe408d80c89a9b0a340c782c69a9722ac2564d498b1e351e35c86f09a8b120c54c4d43887a0f42058c4b7096a2f4c3648105016134d669a85729a83120c24c4d3f908e201269ec483092934ee2538d398d5e15f269bc54d0d9534b624d8d238032031a669c3c50935))) (q (q (ReplayFast.packedGroup 6 0xb3413f8693053208dc3e9877d034a168c3a989c11a32277a034c07300d2115422c845b0e9a1bcc349839704e5024e2e186d7033a01cc0348c8f04e62fa2027c1b1009e17f44f5841d08261554188892f0c8a2eec2db850113ee07cc4f386d5033a106c20e84130da6311442287f70fae30744bb809306820d944c28241063e342c1c7875b02122cdc4ef409385161c4c20d807300e20c2406c8093001e06541634c1d9bea2dda0f9c5b7129a279c36a892f029e1b4c62282cd04fe2acc76181f31d9d2eee2aa841d0826191436a892f029e06742fe807300d2115422d8693046e09cc647894d04f6279c559c6d3059a2eea13dc45700e6116c2c6827b0a9e064a188c1b1033a17f44f58457083601cc22d8cad1cb62acc18889e70b6e163413d86b90a9e064c647875513090c462fe831097e7054416681a686232acc196831097cf0b3460a4ab38d9e1164209845b13ee1d346eb8bf317ce279c18b8ab297cf27dc6eb86bf08ae116c2db858c95670a0476182d1059a26141b8894c8623311442287d714de25343aa89851cee275a0d8c9eb122206c413189ef0ba22fa20fec3710e9906c648881b113dd07ae28089f6836307f449789eb083610742e8831113e631cc36a8be9036234c40f589e686233b141884aab88ae116c5f34311883a104c38f86450dae294a0fec92f13d607f44f9841d0826191462789ef130a01cc038845908b60c446af83810eaa1d344fb41fd93d607f44f3841b083a07ac63945018e1a375a1c1c47f093107ae2fe845508b607ac4c28ecd155507ae29d81530da60e0c2ae88450fae0c7c75d894d03d61b544f743838b3627bc4e08b0711d907ae6b489ee809f17f44f5841b00e6107422a845b0392013c6568c7518e607ac0f48d09001e04ec09e850112223b345558be9130a08dc55989ef0e26106c03980710daa3afc6b4873707063072559c1c90bfa0c2c39486d302a607d43df89ef148e35a475d894c8a03115c22d8c8d0e262acc280898513de1b5475f87310eb6277c27389d68a0327bc22d84590a0227dc3708eb1129a05dc16686d3188a298c41e873914aa29c2767c8451d9e26145c588ec9d9f1f140a78241063e07d2559c30b066626146228ab31da107f62dd827a809f27ac20e841313e6013c0fe86451d9e0c42768c241029a07d2767c9ef0b8624144764ecb865639fe1668bf4989f171c1368be883fb27ac0fe8be913e627ac0278c4f1cfd0c464c287550621313e2fe81fd0c620804627894d1d963b362e889ee9d971ba42cb89e30a76115c22c891102ee27bc2e789c1188a20f4423858107aa276c53589d69d83116422d8500989f116422d8c4f13ee1d544c28de105ae27ba73fc9eb13ce39fc20e84130c8a07f44f785b717d139fe20e86310b5e342413d431193ee1c646eb404f93e6072422b8073083a116c4b481ed03d6001c09d812f026a04f40fe820106222614646863113e6278c36785fd05020c5c73f8ec31222013c16f88ec9cff27cc18b828113c61c142fe82c9009e24441668c45129a20f43f28e7f057d013e20d8069082606fc0e085d3079e013c1d2811f09de125c4eb43118c62278c760831113cd3b260a88c4514b62cb2763c2f10fce1f6a188c5fd062227bc2e881c11d8b0b94476431192d20c44367841b083a104c4888d0b05023b0e0a88b2118893b0613d85b713dd3afe22d84590e8e27da75ec31f0da609fc1658e0d02a62c8275dc27f05960a6275cc6cf13f93ace7598a390eaa2642732caa516d936fe6df8e648557054451142a385561a9c1514eb787a23a9275ac2cd12b53ace3af8751132d3ac616b8e169d5f1ac435182a49d570b441a78eaa9d5b0b745ba4eab96da2a9460a4ea98646250a106c20d040e17f40a0855c9847308c48e4ea7944e28d43058a3a9c6f1bac71b4e65931a250c7328b2a9d4b102c20185bd07bd20560ac863d10293a863148ea09d47262c4c88757132d3a8631e80129d3f3a7c7508a230b422892750c59d0b4e28b274fc919123a166448d4e6584fe39945b84e9d9d3a169c2d589c89d3b28942d489cc9d37182c2b24e998e1a3a5e39784430e612ece01a8bb2937b0d644de4e9589c613ac6414e938ed21e9c0bf4e91879622ca747c69308761a32746c31b02a636b2745c6230e653a2632d874c9d0f01844304e85874a0e7c1388afe9a332eb41718d1898531c546144e838b2e1a32740c6210ae939fe1a082f09cfb188c3974e7b8056143429a808915fd301e2458c069cf328ac1a789549cef1b646824e75828a1db2739c5930b1a1afc2a78adb1b32064a738c62f0c4232d2737c2d5058139b634d85809cd71b0c36487470b0e12c2734c34106861d2c38c8976954f16a45534e61890629ac0818df3000a02ca72fce5f0b8628a42db8a310ba224842e789d10b2e398404e8e6712ba02b447e4e67859a0544369853b04fe1ba40bb82a90fb61f7c41f877d101625b64b685609723167429d81510efa296462285610bfa0edc34a840b046e2e42732c7e3108939867308d671409398e331868c9cc3398454a8a049cc30f742db8e5f8de2397636c8a049cb718dc3128cb49cb3078431286590bf5395e1728bc89cab1c6c2f883089ca71b7c56085729ca32c6c727c3c3158139365d18e4b8dba138c3964cdf859a337a456c2cf11592cae3688b2a988b) (ReplayFast.packedGroup 6 0xb747a0c8ff11c63cfe3ad88f29e7b011c0634f3b8dc627e2767cecf0dc21b8c5064f3991fe1b8447b4f378c321dea43ac59510ea163a79ac75f14693cce332854d0b293cbe1908f2e9e631c346bd4963861a258a797c31512c13cb6313857890fb28443738a2e81fb1c3436e830b06523bec54d862b1275026638686dd090621f42a38f0d1e021b2c5da83330a2621dc3a580fd01313cae38a899e9e5313ac78d4f2786ee0a2c1634f258a2e12ca791c18500e93c8678b85769e3f38643654dbb851e36ea784c7151e11026604c80d69e171b6c2748f0a9e3b0024008801310a93c6e0088009002621ca78cc00902c53c5e1e583c7084a3c560088013075d3c4e32f8ada9e23196c787c011002600244294f0d8dbe13ac785c63915d53c263328ada93bf1a8c34b89de9e0f0c2c55f832912753c162a586ca9e07377c2a3865f0b5e1b2c2c78adb19f13c0636e870d0e622a6c2718b5a9dff0f6432f85b91ce53bf61e283ae9cbf1a8c34b85a70dee157472f893a9df71b743988e9709c62ed2584c28b16113be62378ef29def11bc48f86a30d421a5c2ce8a2f1de617f43918e590ac53bd627484e117693bce32f85b90d15310e35186a70d2e1b74273832114960a642fe87d314b215742b185a7076e28d45a08daa85f71b6c38686a10d4e1a5c2738a4b0e622d6c31d8dcf0a1221dc49d8341019a0bec53c8c4312ed3bc61e284969ddf1c6414586ca9c330a3470c4cb19322188c6584eed8c66119c3454eeb89061b747164ee98b66151c58d8b5b090a138c4954ee78576164273dce7b12353b965e9874b0e92145c771c66300e92e462378b909ad71adc35e8d6a9dc334342868dfa9dbf16fc37c4d7b9af62b6a76ec5b70df13b6e6a48ed985661d2276bc9f90dd6253a76ac02d005e0b12769c66f0e5e1cc433c862318ea130c3a34e59876e3962767ca330dce2852766ca190dd2254a762c12d03253b063a3874d0d7e0acc2c74ebf93fe1b9c4fc4eab8cbe163a754ca310dd22572750c94f0dd227fa742c50d096212dc36082b5161d39ee37489029ce30ad454a4e6194461ba44aa4d9189d631c268ccd191b21397e2fe83371535396e2fe8a4a9cb3134c24b49c592921bac4e24e2b92aa1bac5054dd79b4e24342cd891a9b4f16a42ce89ca9aa3354454a82b50e91368e04e8a949a331ba468c4d9192ae1bac5064d6992b21bac5074d6592b21ba45164d5f9652292a182c3050cbe0acc2c94d518de21c346b3865b0cf21cb472684eb002200240098425076637ca68cc6e712a1342e37885cb0b7e17541ee8a0d1923120c73084b4982f2fdc60b8900991f1b142488578991b35442584a7782ba151c53b45f98bf204fa027c04f1cf52b360278acc990b013c7504c6f809e3a12627c04f1c5503ce02780f29873013c6d14c1d809e36425ffc04f1b4d2cce0278b328163013c0584bfd809e35925a8c04f16a12d1e0278b46967b013c59e4bf1809e3242004c04f00110046027801084ab013c12a4013809e004a1cdc04f07352fa60278bfc959f013c5674bd3809e2fc2589c04f16252bfe0278afe95f3013c57c4bc5809e30e2432c04f10c92eee0278bd2966b013c59a4a81809e2a023c0c04f0f012d4e0278b5295ab013c56a4075809e01d25cac5470c622c6a59bca5d05312aae194892893ef1c3438c831c93e728c4191898e93df3aa44ae49eb92861ba44c749e78642278e4a186eb1311277e0a8860b0ab9276e4ae86eb1425275e4ae8cb50dd21994518431d92ee0c74186899493830f2424b49bd978a28fa4cdc31312ed261618a897692d312644a6c4e309d62ed2497c089011e0712488cd830b720f645358bff09862ed2264c4c90d9523b62a6871b1cb1115e353869716ee0a6449d814108ad1bde35186970ded22e62d3855c8def183c2d38c848c231b5c54e4601972a158222dce5f146d1166353869718de06aa22bc631173107ae5098d6f1409024e2df82e50ded01c616d86f680d31b54199872e809f013c034807101262612034c06903d627ca22ac3d51c6101a64f7806908aa2614170845908b6115c4fb87470a031adc37a44578ea2013a034c069122111563af804e88970f5425343119cea06c6141829880e704d40c9406980d2277c0398757009d01a603880691309024e3ab81b080e701c44c2845908b627dc3a680931bae0d044a686c106220b3413f80730fb60a9415186eb013a12cc4ed407393ee375c38689f300e226147608969062e1b44049894d04fe0b3437e845908b61d341a0899b11721f3c3f3888505320bcc73a807304f703943914073809e266c22586110c0203444094071809e01c44fb8dd70e1a1d7c4f940718eb2013e22a845b13d6013c4f7845713c6140413d898511da0b9416e8911129a01cc0a889e70d2208dc0388eab13ed09ee28089ef05c623b2039c9ef13d616dc13d407180e601c422c845b0e9a375c38c83808a0327bc53289d688af013c4f5845508b627bc2e1868a837306e4065441d82a206aa20dc0a50585104e01c87870ee90c4635f845708b605b40bb8c8c83fb0a144de41f3829a0692027c04f13dd06c603489de8127116422d81fc80d323b408f8b36809f06c40ce89eb08ae106c20e845508b6013c4f18c730c6239c436b85c3155624bc4f38093129a05dc03489f70eaa2614368814d0656)) (q (ReplayFast.packedGroup 6 0x343c2c48aad0a1238ac0c981511ab6003c09b8bd70f5e123c41f8d5e9667278c0178d190b7a2bdc4ed8e0517121d7c6b486f10d6e343c6ba8193166601d40038087011e3a946f18ef29c0b362c68c4c4d8daa1c3457b8d0f0b12064c1828747026e2f5c08284c70a31308648186eb1229216e1738bd8860b1c343a442fb81620c1447d899305f6216c0568b0d11f6216c16c80ad11a606146108045018d308605682d9172201d43648f2483a31a8435382f305e20344067876d03a1216e6108a1d11a623ec16c887d189a02a442d8045023a032a626c87d03122c32610ce2910fa062447d82d911a62c3405480a510b6308402286ed07b63ccc501870d0dba3bec4a684990d92293c15f4c2191a623ec43e8189161a02a442d82d90b82012c0e28b298116032a586c2d905863ab470c485b83120b645c880750d8e1ea633488748ddb31341308b0d10d10bee182899311f602c417d84a1015a1bb46108e29123e0c8451782d10f52289c58f859d16460edc2508a031c4238123d4c8fb140633b477583dc8ddb0c1447d82fb015a247c4c988d301621bb451d8761143a143425986c109122c3c3a3837d17a619945408bb508d614d2376c8fb015a234c38686ed143a14345878aad09660df4332848915022ed42748c528ddb0c8438684a105361cdc2bd86ed0f520b4446986a10d4e1a5c5948b1f0ec60a6451a87cd0fa6197c5748ee50fca1df43a3834106ee144c4bb8dab05e207244d68bb5180611b449d868b0482072c0e6859710b52ca638685470db62ca272dc68b1887023c3464b298942280c7108b290935308650e850d1c4212ca594ca031c420f2c78f42fb860a264c48f82d1016221f417d8a27163e310c51d83230ebe28d43b08a1d14061a5c3538299148e22243e98a59123e234c3518b29139e16a45918cdb0aba0edc49d85fd18421adc36087150e2e1254700c4e51769308632f8d750e922f146108bd296531a8c34b8ef716523be2621c91f05f62c7c51382d10e1a380450e8c4314053806386887d0a3e1d8c51a865f15d235d43a385191406108c38687371c9a3bec31a8a4e85f70bec5014d0396b62b764d68bb485f7247c7008a1d10fa151c16888fb06420bec51d875f146a197c2d78be519860f6c1e18add172a340c02181629c03280c7008e298ec228ea700c87d1dd20f6c5f28dfb8ec628d26a8c6df0af218f43148bb509be2d023f9c18f0b210c1618282db0fe635447148f729aa30b6c5ecca6511dd1fce3f98f65174e3afa5c8cdf117a62be23f9c2db1dbd0c160588d51060a2e1c3f988e2970f143416e80ad0dea1aec25947f3970e2f643f986a70d2e236c6e188f71c0223d46138f4705321f4c5c88d0d175a0f725c8c6971d0a341c1ee86ef17212f6636b8b890dea0f7474247f3970e143435386970daa1c3457b8f7116c62c3c46d88e31b860c8474283411a0e0f741fb88f9171214d41268c2702120a643f9838e970f14345ec8e5b170e3d1c4714b878a1a0b747b98b871bf61be272dc65f0b6e3b0437c4bd98a1a2bdc5b18aad0b0e3a12182cf671ec202c46a8830517b23d745ec83051e8d2f667b888db1b862aa447a8c271cb50c162db8ed907b60c145ec86b90de53b662db865f0df22c1435b8eda9cb71a8c35386970daa1c3419082990fa629645ce88e90b52157472d88ee9aa302c476c8f671aa2238c16e8f7307ba3d2479e4d519ece35447ad8f731ede0f727b9c2dd17261aec37a4f6f9e7a1af47b74f3d815a0b746f882c11e7a2f4a7b7cd51170a3d6a6a8cf671ee223cc7b78af70ec623e42e783dd11de1c3436a87371aa22d8a7b7cf6f1ee30b745b14f6f91e61b5437885c31e9d3db64cf8f169ed71c5438b8f699e2e22ea7b3cf6514ce3afa7b2c8f10dce23da7b1c2dd0df13b6676c8f6191c6299c4c34f5d94ce3d3276cced90b6e3d745338f5f13f52c8e35186a70d2e2c8a7afc76314013d764798f4f8ec623e276cced911c60b7439089869db302c47a7865f1eba1ae435b858f1db23b727aecaf70de60b747adc8f31eb31d8447e4f5793f212e44e14f558076032a7a9cdf117a60afc1608191015201d27a8c04700e93d3e57b8f4705ba1c847a6ca011e971d7c5024f4791fa2e3e3af88f8816302c45c78a3d0dca256a5c7cbcf17a23d1c5c78f4b1e9a2f2e5e586f09e9b16dc51c8f4d0ebe28fa7a6cd45140d3d2e5e88f470dca3d2c37886d9129d3d2e37285b70eb225625e8cbd10dc21b944ab4f47932e1b944a14b8f9e8e28845c786f10daa1d8451f4b8f971e28827a3c6e50eb6254a5e7cbcf0dca1b8c4a84f4391fe1b9446f4ead8082031a714c6f90b7e17541ee40b1816228f44c98e291d5a3d063aa8a3a9e771b7c5014ead940628f43718d45142138a60588993147a1d6c50e4e058dba126a058c0b11e76381437a86f90d7a1aec71489970dc21b8c4c7858b131138a679d80b11c0a1be437a86bb1e821af47568e29147d3d065d685b707ba2e4c7674ead8dc21b8c7568ecf14622e4c3af83dd175a28b2756c5b71e82162e756858b17253d06507875f14253cee05882dd1c0902c60588b6287f323fc37188f0816302c416e88ff0dc623c46a288ee81633d0c7a08f3b1d9e02b437c80b107f20f7279dca671e763d1c7a4c6bd0de93d1e0568ead0df2162c0584f4594ce3cee79d8a069e87) (q (ReplayFast.packedGroup 6 0x9142d58b77029a11643e687d3006a1f943be87c1034a32ec15081d117e3185402c81f8844302ec0588bd10e1a366447d88d306e20b547848f131af62fc41d183330442313405289c514063c341e58c5b1a053136162818904ee021c0604bd1817628f4371c0b1017623ec372895b05aa1b8c50880ad018a234c08d8be907ed2e1e2d389de807702a4021803b07b63d4c03a82bb0cd216525a8c37107ee02944e280cb0082010c00c803b07b6177c5608ee71ea51d3e38b85130e9d2b6e1b880ad07ed271670c8869031e0afa2c5c3cb02c223121fcc6df102a31245da43f785aa234c162819105f7031405ec11b022a01d205dc0b1017a02ec17d82e307f2241408f81b51a321434686853507ee0f720dac2e30dea1b5c35b86bd023e24145808371170e31546f88e6f15b60afc0da8b51044e02a42ec866b032a01d42388419000e011c75b43f981620bec17180bd01762c0437a86f90d7a1adc75083711be239bc56d82bf0e9602b405482310a3201d4211811b0cd62ff41d142fb817a162c4e240bb81763ce47678bd1015a1bd437c86bd0d7637c47378b9317d2353c1ee40bd85f602f417183f90dea1be435b8ee1189a02f417186f90b6e2c04500875d13f5313605e8a5d85c62d8c25bcb0114090fe605e82fb16020fe476b40bd97b202f455488f505f60b8416b88db11be297447e8c210b2e16dc47c89df108a1f5c537831700fa1c641b58b0f096d30866d986f0979f09541d04a5d955202f417d86d5173a2bdc47788f505c2236c47485a90daa0b5c46f8c270d461a5c6488587060a0dac1c8807d15360c542fe8a5d14dd02f605e858b9cee23ba25bc75d11e50fe616b86f51ad61be217dc2fb01761bd437c86bd0d761b542db83f90b1612dc4ac86e5147112de05d86f50daa12dc5328751140d12de51f86e512b90fe647f88f90ea223f217dc3f91e8a2f3a05dc2e305ae3d0a058c0bb05f6256c3758a110dd228bc47d80b1096e28746268c211469313628688d30cbe35dc557874d0d821c6438a84b3149a2ed4055846900ea14bc1128c24984302ec05888fb05f6256c3748a2f0dd6284425b8a1d184228ec611c75f1325308628688d3155a19943348a811dea314a25bc0bb132612dc7144c1d8b7635c25eec93b0c6e18945da4b738c5e2ba63108bb4955f1c5c2898746896f02ec4f180b10e1a02ec17d895b0dd628443748a2f155e28d432f8ae90e8e144c6d584b714052cce6128bb4896f1c343978aeb090625342a689ad096e1b2c115813b05f2079a557c0bb13cf1d8c4c94969890625a225bc70d0cca18ac4d684b70e921d1c0ed81050701278e36e8a0293af057c0ab8868878318f43148bb481770bec05d83c1138a0b945328ea0938b237c37488f6878302ec2df82fb1c6a0f042bd88ef09421b64685485b802221aa2c2c0c5019602ac0228074878316fc05e82e50e423b5a05ec8df0dd623c205dc2fb016237044e280bd017627ac1ee83c10b0a3aa47508ce50ec23b322c2ce7b0daa2bdc2cb85851aca170c730815116460edc5e18ea08b0b0f743b18ecd19ca3a821e0c2fb078202ee05e80b105f602ec2c2885b132216dc5ee86f090b737044e289071286216c4ca89810b562aa44c689df14b629ba42dc6d516322aa474e898d02a22c8c1db8bc3130d161605d80b105f627dc4e28db106161b542c28e990e5e31c43158aaa817702f405882fb0642216c05d891d0b6e371437840bb938a370455480bb13ae197c2db86f10d6e1b646bb89fa93af3a746118a2516460edc4dc8a00817702ec4e2845b8ec2116a4dcc6d91785216e05882fb017a0c8405d885b05f602c44e2875f140a287c6b784e509be14344eb8cc91969216e05882fb017a0c8405d866f1b71183600480110026213225bc1e1135902ee4e28dc10daa2c6457b8aa90b2e02ec6118a2516460edc5e18a008177271442d858515ee2d8c3068763122e143455686650b0e326425b84e90176314a2c2caf70e1a144c2448e6b0e8e161464046f7866a1cba306c85b138a2bdc2cb8aa916c61b546e086a30d4e1a5c12687630dee01f44f18151164626e414c8459074e009c3e687d30fca29642ae85fd0c1a2bac4f3895313ba271c1a1816f006a07424f3c70d0a1a2ab427084e90cca2ffa4f1c70d09421cdc5578a170cd2161c2868b0f096e02ac1c046f78b2e1c3435186a70d2e278c0a882990fa629642ae86f70bfa1cbc19a89331a8a24c24f1c4a10e6e2abc50b86650b0e14345a484b70176314c274800918392186000886093b724cc3158f1a817b0bec05e89eb13b63aa43af8d651ace3a824edc2fb017a02c44e289eb15ee173c6b287631d9a351475043c1864227aa05ec0b105f6216c4e283c116e602f21e0c3c1017926e6353869702a209342d38e40817b0f642de86f90de2362c35c86bb19b212d400380bd15890f062de83d913721b5c2a38d7f026e04b465e85770782004a4e2cb33184234644f18dc113b627141ed89791e6635a44f38c4c97af16c468a49e78b5634644f187370d461a9c34b86d50e1a2aa471581510ec6279c14c87d31dae29642ae85fd14962bac7268f2893b734644f185bd15ee276c3af8d690ff61bc2599cc211a32278c6e08b33138a0f6c4bc8d690b5609345eb8c4d8ebe276a5ebc16d1842346435186970daa1c3457b8c4d1552) (ReplayFast.packedGroup 6 0x26044c7830b1a5a0d4c537455f8abe1a6c2b2473b8b3a14ec423886f0e76315a6b4ca9d132135965e788870db21d6c4838b871286120c3ab86f11322165c2e785b70b8626041ee898f131a312c7334adb8aa22b6a6a9c6d31aa5357e21f864095b70a4456d4d5b89c63c5a6a7c6d114751236149848c98af05dc62b4d4b82ee07f269bc4e31e5134b60bb8ade9a53009401382a29a431c4478b849c9a33168c4e74cd78b2216340968cd69a2b18ec3534d0d8ed60a92685c17310210d261a783491281340e6f9801f09352e1e5c389971442342c16e8d029a172e1c51e4d038ec2389437a4cc98eb2286a629ca6713f5313e0208df29873012c1e185cd080d1e4e01580c68d6b1e4c35a46f785021bda5c3cc39170e287c3aa898a966f1b4c35686a9166d31362a485fa98731d6c5c38c318ea62652563cac718e1306e56f84b907aa352a60cc6d316592e1e7b88b869807121424d4bd189c636425e7c75b130d2e1e4438a1c962326444c68b1115b92d4629d859d19b52cce1e185c508012c8e05680c7018a02144324ae98a7616746944add8b8a394256dc7130dba1b2a564c6df1c592afe3d287e8955f1b246dd8b9293bf1d8c3b08a39147e25a62e88ad282ab05540df825304c201d23d3c185037d05f63b487a702f9221e3ad899290b70ecc44347f39daa3c8c16246f79a422cb2371c6d515911a9e38986f68d4708a472446a1863e3b4234bc02b1ea1119606f82f2821f33140e9410b8216043c3ba445d887a32bc31683cd003e2e6222bc7130e5d10163878d3687f3153c3f943f7802e007c20243978ec228c2110c0ad19da34b41d8420d89d602c205dc337157d02c6004801310b5026638a87170025020e36f8e3a809f02b4062403b816202ec46988fb007621f451786e10dd228f44ad837105aa02b416082c50d860a343a58d0f032a145c5af8074807702ec47d88d30162026451d86e3147a00ec08d811f022a02f457f8a1d0cd2366422c874d065a1b0c35b86c10e2e2ed428c8b470eba28d41108b35144e3a3c61285970b76247c75a8b1f16460edc24a8a028077083401d808301761b8c51e88fb11a602c456d895b009e28d432f8c6f155e0c2c150834106d60dcc57f839312ee0e5c4e783f70b0a247a1fbc0bb0dc628f432f8a27013228ec35186a10d4e1a5c58f8a6f0b521f343e987e514b20bc466d855d039224ec2fe8c0315b90e5e2398c1085430a841d142fb8eba28ea106c03b01761b8c51e80b1041a0dd4110804f146908864698b350441013e04180bb11f6032c05d80b10dc628f4106803b013228ec0278b32841b00ec04180bb0dc628f446980b10746083451a865f05432cd428b874c841b02ec3718a3d007602c404c8a3b041a020c1d188fb11a61a84353869715b603140558255159a24ec48f86131d6a29e452388890e46134c26d8c53143900ee04180bb0dc628f404c8a3b11f6234c05886a10d2e2844375895b06e23c241cf83a3061608dc150891f05f628d401d8ea7144e169c4ef88411112219c39184d30eba28746e78bb508ca0f6c2ef8e730c8e19dc22e853685f73c4c59a86c301522bba01dc54700750a860c48c388077020c05880bb0dc628f450886eb12b60dc447d88d307ee02944e2803b0195088632f85af155e1a347478ae8841b0c2c1d088d3062e0cac4bb893b0e32095428b874a83a33a3c5da4083817602c447d82d512b60e1c55d891f0dc628f404c8a3b11a61a8c35086a70d2e2d444e7822106820dac57f8391072e25dc18b81d1144e2c7c2d48a6f0f9a1f4c3f28a5905e22e1c66d855d039228d449d85fd041a197c041869083a302ec04c8a3b01621b8c51e822106d625dc18b839707220d0447d82d512b61bac7108a0314220e1c55d891f0592234c35386970a8e1b7c15084b3014e126c24c83cb075e074453c893b07f233d450e845701f9074626986a10d4e1a5c3e68a470fca2224178872303a207242fe8a1d135a313a150c0bb013228ec05886e3147a23ec16a895b0dd628441c38abb0e86143478180fd1439088605d8b51139e02c447d82d512b61bac7108a0314220e1c55d891f05921b8c51e80991476234c35382fb015611644b48a27163e16a41108a3513be21143eb8a6f16c20a82110c0bb11f602c416a895b0dd638845018a110dc628f432f8aaf04412d4605d8a03016223ec16a895b0dd628441c38abb0dc628f404c8a3b1dfe0f6451a8ce516671d7450e49698dbe126c24c8c311e2d116638a8c1885f702ec05888fb05aa256c3758e21140628443718a3d013228ec25985130a2e143450e822101f90a861858bcf1275088605d86e3147a234c058865f166a1d2435b8715166612620e8c6a10d2e1c8c3ae85fd146a16bc60d40fd8eba28d204cc0bb11f602c45e881d112b61bac04c8a110e1a234c5018e210dba25a4332854d0e921d1c365836b01fa029c2578295026e3cca07ec70d1b320bea04cc0bb140602ec05888d311f62f443868d99017a02641c38abb123e2c7c0e8895b0dd6284451380fd0dba29bc4b487d30846199452c87491cbe0e4451a8dab0e5d074605d80b111a623ec5e8870d1b3202f404c82d51e262b6c5a88a028133088405d895b0dd628440588bd10e1a3c1c36d88d1136627b434b8a031c423c0477480991e060ccc19b89cf123e28d44bb893b1d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec2528e410eb228d264fc3cb092d2ade0878f4087f3151c2d78b990ae60fe41a8c01f075d0d26501810f86a2043c1a4834f85ca155a1a4c10f1c920d2436c8a9d15521d64516434986a23924087803b0e6e0e1c25286d9193e299c5c48d45153a0d242aa8759007625644e68a0f069e05dc5f385a307aa1f6c3ef87cf101639b455b4c9f9c92043c36c87550eb22a7451b4ba9890a3c5c24b438385a21b44191803b048205340d287ad0f5e211c3e785810d620a62087c3510eaa043c514838312322dbe1728b628707043c3aa8a290706288c58c8d7a87070d44724810f00761cdc1c384a50eaa28a4533895504fe39e427383210eb22f9c6bd87db0fce0e0c4bb870705e62dbc31a8e3a96df09fc49a80df14bd2ade13f84e70e76327c71d43838e26292c3118ae918e5043e1a8810f05ca2d8c72b8d64821f0d4472487551752299c087892112362c641a4c7591239043e1c38dc10eb20c840a886d300761cdc1c384a50db235dc4bb83490e0e0a0459687cd148e29543f287f516de0bcc1788d8d160628c44ab84e714e22294076810f1b4e068455b810915c9043e0b786d302a22cb43e68a5500761f4436c8b0313ca291c3fa87d30efa0a0464d83830a7a043c57281ab0212305455b89ca9b1b0a043698151165a1f343f282f105e600ec52a8b6f0fa61df464d86d9146e27a44ac8a2d09ce29c445287d11b1605bc07689cd1d3a0e0c29e8c150356043e120824b021d35de0a8803b0e6e0e1c25286d91b1a2c0c51889e51356255c3898d45069e09fc5378a4b141a1f343e985fd0c6a29543e08d77126d36360a886d9146e27a44d7895909ce1c4c1a7827f14de292c3988da50f9a1f4c2fe8335090629543e08939141e35de4528c77013e331a5d4c75506a2392401d8737070e129436c853b14ce1d6472f891d1242240c19084e7175235dc5258d8d0e6135de2738ba487071b4c1c186f69753139c3698d770e26305c5258ebb0bfa18cc31187d3193229642428ba90ac5397e1c38dc100761cdc25286d91cc239ac19081510a761b4c732895d1cbe139c4bb84990e0e11fc37b4e6b92b2399e1908e6594de26845f34e618db20d3c1a489591cbf257438984e7149612643198623090a320a728c041019539261a88e490c223942724ce49129e27f43aa8a050642397c4898e571ca1397e1a78a6f0f9a29545f389ff163239463ac8a009c930b745b18755140935ce01d84a486a30d4446d88ef0db21bc42e88d7291cf1d5c47c43518eaa23f479f88ef0db20d4454e8d7286a323bc36c84e706420d4447b8b191ae50d4647a86d3033a309c47382d111d6239444e84990d821cb42fe8c450c06211447087f70fae1f1419a88dd0622090463b81f906a2039e073838e9c832ba42738dab1c772e9452548e78e621ccc36088e718bd313e0258c4e89fb13f42534e358052009c2c04abd80962af22adc6170ab538b600480131939389634b84029a531c3476946038da638922f4c6030bd1315e3748c56902b1b7c40a4d0d887210ec3994cc78dd63432522cd2914892aae6f88aaa95af1b4c56b4cb18dce32c237bc03b0ded0eb61d68cc698371b9c60d422189060882715c6d31d8538961688ec89c371b9c70d45e98e1217a26d6c31b1b591cee168873a98630b3c6184c578b3a315a696c6eb1a590556006815497230b645c84ab382a22aca702c5a31ccd37463678e9a95bf1b9c56f4dc58e1a1cc2647c6bb191d29de2d78a76972b16bc5ca48158a962052452c03b114929c601d8a709a2b1b6c68a4d99870e0c7269bc4e71a6d221e36d888681271b6404940698e2601a2039c22900e536461728ad29aff18d435345ed8bda154a6bbc713066a1a9c6bb862b0e62138464c4d7b8eb228926bbc4e90c7e1cca6b9c75911f135c675785809ad70e9c1d6855a9ad3174c59e8dd100e935963aa8759146d3326274872c98fb01440604abd8ba62af25e3c5a3123d2f063188694970f122c05784b2962305c43bb4aab9c062cf40df49278e621c4c4934219843215fa4efc63f18e11d6e3ad87131e5d1d6e18589910dc62aaa22eccb308ba32ba218c5490ae910ae21584310abd129625289970eb62f0451f475b970e12944cb8a2116221d6c5e382e513bd2f1e36a8bc712be248c63e8a3916321bc46b3861114660f742cb89d31456399c537809d0f9a2a544238d2d142931f63b1899695af2b5c75d41838b7e153c0c14c3182ee391a60ac0350ed52f3e7328b709623129451e475b940e12963ad898b094a2c441728bc919912c463ad8a1c910f1524796475b8eb6129444382e517923a8a574c6dd0d3d060e0c18590894b12944c58ae90eaa287a574cb87094a254c4c58917059e0d3c574875914362c6450c8c150fb61f3c1908a6f0aca285a574c4a514391cee18f8a788acb1b5454e8a1a894b1d6c61888870eb62c443ad8907170e250c4c78177179e221c6b2856515d209fc6e089890db2126c1db8d69131a1b4c0a8859d0a76158441e8a55108e1cec15484a518f935a636c87571ad12ba64a189071b822ba4588cb190eae2642574c98909f21b644c781770eae30543ed87df0fc220fc405881b1962260424d8b11076e1b4c5744cb18972168c1ea8d728acb1d6c6b28989179e221c36c8907170e250c36084850eae1bc44c88cb11ad2173c58c872f131a) (ReplayFast.packedGroup 6 0x25ee5b18a3c87f724fc51583b717461cc401d830b06661b4c0a9897b05022d04519853b1c1a166441e886f11fe2b6408f82c90a6e0fec0654b41973a28f243ac165025a21d256dc639085d27ae5328399072233dc3a485eb085d277e27386dd1d7e18ac217483593be24a23dcc4e717461b745258cc90c4615a6574842f884a004c004801110b50f9e36e8ae91d45093e30d81f9085e157a0bac64d02ea160a11fc035049e06a2099c6d915ee04cc2738d210e5a3c8c31c8b4082672bdc2e485b107ba263c2e589071302165c36c8739131635cc39b8f6b16c63c341648f231e4e250c4f58177168204cc7268aeb18e2134c6478f2b110e0edc69f84b5096215a427a809d0a921784483894302ee0c2c1648461116222bc4c1897d05ce09fc04180a701560aa442b80750fb61f7c3f0812715b604ec03b87cf0fce1df4405883512c20ce42fd81ef0c8e160c2bf8a890d520c443dc8cd105e20bcc0e980df047e14941f381a89a7f262c4c484b907aa37dc32385831a7e38c25a0c6270ad61cac5a08c709b7f250c13f8177131a0544369803b0e7239941528dbf061627dc3ed89950e5e20fc2fe8dda9e7b18f43148c70999b0f5466645698ad23c5c2b587150cce38fe3a4875b845617ea39cc9910eb626342e187388eb738fc369875b05ba238a4b6c65f1bf91d6e3ad8821120e38fc164899112861ce42cb85c30b6e173c4c6898f13020544537853b0f9a1f4c423877d14b225b2410ce3f1576238a078c4fb019e12b441080f09e73168c56f8bcd034d38fe532898694d31b4c53449df8c56277a636c27f0fc61ed41548e3f034d1ce639c8a7f13190d7e1ea85a302ee09fc01d82990f9a1f4c52a88470efa2dc42c08b6906c20d7c2a18c6c9e5b0c0c0fd83088e733cb44cb88e30df20b9448382dd12861d6c53787cd108e264439c89868eb71d6c6d84f2d8df2238c172890705ba250c16489910c222bdc378898d0d721adc6d88a6f0f9a29544238f2d0e920d045f38a71131e05b47554f2d8c8e197c62b898e9bff00ec29d859d1bfe3112777c16d0e920d045384b9385ba1bd437c86bb0b6e173c1ee8b929ae735cc4714e498e320c0475487489a2f11cc3494c09841a1cc20b4c1c3038a098c0b44b6b829a09fc166817718122d824d6c9ad1a2e373a22bc33308ad0836271820c8c9319247244b458e2e2d12556c28102a60c4c14c49ad8a122ab20b3c349140d04ce4cb870d0dba06740a0872f1c9a2bac18584eb18e204cc4948ca3135a263c2d0899302ca059c0d287ad0f5e295442387cf11c6299c4a1827f17ce29e41a08a9799262a224d6c9ad08b204bc0f2c2f90456079a0b3c5490e1a1b740b681771286059c36484870672293c5b5874903ca2f820b3ceef067104ce72686dd132e2bac2758c71116204cc4c68d1d1326121c36e8a970de104ce4cb8e4d0dba2bac2758c7102661c3439781ff135a263c19a896105020c2c0ce81410aaa1b4c0b38299003e1f3442389931e5a191c62b8f2f9e4e250a796c6dd1856126a099c70d0dba1cbc0ff89ad131e0cd44b08281061605040ac8133131a17ec369864705321f344238c571286264c793ca6711c52dae793837716d53ca603d8bf28e73264c5338e011286263c732873918ad3c9631e862900213c8e398872f1d2e138c3138c709e3f105c21186409e371c4c3984f13882e108c3224e3b848a38ea784c6c109293c1e36a872e99b716a466d4155830205525e0c5c7178138f671e80c68f2700b43c947a9830e1ea23e5c3430f953c0e421855e9d37047405e84a4860f17dc1834e8788a63a1c32a413d801e04f41d5caa306110ea61d483ab095525fe38c8e9b12fd34ee3178694995b0cd4353873109c632b2413c82710a234ea780c6d10da628a2218c62908613bfe14983ae987b0a3c61e4efb8dba38cc77d4e619e2e398277ccd670db218446d3cb0307ba369a77bc157038139f636e8e7d1df53bd622186429877143461d8ccb1af53bae36981531d753ba630c8ee782a6387a772ca5b1c3d3b8e36c86f09dc306141be82c69dbf19fc2974c75995a31d431189389db7144403a4de5898e14726decde51b79319e76d86d518cd3b6e51d86d71451377603a8b131bb932261ea8c889db311cc5bd4ed780ea2f4c3348748999318cc6644ed39e16189c5ff494184fe0a044a04ca78e920acc63c4c73994e31cc3118a249da303dc1c04ecf8de21bd42ea82e69d9b191c5444ec996e233fc63d4ec386ee0afa760cbb50c4a24ea75fc4e90c7e2baa75bcaed0c7236224b7c96f0686254a754c5f5045a19aa751c425002238b271dc5a7029e06920a1c14302e21e52134c46d04d238ea1e0c3c112753a863a587490a223b8a551c4cb15453a6e5f087489a1317d468443ad875a158258ac289039a2c9a193c327162934d669a85749d33174c3494e858016000c4354911922228ba740c6c50a9235ec4954e7b830221a2026c5c90786101c2008089009a005c6734e798b7e1bc2736c6d515393486360870f1a41322e0a885a9191630660a88c189cd70a4c1d84e618c5e15ca72fc71d0d9539262a0857c9c83167c2d0890c9c7718dc34a4e018db22c0a6d3c6d9192136362a48e809af7137c7004d7782da29545384d65816e030a55bc5cd19cd1d6636f8c9f150621a21a4cab70692043c01d8737070e)) (q (ReplayFast.packedGroup 6 0x151c5c04a8f8b4a2a2e39c8992891300ec24484b11692144c2524441803a11041e84a8180760a04383886e9487122c05384b48f471b3c3d18b50930b1b7464b8e7d0e1e25323dcc3a5073a046c56a47818f021cf43578a8a89db1c1c1798b27019e2d3a0dac7b9130a2c040da89fd0b8624120dac2e3175a13b45038a4306e22e4c76a83db14c206d44828bfd18aa045405e8ddf0cc6358a530c5b70cbe39ca521cbad1386244c4a782cd04fe290c4fc83db13be25e44ff4a43975a270c37c86f50b6e1aec4ff83dd18963812276c91302a20b8c5d689c30e6e13b44a782cd04fe24142db89ff07ba39947028bcf13be0c2c04e823713f20e9408f8115177527ae3a98a0493bf0f5476444ed9226270c27689b58daa3412344c11b074913b62aa8ae705c6281437f84ed12620cac3a989fb1dba27fc29d868909a626d2344c11f05c62e1435e8df1120a2d0c4ef868917d20e8a4efc75313f611d45a144ed940a1cdc13384ed05c61d4c4fd811f16860e8c5f6847517d113b61338b9305c630041d1836d06de13b455c84751c8926d666d87a38c3238ba2adc6d3107e156c3d149859602280245fc7df0fc2202c40d8cb0912f014406547b9974e1ee22adc48119e2381c2ad47b985c61ee242fcadf14c2387a3dccbc914011e0644b873c8a7f0cdc37140798aba17fc33b853f00f217ce66281d489271c3436a873087eb0aa415280ef0141085638a8ded0e91049e093846f1ace234c10a83f5182216e4567822516a614d42888b3d00ea23ec1748d9687eb049c6b38215068230ec000895b147611bc51783df1666289c1968e6511f62af448f4215824e0854237895b187628bc1ef8b33144e0fd46148d7a87eb30ec50889ed11a2234c0008a3b08de125c29783b70a12144471b83bf123e196c59e8e98842b38041fa41278002049c249821507f50ff679a8a3a87eb234c22c8dcf1af60efc24b421587fa299436c8b891b163b3c10a82c907ea0f7c42f8dcf0f721c542f887490e962a042f9851118b21a5c29380c3080633ec54744938002049c1fe849314ca35b45c48d8b05921e0442fc8cf1192235445488a31196182c13f8e2a8f0329941648dcf1602362c5c48d6d0db20ff43dc87150be22c3c3a4874b0f02066432385f30a22316403a84d30a4e217c1db83c509221b2c45f898519d63bfa4c2cd6d184e3c0474f88750f9a1f4c4238a59130a23d46e885610a7628b245fcdb502620d4242fcd8b0e923aa432386d909363a943648487006600fc42f8c9d12ee04fc0a08f0110ea1f343e98a47108e1df444488bf130b28a44ae892118ae28c245fce9f0e0a1c8c45f81ab0cea28944ac8c57145921d64a082988f730efc24b88bb093613943648ea2877f0f141df8f148be31c5467144938002049c1fe8a3b146a234c4d988d113da256c6a7849312ee1ee467a8cf7176a178438a8459145e17c47538a2719c614ec2cc870504fe31642698723110622243f288471082290c6ed8e0d02961db463482f119a21d2c03b8eda8be333dc67a8bb50e2a2c3c22c83df11a61b7c1e18e81092e126c24387490e9617c433385110a4e0cf403a8403010e0e822f8c8d30be1124e09384930f73047c47d449391a6124c58b82551825124e38c8b0f19ea33dc5da845907be28bc4ad80011a9e234c51a8a3b1276184c3dc88750dbe1d243a58a270c8e199c2888a6318b201d448f852709260124201487599ea33dc5da871911a61d243a585f30a22217c364829305223bf424d485f8d96121c68847b98e3217d43a443fd87fa0cb451d43fd8616362c4c287191c921d243a582931d522a8c17f43078526036417f412780021ee41fe8127063a0c2c1fd86d91d9e0fd4183832111610c1e1bc87191626217c54080470526121c67a8cf701861b2c75189b5060d217e1bc8b1306f62a040238d648f73049c5c483fa8be334746a845cd956e173461c8b5502ae0ec21fec001024e0ff41fd82158db208521fec12707f61b645ce812706820fec1fe8a2912ba24847328a3087fb1b646e0834107fa24743af890687fb0ff42f8875f144917c63af89591cca28b21fecdbf131d0fd6672848309360fd437883fb94763cd44c9412786820dac4bb812714ca1b646b68b9d17122c04164831512820fec4ac895512ae240c4ae860b1c550fee46d88f707cf399447a412786d625dc1ba8373068228ec469895b062e2bfc3c08c5908e2134c6bd85350e2a143447d80470186032c04e80b719f60b2416f88a5090e247c3ed899f163e3a9c6d740018dba2e8c27387b91a8a2ba424c84970d92121c1df83e70002292c39889df0be217ac18587470e92144452780b7024e27ac1b9839511a63162093c34109ce125c1e283c30dba126424386c91352351409383fd1326289c49d81530da6256c1fd82cb1d7621d43e68d77027d216e0b68a7087fb0034273849707861b7424c86c913522bdc767821507fa030c0b2822f15010fee49d8a3512b628bc75e8a26842b2e9c767412790b600544178857109a0ec442f802f1e663af442940019746292c2738497078a1b7424c848710761ee451c8ba3077e1b241f385e1078611fc2fe862b07f6265c49f8127145626ec46b803b15b200045a08a328003054c18f86d3048e383441e8845108e1f5c3e281f5155a00043dd81d50c9a08546ea4ad98592) (q (ReplayFast.packedGroup 6 0x2aa66288126953b36240934a799a9a049a529cd83024d28ce6c0812694632e640934a2f9b16049a516ccaf024d288e6988126943335d4093497992f2049a3d9c7b3024d28366a4812693ff2f9409349f399b2049a4b9cb47024d246e64a812691b3330c09348d59632049a467cbdf024d232e60881268ff71fec09348b7967e049a458cb57024d227e570812690f32aa4093418d831a049a0c8c191024d061e0c38126831f063c09343d987b2049a330c661024d16262c481268cd319a409346658cca049a32cc659024d153e2a781268313062409345d98af617622c3c587024d16c62d881268b7716ec09345b58b6a049a2dfc5bf024d17062e081268bb715ec2ed45bd8b7a049a2d9c5b3024d16e62dc81268fb315ec3ec41998af606620cac57b032919ae2bd866a833715ec0cd45958b2a049a2c9c593024d163e2c781268b231644093458d8b1a049a32fc65f024d154e2bd85528a9b153409345478a8e049a1efc57b07bd19b62bd866c832f15ec0cb45d78af6175a1eec57b07b916be2d781268b6f16dc09345dd8af617720b4c8d3006200bc5eb4125801a000c0058879024a10fc2218496824b227c0068003001622c442b8169119e1064469806b00c600ac01688c1116e1b543968973024a030a45bc169119e00340058003116222dc42b48c1801a000c005834910761c3445bc75f11a922c644f88a3801a000c00588a311a505a6036806b00c605a455c88d9069222c44698b0111ed05a6469800d0006002c0b488f711472c0443c416991a60034001800b02d222dc6b3887882d300c446988a9053605a44bc81271146232c460861111912306006800b0006215c20b887911520b3c0358031005a2a5413f88c10a3239a44ef416991a600bc015800d0006174444f82e516ce05a2465c8d312ca230430888c900621ecc093891b08d2279445b89cb1146232c172889e93cb234c018802b0b9e10224e5c00d0016000c42b88a91a5a21444d8c7d7064229ba4d5c2e114a52596018802d12c9263e5348a5b1c1925ce27084e90849255e310868a926f09b42e38694923700ac0168ac3113d22a60068003001621e4454800d11a6299c74248f7801a3a12465c00d0f263a123aac00d0006002c43c4397802607b2093c9ff145e23dc0938b01131d0aae16f83330f720e7c1358ad4824f0aac5118127146228bc36b8a9d16150aae62589ff055625cc47b83971432049c5188a2f0ebe28b472b891b18321f3452a8755146627944d586d914ce359c6838957139633941a188a514e2283404f8c151916092c3b548538c321b443bd8bb114f10aae4298387024e0aac19f8a3111960d24519837b16262c2c1cb8a1911ee04744658bc508ea2cc44d88c0f0e8a14246128f0e90a723dc1cb8a1911962d241a48a330e323a846e78749023a196c4d88f0f09ca27fa155c2ab13fd0c0e38c87490e960c0c5f0830105fe0a4c5514303801e0a4455183028557214c49b82ab13e628bc1a486d914662a0c38c87490e962a8c17f830302762f824f9c2ab072e286427284df161e3c3c0938a31069228cc3a4865b16150aae0938a310da20e1c4f988cb069228cc1bb8b1312ae09fc1658b1709a628bc7718c131802165c48d8a2305563cdc53c4b17872e286447b811d024e28c44d88b0b8ebe28b2429c387168a0e5c50c89ff09ca2c5c4e08b81082e28bc1a486d914662a0c1bd885301b20a445854b8193fe0e1c1cb8a1909ca2c5c0ee89c110a62a0c36c8a2e966304745984b45945e0d2451989ff1dc62d145a4ca2d024e1d7c5184b45872e286458788cb168a3c3c32d8ccb0e9214445898bc508ea30325a2c4df168a142476f410b8eda042a093c12713fd2d0e2428da4824f0e5c50c84e70dba23dc0938713145e0d245d38ee3146600045258b431b4a17642428cc917012d0e1cb8a190c223c2c5a449ad884626b2093cb4303de0e1c47b8397143228bc1a486d5170a2d8c5198ba315ee0b940938d211a220ce45dd4d119a221762690c3390e5d34461cb8a190c4e26b47694b43869228cc1cb8a19126e3484688862b0c7e2d0a688c34914661c341cb8d11143134861a48a330e1a0e5c50c89370c6a344652589fe99ef095c73140fb814a03ea67ac3371c650e5e47b8a2f072e28b43b1875d131e34bc5184265874a0e7c1328ad499d71c4c1998730924f07bc1768335124d338e1408317053130ee1718bac872f0e5c61d8a2e872f23dc1cb898f05c628ba66dc2df0f7133161998de0992f01046f34c5983023bda1cbca2f072e18445114397864228bc4ff8c131236359c4e58c4b022627944d586d31bae054447b8a6712ae3aec3e98a470efa1fd41cb8937048210740d2838f069a30521cbc6d30a3e0c845178349146627fc609891b02a2312c6b388f714ce255c75d87cd14aa0f7436c866f072e22943b0809d14622a5462c4397868625cc38c8cad072d3166519870d0c6a2bac72684eb1e2237da625ca2f059230ee53289fe98272e9c47b4c018ebe28b45f6c5c31dc52f3e2e28b1a977733246e2872f09c22e063118f0e96a7033c1794b4f874a0e7c1b78acc9693189c5a1c9ad1e1d2d062fe83b70abd2c5e4c78719069228ca587c71d0e363c3a56dc6df092a32dc443848515b5049e17182dd131e0d24519812713fd2b666428cb6957b012c2e081c2956f) (ReplayFast.packedGroup 6 0xf0c36f8c3917860f7a5f5c54b07692fa66ef806297b70b7c5ed4bd38b5e151c5eb4bc591e60b9453289fa8acb28742b289fa97771c645aec65f0e912d3e2a386ca95732ae459ec11502492cd632f874682d716ec2c940f385a61c4c1998cc506ca05ac1cf825901e52cbe36e8d3709312b561898ad4964b0f0c51640d9814a0362589c70f0a9a19642fd4aff823630d257cc5bb04da188c32c868c95ab2c54015436d8d9202f408d836d08492b3e2a7828d0d952b361408315053101e603c8a1c958b08ac1c04abd8e921d1c3468e5b020a13b4112860107012ae650f839d06da02f24bcc33312f129a63c983a294430b5462a4a1f85aa0e7c1d282710f25277636d862715d5276e36d8e0e934709140f9485b8682216a4b7c2d903122af2499c0a900c501e603c89fa924f053418f8e7f0f371e6c61848c3859a1fe22f9c29f0b0501e62f980788d4323cc53382cd12a517ce1a4898b0acb2c04479446585c2288a03cca1f00f223ca075c2e10aad01e65108b01174e299c4c58dc115ee245c4a9859704fe11944998241029a0c7c49382ed00f2286c2b288d5142e347c5344079829a09fc57b8597118627740758341069a0d2c182864700f2285c2d881771c8e1eb43d788470f9e2a2439d4079863e053412086d314d2183c3e987c114b2205c350807903f103ae18f814d048209fc46189dd0d4e21e450b86d314d2183c3e687d3148e29543be87c114b21fd453888a519761a8463b85ff071e05cc07585f2924f0c7c0a6824112a609fc03e896f124e1a9c43c8a171832183c3e687d3148e2cdc3f287c10fea0bcc0fc80e115c91a9e0bb8b71154a391a232ca6712a62e9c48b8b0113161a9c190896f08ca249e50d8565124e2352232ca2116c6276c5338b01131600ec353896f00fa254c57b8ba7122e370436a88c313462774126846510f2285c60c87cd148e29543fa8a710fa22b940b7810a88cb0934337832104fe165c5d1803b0bb205dc5928b710c7600cc3ed87df14aa2bac72687e70efa202c3f88d371c8e2b942a48141021223146478f6d0186025414a81df0bf6191c2bf86a908c9276e55882e5122e0b744a98b0113160c846a38a1f145e1a9c5c4896f124f399450b46a783de1b6449384eb09c6276c3534ab19ace286a3c0c2e511f119463698ee686b71c1c1ad86510f01104e0bb82cd04fe00ec1548be701de2db45f9821100f6104a3dcc2650f72045412a49e584d62faa4e5c32914d126c624186ca893f1af424f49ad89d6138c655400380062d3a155c00305550996001826492f3000c66d497380063a6a1dfc003077d0d4600183508f73000c3dc4965800637724a3c003177523de0018e2c91a7000c6b443f980060fe2460c0031e6102f600180bc8b0b000c2c242a180060a82454c0031599228e0018c6e81e7000c079487380062ff2438c00319d121ae0018d1c90ab000c4b9484d80062cf241bc00319392096001894684ab000c12a43af80060eba1dac0030769107e001841e8843000c21043b380060eca20ac00308290e6e001839a8f27000c5f4475580062b3a300c00317a513b60018b1288fb000c57f442580062be20b4c0031789049e0018b2e824b000c59a407580062d72036c00315a9018e0018074806310fc24b402f9402264451a802d960223e2015c31909d9005605682d50189003664684b48017198c1b9874c8007002c001800d10d6005446982e50f2500560068003001621ac0058003001a234c01787551602215c0168825106e04944548063006200ac5178b891ace2134570801508fa14ec3698151080630c41db8600805b003400580030eaa00b442a883711520a6c469803100da0054093883b0c2225e442688f71a5a2c0442889b110ad049e006800b000621ac006800b00060d24451885680db0034005800300da215c3aa88d3160221aa036c00d0006002c017876310e500b6018802d152900be469800d0006002c0178755174e21aa017c8d300560034001802d001600bc558886a80d709145b5402f80060034005883711a600c4015802f104a2e24036801500d616f45178ac480db11bc4f2406b8006003400588d310ae0d2441b802f104a2e24426806d00d6018c093887100022ae2093c24d1152182c559402f801a002c0018857069201b4035806302d20054017884d024e230455c842511931d7c4384425801a000c005883b024a292c2bd8627084900be006800b0006215c0b483e1024a018c23d83491076259442a806d00d600c401789cb162e1094284852f09be2ae20b4c00d0016000c42b83491076259442a88d3006218443d989cb1099049e4648169024d15ee2bd89ac980315ec63f4be58af63aa24b6c96d024d2f7e63281268f531ea40934ab7956e049a55ecabd024d2986530812697af3aac0934bbb9dae049a5d8cca7024d2e7675b8126973339e40934b4b9696049a581cb03024d0fe61fc8126972b382c0934b81973a049a2f6c57b0bd92d5e709812688bb117409341838306049a5a4ccd7024d2d1e6bc8126968b37240934405880a049a43ec57b10f92a465488126967f15ec6eb4b31983a049a53bca77024d116622c812695e72bcc0934b199de6049a4e2c9c5024d2c5e79981268127024c09346a38af61a8a587cc79024d2c2e5ca812695c315ec74f48ed91da049a561cdcb024d)))) (q (q (ReplayFast.packedGroup 6 0x43c548138002204a3bac0010ee92ab60008b96948b00045224a9b915a280a54cc4690a5529fe002800f02c504fe5c286f505c6250a066c7e514aa1cd41ac81fd013a0bcc178816d019a072409f809b0829294e0378ae294970d246384a1f915a23bc50186db171528760098f18915b1c3c3888f68899f22b450f44c9898e1322266c4cd099e1b2a50dc51311e1285e08c8062941b048403c4a0980ea14b24fdc3750a161d324fac4e50a5527c634981b30b2527b6237850707b2294c1df840093d3047c06249e58986131c24a49e188d2139429649d988ea11f24eac5b30a8e2c6a4e3c52f011a14b24dfc4e71995260e229852d12ff19ec3a3497388de1a52000c00113d9259e2738746889b11344a9c4530e61252e296852b01f2048448dc063024a1984349435f823e14aa086c2cd06bd03c608680f086b71b9c1ad4853829a214a353c2cf0d4d05f6013817c921f105c73048278dce209a475c2df16f922b616a8ab888971b9c22541758b4205d211fc5ab047d22661bb897e8ceb0b5c62a45d585be2bfa2bdc11b13c90b4e3688ce280070b4c00145378da62ab229ac31f1dd514ce1688c188a3f019c4b941238a3e048a277c51f09dd11e628f847888ef147c23b451b8a3e146a28cc51f0a3101e629a80788a6314cc03c452f8a6201e2296c52f00f114ae29b8078823b047403c4121824201e208bc11700f1046608c80788a0f141c03c44e189c201e226fc4df00f1047e08f80788a5314b403c446b88d601e223ac47500f1149e295807888e311c403c446f88de01e2288c52900f1143e29380788a1b143c03c450b8a2201e2284c50b00f113a6284807889cf143403c446988d201e2272c4e500f11296274807888a7139c03c44518c4e2c6a227c6db0c72246a226c6c10e1e2cba154c3d90b21000647580010af501a62db86f88003000416482dd05c6252c4c182a913e201a443c89e080d30c8c1a489f500d2243c0008a6f0f9a295433a838b8b6e2c0c32f86b71dde2832154c2e313060b744a5827f059201a448780010daa2e0458189bf13d216ac43c89e10da605444ea838b00d2243c126834913ea1c34229844d0642292c14c85fd0fa6205c33b406991d6000404989d4800327b400088eb08a2260c165894b14ce2752000c8eb000227b403489e90ebe1292034c9ed11d601a472b890e80d30aa44df85a311d600044f68453089e00ec034845113060c8c2ea82dd129605dc2c188510fae29bc4f085c30ceb1d7c4f445d593da15ee53289d488a327b422888ea80d323ac4f68069094b260c228cb0113a901a64f6806914fe27821c5c76300f101a60008323055226fc47589ed007601a442887d714de3d8c4a542a991d600044f6845305523d8c482894b13060c8c5c489e106a729bc1a98c56855327b4229844f0b9e17244f489e10c1637fa000c8eb13da27c436a86f113e227b40008b6f121d000600089f113aa27b45b18597089e00ec22989ed0daa2e144a581770b0621443eb82e313060d2419089f514de15ec4f04001871626fc1ee800113da27c436a8453089e00ec03c84b913aa27645328a67090612d4172894b0de20274487827f02ee165c2c18cff05510e2e4f689f111d60ac448786d508a6113c01d8b85129605dc1c585970b9e17242c189e913c221440a887b518da30c4171898287172bdc4f6400180022752158c5d51b2101a629d859b12a500064f689f10daa000403c84a513ea2e8c44c838b13b2299424186f10b2e01a41ee89bf096a29ac04e851308a2260c3b189e90c2227846d28e0509d6252c15882b5042a3a8a228ca6b0a26120c25a8b011a0a0034648849b012a3db2034c9ed0daa114c227803b1ace2e244f489e10ec61b4c29d8dff02a2260c4a985fd1a0a21440348a9b0fae0c2c43a438b800201e44f686d508a2114c227803b071626fc6b389e9171216843b189e1104e260c6ff81510f6a341433a8b6d12950e2e000807913da1144229844f0076168c41388eb0fae2c04533898312961d8c45689e90716184453789e0913327b44878ba711d512964f8800100f21cdc3ab84a513d227b436a8d05129622ac48788990c222782455c5d11771226613f89ed08a6113c6ff8ec90bfa0d640348976800327b436a845108a600ec27380010692260c6758e7712ce252c38383590e7a22643f18be7138d0006228844f13ea0004771857b07ba165c4f08a9919ca14ec23f89d912a622ac253457b89ce1b547368f0d13ba15ec21749c7921e262e1708b6292a7113c229857c913f0d2447f47b98906025444f8df2894b35cc1a4803b094a23fa2b2c3310f7101e603c8565143627ec50e89178db22c0a479c46716311a866128b9e80f3159450d80790c22287203cc6a1178a245c03c8a170d9e2ac44e383dd143a0544608895302ee09fc702809d141234b479c88f310a200cc3eb80c705320b8c191898a941327ec54a8a08956328742b28ab113f5159603c85651a8d1a8650e8bc5122e1a844fd4c1198222872645c04514d12df605e818516fa2b425e2cbc5143931fe16c8c6e98f3218432a4c6f814a2c22632c6bd1721314e0228b9098a3174c6e9441b851e106a625c6470b29228e451839d023611f2111c2231d8930e63688ee8983b1b0c7374c1385163b0a608cc5311e5303621e843908152ff636f8d409787) (ReplayFast.packedGroup 6 0x322a6c8c497086e388c1e7806501121b7c06580c31506350416a80b69b17120c2584d89885a10a41f64d83823a045c0314d81890e0eca6bdc7d705a535ce6508747138e35cc2974d7983de0ce24a9c6dd12a535d63a3874b1ae7180427682331da135a608e847100f13596238852a96832d043964d63925611ec2964d51890e0f141d940f781ee018a6a6c52f022e035a021c043018531ce639853518e93526237852a9a8f246c2984d4588a62a0a69fc46f0d1534de12c80bc9a63151c2ba4d25915a32ca690c33311de23e422b8f1b0c46083268fc11f0745347601a824b083933861258ce09a2316f44824d07947e2e8c22986dd1a0e344437886830e59344651f86d507c22e8c50384531a0e1cb46d2843b090611ec0328de5138d341e2298da50a5614b424284831a4933c623483cc9523048408c80630cc2061c5484ceb8daa33aa677cb0111fd32a63bd8a6e97df01b41d04bb780762eda432c34117cd147e5f780ad0a3e2192595c103018525ae36e84530e5921ce3e589a116590ffe54a8a148543102421b8406824728040918a0517460ffc1908873130d048e503871f024625ac38c82a107ff253c50383531cca191c652412387fe28042ce8151140e22f414083170246253c166835314de39940bb8e2b0bc61f4c1ab83550efa3a1c7948b6c8247280c382853b02a21b4c09189870c060b4459685fd0c2e181437b87cd108e2cac11b876108fe22f44b989c307ba12c44fc8adf02e22bfa4b9c5cf12e52cae369859d0a7605441688b2d0fa61df438286f70c06181430b88bd034a05c457f89f9172623ba1ffc59d0a761b4c2aa819d0076281c3378ce90c162cac41e88451082211c3eb888914060cb4537894f05ae1d74654896b0e0a1c8c26988ef0df2047c29585d907fe032a654cdfd19523ac24a3c94700c61b0c0c882be99d31d7c4c3431586b20a146348315164d33963a484750c01338e32d8ccb0a162e6a66dc4d30a6133662748b3499af2cd450c851899a313842528890999308942f84cc7894a1cb25e6c1a5179a2b7a254caff0951331645483a2998703443bc4caf87b61632646c66300c52dee1318b7a8963139c2584bb98cbe2cc25cdc1690d212a6e08c812100c527ae54d8cb291471c343988e97191921ce29f8a028e7f11bc204453f977214fa33ac06708f114fe0348123140e19bc47781b5068214fc4a7835912d619d41ce83a3066627ac08f467591de19bc0da8123140e14fc4a7835912d615944988c3b13862f2448985a3068208dc0928b6b022a3844502453f91de2f2433781b5068214fc092825d015239bc162828d032914fe477866f036a0d040918a070746047c3a989b51409140652d8c38824723bc091890485430cb450241239772170c4fe85d11226048c498814f0b9e270c2db866f0a0223bc05e81b506820e8c340887305420c144a789f9140a05dc75c861910bd14062808dde8247170c4fe85d1122616dc29f826711460c2c39f806700de377c33a812316ef1adc5c548a384ce228c477473f861619d405e88ee8ceb19d41d1894f0c5f0d04732453f8a7e1c5c38a889108d218bc5cd8b771262099c657869102421cfc03c4b9b973614fa506cbb90de518be29f87170d6e330c4988b770de114fe6ef862f141a13a4661893116ee14fa506cddf0c5e1d2c3a3847d0cf62832317c66f0c5e1d2c1a08cc48c5f142c0928063024211d4348874517720e8a29fcddf03de14fc50285fd198e3324285812500c6048423a86750d26253c323865f0cb61d1444883a30c5e0b844fe8eb914c6244a664c74b19961d1c23e88910cf604842218530998f14fc7898bb916cd14fe36a870d198e14fc3198623126222445bb84e109d22b4c6e283910e952dde5bb8a050e1a331c33c86330c461d1c274889096ef170c4fe85cf1386174448985b71d7218645bb4cc78daa1c347838aeb094a1384448865b19961d2428783930d212dde0a78e1f108a1f5c663896b06262ddc73f82c9129e23bc439811f1441331e38c836b0e92328432389f907aa37fa662c1b511dd32be657847d198a018c2858e8908d237344484caf88fa3314031850b195e01e2662c2670cc6002c2748cc30d2211a42f88890998718dc3128890995f099c08c80630cc6002c2748527181e1a4431b8890994f11d403c4ca189ce1d2a64ec84d0d25325619089868f371e6c75d4265866209941ce812100d9324627084a51495323627088908e37151c32c8d8d1676188438d85fb11da29fc097835089e7151c36f83c313da22c458584f316762872636c46f1237048408c891a98ab1b7c6c68f2093db121426f892a90a70cbc42943d989060f6425885b913d9306636b86ca92af19644ab49998e2a266260ac7ff1025304627284df19052f166a08a831c7929460998986943f1db43ba48ad94a20d244568a1f130d2e6e5cd8bb985c623ba5cfc8e9113a239446f88f1062a043256ac349130d00060008ad488270004209410b8002042a086c0010219156e000855a80570004015477980021de21d6c00107592e5e0008c1496fb00046634b1b8002381a3b5c0010ed52bfe0008cf095c70004677436380020d8a55cc00119a12ac60008ca0954300045504411800210423b9c0010ee51ff600087fc9033000440c479180021e423c6c0010f19018600080608f17)) (q (ReplayFast.packedGroup 6 0x2ba463a81ed12520d2449f8aeb1a5213ac1858c630cb618bc182418991ba098449e82b912520d245d18763043624ec36c81ad1202114c6a2896b12a6062464f856b0ada2b6c41742b9960224ea130c8dd12761d7c129cb011251086e771893a835b06b449d41ed960224c20e1c4531b4906b65d3893083131cac394830b035a06243e98a59127624d42fe8b81125a16a46a983b7092e24c20d6c9350bfa0c2c62288450fae062649a8a6f124a24ec4988a6711b9061602b802b850a00aa0bec64f039e1e843f68b2682b717b436540db884619aa060c0c1142e0e8a060c121074501c619e839c80b715442fc86ca80831334268401b91f6247c0388a35003606242dd81c28037016c48f8003132601c451a8349147a1e9c25082d907be05f400d89cf0096174c0e18185008201941bf8b91084a1af406d8e188083174c42688d300c60304565401b923e016c038801b146a056c3d384a107be05f4513887d127625dc46889b31c3a0f54020816d15be213c40d876715be212441f88510a76054c14086510c36181c40c8777025707340954041923e01c400d8a350f4e000c4c98349147a0b6420d81ad051a38640208c5906a22c3436184a101520ae450188b31b8a1d2a0d6c91f05b2000c4c98349147a1e9c25083df00b601c400d8e1d146a056c0be8a2710fa24ec4bb830f11a22e4416182bf00ee011404e83411556050450181ad0c3228ec5278984835b1b4c140859b07aa217c328883d0fca207c69c84ab095a086c35584fb180a3a1a0c0cc5b1e25006e51a800313260d2451e82d9030206b40018993069228f416c86c31c32010462c801b0c020b143a480a91919070e0018993069228f416c8a751722180470c82c51bde02a442641af8ba61cfa0c0c00313260d2451e82d9030206b66d08b9082fb05f42e388070006264c1a48a3d05b2106c4eb8869008231620bec00313260d2451e82d903022e440be8045057a031a0c0c2d91c320aec756417d8b8e000c4c98349147a0b645c882c1008a09bc05289d7038d056e0018993069228f416c828b18de3b0c0c08a3d06ee1c643a58aa31131030623983f680e3016c49d891f0006264c1a48a3d0f4e128416c8071028203041458c6f1d86070c4eb816d031206b40d7801f144e0f7c30786d310be101c4e740c180e2050402d893b123e000c4c98247069228f43d3829b136625dc18780c1051e38644eb8a270c1e1b4c0f687a91c1a21143e281f5039607340ad89cf02fa217a0f6c26103da3862060c91f0006264c1a48a3d1722011416c80cb0ec60472038c91f00e203020e1ce190006264c1a48a3d05b231bc73d8ec281833864060800313260d2451e82d91722011459481be8183000c4c98349147a38645c8804505b206046cf886880e319bc48f800313260d2451e82d9008201c41298b910f521b2450181c3030a0aec0318c330181070e02082d90386020c2eb4253923e094c130c00313cd094e48f81ed85b22de2038c00313260d2451e80711722056e35e86c901b7334c50140718f4e12844b783df00820b6450183c51aba3d5202dc91f05b21bb403888690082056c12980db14060f146c9802100b6018a0aac26318a1036e06d8a2714060104001899305b2056c12988eb069228f4550805b03d9036e4e780410006264c1a48a3d05b21e9c50180db05162c2438c8ec306ee055404e816d0312306c27a874a81b7155402088eb0dda000c4c98349147a055406d82631bf5036e16c804102b6094c0df8a690312175c06d81ed9866018a06dc08d00b600846c283c9067618d4607820b1c9a0e5a038c91f11d61bb40018993069228f416c8005051e029463f8ee117222bbc0228261023a02040388a03090e2ad406d841708461c5c0f68567079e316c714456782ba1b7c0e38567041501c6038891e91d71bb40018993069228f416c88eb051e02945248b908ddb000c4c98349147a0b641468c530dd923ae43488eb05b23d52475c2d90082056c1298d9500c51bb6007828d03021bb45c8483b97ae197c2dc87f387b616520aac8eb023a045c16c806304a6056c0c28155069224cc3f98601083620ea499c2d9014a02a4031815504a6056c434883b18ca2e123d4c1890f4e128416c8b910c021b1c16287a91265368608e8c34884b1b24212473f80961cfa550c3cb02be0082358c0d1019e2a8217ac6b10d520bca177c2ef0d5a0bd23d3c7a705b22c8c3d380ad05b23ab45574c59838606fc1378aab0d02180436187488f4f28445c286d913f11dbe3a2876e84a7094c3d34b79823a3d52568c11d0195006e137811d08ea006a534c0411bd5201e16c828d03023164701884c807b11d4295401b803600f232ac36f1b410e4e08f8c2c86db086c32a41bb8772186c403407180960b646cf400380e223ac08d87930006109435e8d04800701c4475811b0f260e4c1b680a500060b642128b790d7a0d4424d8a0280e3000c00b804503761e4c0388e19084901c603886bd084923ae16c80ca87272b4405e82d90182000c16c81ad008a1e4c162400385b223ac1c98003018100ae58a802a8007000c47582d9008a06cc5344c8b809603221c9c003030a3722001c8eb00060b6464588a9072636826e4c0a9057a2d7c03148eb9a6e23aa6e2c4c30a3136fe08d80ca9b6b28f46d7c7511475322e16c81bf11d6) (q (ReplayFast.packedGroup 6 0x246c2a2c2a9098601e222eca2d0db627ac6ad845c897b14fc50044a394560d244c640ed81aa03b4219c5971dc50efe3a988fc81db03b450080d50b2e169c1df89fd0dae28321dfcad5077e281a076c0d5077e165c33780ed0e720d245e540ed8b2e0354771853e81ab0efc2cb8a3d0692264c06a8a270b4e16a451a89cf01da062413388fb086628ec3a9846f023e0aa453e807888670cdc15cc98514050aa6237835e834319645da419f8d9e1bfc30c872281db035451385a9139e169c51a859702ee05b40768a110552280c48889a881db05dc2cb81a3077e28f406a8a270b4e28d42d489cf01da28ec13f834913261b944d981a1033e05cc0138a03130a0ae41858333139625dc3e687d306b21c1c3f2888f0f820bc439e8da9030a073c06881f90c36204218ac4e1094a2ed2076ca270da609fc1a489930dfe1864539832b0ea6291c237888912361c8c2698d4881ab0efc4b78a4101aa28d42d589cf147a1d4c4f68a0281ab29044b78177077e28f41a489930342067c0d1859702de05b4013829b033a2ad4076897701aa062431882670662099434a82eb08ea047c5f740d592ee28f437f83491326165c18a80d51406151c36f89ed09be121454984df0e3a20944d883db0b26198433d8a9b0a55035638e85470da209fc5b0832b0fa6291c3e0888903ea1c8c0e484d31e762bcc698801f104a105c2378475100e01b44d8830907b603542c9866100c5105e48d86950a621424092431592ee19bc51e86ff097a155437289b30b2e17f4304861d102620742a285ad07c21b4413f8b610f9a21bc79d871d082e151c5798d311a6a007c41289b115fe2842076ca41033e068c0768d7b111903b61df8a3d06b20a1455a8a410dfe25bc0bb86e5136606840cf81a30b2e05bc0b9802715b61f9407686d1062e2c9c21987230bca0c52219c88f0dfe0d244c981890c62099c34686470e7a13d43308a9b09a614ba076ca550e6a1f941ac82850cde1bfc25e85550dca26cc18d8b2705e61b440e780ed05a61f4c3e084a30c3a07e421987228947223c40988110ee6151439e882d1502128c2814adb9482067c0d187cd05a52b5e66d8722956b0efc51e875314812aae0c281f8948325bc2118a3b148227ac4a68a02948325bc5018a350b56273c51d855518ce108c242894d14812a8636f8aa092df280c1df859702ee05b436f896f146a2a865b98af314663c5a4b7c6df0b56273c2b387fb96b636d21dfc59702ee05b41df854717a6163c3328aa1146a16ac4e7896f14061b7c4f685670ff62ed24b7c16d077e2a840bb8bd3146a1d8c4b74aa182ee21e41df4a7582b20622524c9c30b56280247bcac91ab21b242438485088623da4b7c3bf12de292436b85970de60b8c6104a4982ee1ce42d589810dae2e0250bc013001200441d8496f82ee05b41df8bd3146a16ac4e7896f140626662428ac892df05dc2cb816d077e151c2c78bd3146a16ac4e78665176a280c36f85670ff7110c6ac43bf933205dc4b785a9139e05b42cb85a7146a2f5c36286bf0ff628cc501849915820efc2618b3493b711bc2748693176a1d54221852a933325bc2d485a702ee165c0b6899913b61b643fd8a0093b705b40bb859712de169c2d48b81133327344cc8bd692df289c0bb896f13f9266635c8b0292df28bc48b8e9c876b153c1da415d82ba062249fc6931d1e24be23c892f00ce02240cdcafd033524f62428f3d191d24ee16f8d1e8bd315042f449399b0601e228fc0ad0d7a0b547378cbf0a3e011c3c947dd850a0d64593444d8666113222ec8ad08b91dae38383591a961f7439e43618bd61632143c6e506c22ac43b5828683531eb40d4482f8dd2295442385830b02191c6528eae8917122c41780950969036e06d85188f67099c0c443f39606197c3d986b707e61d1a49ac4e909be271c300874a9267196c672892c88b313ac5ea42b388b20acc58b493186620622496c62519c524a630082be84d309a40c449258cc61a4c480c2250e9108a65f081e70452163a475c30b066e263c0c448dd866e0622469c3a7182a0ef2260c81f090221bc260844a91671db404f8774913325ac387871114962e8a10cc21d043110a632d8429199521f618c87071b522c54661482f89162662403c46f19e11ea6660879707e91e866218478818f031471c80c68e7f1b74360870f0e220efc24e4703921a38ac4e4470187b6312a376c70f13b5193e547860f0bf118be00d895a8bf3054c2af444d8dba1132155cd37055517b60c38bda8adb121c24180b68997132c07f85188acf0f0c2d98af289f7114c6368d48854f0d3415344d18cb617ec17c87488523152c14886ca8883151c2bb85790b5e190a214c749020a1462212c6dd12a61ccc360870f1abe125220dc03d00c50fde27a844a87e7139c1ed43c58e021c0c4094397915a35f2130c8ad04c10d46220840a81eb03d4031430f885a10a41f942d9851a3c12161c00b153614c215dcd51092d0ae627a84f908a611bc29642618db62d3a129c177176d086e2d88af283db0b845e44189831224c20d6c6eb103e211c3b38aad0b01062646e893b0db2086c0c489391606170c0f68253126a14ec10d85971276299c49281ad12020d2457a893f182e0d4c7328ad70c8e0d041db88bb0e9107b649d821b1272170c49a86d91606299c49281ad1202) (ReplayFast.packedGroup 6 0x82a15dcd6f09de10f424d422d85761262115c7151ed1081e1158749044e08b4103422b8456089410345758e1e2bc20b3ca6502cd062650d8574817702ec0c4415982b2062231ec63d03110cde19b818884cf099c0c4493d927a0622499c933031108a6534818883df07bc114442583de10920c0c1ef03012ca60f78f1e80e307bc038444183de11020aac15503112c5e5cd8188925b24b40c4426584ca0622586cb7b0311162e2c58188961735fc0c44afd97720622529c1ef14a52bd67968188943b07bc50e4a7f83de29fa578ccf503112bbe67b818891db23b40c44adb9616062256ccb3103112b2e0f78ef483cb07bc0f24ab583de3c4a54bcf3d03112a4e7928188922324440c44a7d9782062253bcefb031129ce6568188886310c40c4430383de0c0a52dc1ef1a11293e68a81888dc71b8c0c44a4194ee062250dcc8503112836624818883bb07740c44815902a062213ac1ef04e921ae435818893bb07bc651425584aa06224dacc6103110e6e1cd818882d305a40c449ab981e06224d4cb830311263e578818892ff07bc56541db83b606220ebc1d7031107ee0fd818884af095c0c4405f83de017a0f0c1e10311077e0ef81888c8707bc3214205840a0622100c201031118ae31581888c5318a40c4464583de1912320c1ef0c81097e12f818882c707bc0b1427383de09ca13bc1ef04ed07a60f781e883cf07bc0f3420b8416062231fc63f031105960f78164841308240c4420f841e06224bcc1ef149d0cf60f7833c8c4b18940c446378c6e062231ac635031118ee31d81888407080c0c44335866a06220b0c161031107fe0ff818884c7098c0c4433f83de0cfa4b7c2330cd524e64758a3480b7123c02d49118aa230da475c8f9174e28023c0c78116c628da470c0790a5e10e423d48c1905e1f3205dc8ad017507660ec818885570aac4bc4207840e06222b2c565031122ae69180c6903b03dc47e47c7848a090c74347a984fe1ea2389c76d1571056631e86df118a162c0ac87019b02126a31ec6290c7a32aa209cc5702a221443f187b508251bb66c18a988bf30544209455795b20622128c0bd074501860308250888f0cb447e43e782da164a1ccc39907ce062438988e1063203cc46f870d11fe0d6445688f50d6e1afc47786d302a623ec4d58d6711b6369c5cf8e7f059a0f6c2db87cd1aee16421ccc39911f10f9e62f863f0e1e0f9a1ccc0f70e1a0e621f3c96f170503ce47d89b501e50e663ab88fe866f0cdc67a8c0881e723ec07983e711f2245c47743398692238a079c8fb01e626d447141bb88be06ea16dc7c7094d03ce1cc88f506922e8c47f82db01e6236c47d86d506720ddc6fe874b0c8e196c4778d67041a23a439685fd0c6637fc05883d514350ce61cc88f501e6236c1a48ba3070e0b6c47d86d511c2180c2fe872f0e5a0ce41a488ff141a26a4182439992720b6e47d82db05ae238c1cc88f887cf238c1ccc76301ed0b6e5b188fa81e723ec36a80f705b625a447c839911fe37e42ab8a2311ea03cc3b188e28757322447840f381e62304470828111d50e6647d82db12d223e43ab80f68627360414786ca8567141c29740f7804223ea066c46b0a55008636a802111c60d2447f8ba3019a0624488872d0c5618fc05884e90e961d1c29789c7046603da066c02111c60d245d188ff0daa23bc229896b0de2033478689dd0ad62d9405840cd8042238c1a48ba311de25ac532845303de23fc36a839911ea3c7c0668b811732369424183db05ce0acc0588aed092d033601088e311de29941cc88f9019a0b6c75e88de819b008447183490daa23bc5d1896b0bfa29944a9830b08a60e6446d82c911c60d245d188ff11f20b9c301898f093225dc13e848706ee37f43a58be50755015652d85368043244436a8d0511be1bb45c083e70bf22e6413f8b63059223d467584930e661cc447088ff0d7e1b0c36086fd18be3434223843f0c7e14ac0c4816502420c4c29b80550f9a008406646ed87ce17e447a86d51a0a237c1cc88f9122233ac399873111c2317c1428b630c7e0b240c48313131d17e61cb86ed10390f9e5b1833703121b5468283331282238418588df073223e4164839105c2236c0a6824507ce2e0443c88e91d3a23d430786d30a6e1f4c3be8a59102e268c5df88b90bf205b41f488ef0a720edc33b84531a7a1c021f3c177131e16844d188f50f5a1ebc4568a55108e1f3c6a58e7f152e23fa1ccc82d11fe0d24471891112fe0c2c19988e111f61b541f382d705c20e6446f88db06b22c0c2958e6508d223d462f8cb287cf20b447f834911c625fc47d833311c20c2c36a8bdf1156341456988db11be170c1ac83e6923711bc2dc891a92ff2444399863318be25fa416c911105925fe4a988ee905b20b43198623016213a429686330c4602c4274870d12fd20b6386882c941b1c3431a8a0d10592076270881c941b23ec31a870d06e21cdc36a8aeb141a173c2db83dd11de083472684291ce22992506c70d157a26a632d896f841a23ba49cc8fb17da23ba488c45311dd20b64b588ee903b129405848118c6602c2403c4e70e9918c631881888ee728a42e589208e6b11cc023840a8c3b11bc49c460989ce35ca2fac6dd09d62baa1f6c3bd07d9179638785eb0bea1cbc35e830086631384306426784ce0cc41d045ad88de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc33787390c060c0c010861911f90c0e33781b50e72059414183f300a608440ce82e706fe0ddc4bb860108ea23bc30185fd059224b458b842d0e8a24d44f080b0827b168c699405380a60a0c040c61111e9014e614828302ca0844164803b0cde06d439c853b02a216742168ca10e921d2c323866309d2142c0318475096202c402989770a66180c3e685fd108e15f41ea89f909ca0202029c66f036a1ce41418c2904220b240b2842d0e9613a40588c29036a19bc39c821105920594141842d19421d243a5819d05ce0a2c029850b0962198c03184750c8e16740a8813d010218dc3198302827b08440da8165033a0a0c173828b0cde1ce41648c29085a1d24331874b0a16018c2aa84a5027a1b2c377826906070cfc181413d827a154a029c4e90a1612c4331806308ea191c0da866f0e7208441648165050610b42ce8151033a1aec75186f10d0219e4040851109ca1114048848f000a014a040c53b0da600ec295808108920edc2b083ab107912c614188e8885b054429d86d307ba1adc36086fd0e321c5c25889770a66180c37b87cd0fa6211c52c88e90b3a0544369853b0ac210b401d86ad1e3a27e427284988d5b14ec2ce8e3507aa2b7c2be81710bc62bfa141c16504220b2433781b50e720b741f983dd0506168c35687410da614ec0a887030d821bf4386871913ee12c44bb88730c061bdc4a88945114e257430286170902094458888188e07054461485a319421d243a586470cc613a42858d8300c611d4295870310be320c78e817706a60e245e6485f89ca12946d88353129d1d063568c290c221d043a4874b0cc613a46c1860d08d2217c295474184220b74308895504fe1ab4614816507e60a0c2d183dd059219bc0da87390d821c3438c871709623c044bb860d14160d0c439846907aa053468086370c8e1d342858b168d5b0fcc308821105ba059433781b50e720d0435689f70e2a1c5c3a1874110f6183423488a10a5a1d54612487b8e063994296846919051ab61a0816507e60a0c308821105ba0b2433781b50e7224a443d8419137e23044b1890b063e2704356894109da047423a852b09a61e8c4ae8453129d270671585fd0c32257444c894e9217059433781b50e72084416482dd0c220fcc1418341125221ec4608ccb0a16196c496862508ea143c55e80630dde076c61584991215258e13f8e6513be0c2c18f83230dc6284a460cccb0a1626fc32d85a30076282c4aa83d504fe05dc5f3882f0fbe1f3440585810d3614e439d892d0c4a11d446085fa925319bc27487470cc6360c29784df13fa242e39b812290f70d041f9861104220b740b2866f036a1ce443d847508d213b4641860d0026002400889631cc921ee1f9861104220b740b282c90cde06d439c88a10212360c3aa823306f21a4c34889770642250437785fd17fe38ac31b887b12a922861a0852b0e06183442fc4e513f91c0e7338c11129d0a0e1f9861104220b740b282c90cde06d439c88b51292272436981510b3a21cc209807d0c8e1c643a483411ccd05961088a5707e60f7410882c90cde06d439c828310be0b741728703167e240c48986110db2362c378891502ca30a445087490e9624a433184e91b0627d464c48a18e2e33cc64c416582ca228438a87170e86278464c48a1914224a4485874700f2198c6c1490b89d21d1464c84e5121614ac3aa8690925319fc234874709d23262450c9090cde17846658837125a143c24c4165921219bc36286c90d82121424388a10a161d140b28c990bc220dc496862508ea30ac460c1db00c520de1ea853b00761cdc29a87cd108e20bc2be817902f631e20b2c46909ca270429588371b061d54117869102ca18da450c4850d821b2466589e11d45217e47788db0db21744378470385ca184448c45c398ce1bc227fc5c30ba22462141c89d05ca2282108ca650df217444898a65138606d45b38a6515ce2d8c1f986f907ba1bd435d84b10cde1ce447785970d6e1af44fe89f9117a267464a8a0502a20f54108894f04a205b460982bf1252380c4bb811d08ea180c03c85fd0c321d1458b425187aa054429d82d100762b7c5e6885f1e722144424884f049608f430b86050fae20fc40d82990ac21acc14183eb09fe129a108c2d102ee230475d41c58e3201f20dac1b504221adc0e28b051a0a25220dac211175607145c8890d059a23a4108871912ee1c340e289d1062e0a045d582e300d206d45b3870304a227243b7c6190f6508465c881c514c20714108876f0d0209c423e81250e96040c66e894904da24343d982370cbe2d9c56989c913a22cfc5b5476f972207144748211038a1dbc1284a6185c623a2108c74908fa0dd409282110b9e345a108c749038a23a40dac3410cde06d20e2c1c50c222dda0e2cb7907c207141ed81ed033a29842d48151070e1cdc33782c905c62e0c13f81771c0a00944788d2d13be2f3479c809f10a2084401a87d706c614dc0304b8385c60b5c46f41c596f20b5c1718b9a8337066c0e241ed83da2e0a5cdcef90a7d2dde5bd88f484a309445bb8dde84a30b8c1284b919ace14fa5c1c8db16f72c0429f4b4f88462d3a5bcca650a7d2d3e38a8428805b1d843ae8a8b097a1d743b0802d1515247649c891c8aa315440ef85fa9663171c6c64af18db618e42528aea94d318ac5e8405d80ba) (ReplayFast.packedGroup 6 0x282c25c83d5104e20bc2c187d70f6a20144278bb310361dd42258e750d3a3aec1c481a481231b6424184891ade126c21e860c810b015403486d91606299c5d3803f0cde06d439c8085116a2524190890d02ca39943238341068607143a4408580d21b6402a8b030a761b4c01f83dd0de2165c53282c914ce014c33781b50e7202140488151014225440f98483091235bc24d83b7087a1584641884518521fdc3eb834110ea044c15d838f04822c2a050c09102a21b4c01f86d916060f74378859714ca0b2433781b50e7238144398025013a01f454a871912c60d041a5834d0e920284323879918ae1e4442887b51a39024601f86d900aa2c0c1ee8a65059218445338ba700a619bc0da8739120624542418a6b091235bc54a8d031be6126c28b809d003a10f464c8c29068222943ed87cf0a6a05a44d58625041611e40f08a4c810b01a436c80551606299c5d380530cde06d439c84a1169e021456f88510fae02cc4818535012102ce36c80551606021456f8849107e21443eb853b0da61bc42cb8a650592299c33781b50e7205445e68f390a661584120802300fa0e9c58580b303e609444ae40b38fc61f5c537838917cd021602984a1169e12e402a8a6505921b645818a67010a02cc0bb81f3041a17f4302895d1d2a2baa106c15107aa1b4c70f8e2b1bfe20f435989410c8e207c38c83f70e8d02ce02a86d30db22c0c3088a67174e19bc0da8739120602cc5fb86071dca14d2059c055174e014c33781b501221ce2042c055174e014c2508b4f0c2219bc0da8739010a05445fb809181221d8449040918c6a2ba42fa8c98810b01545d38a670db22c0c059809100a61b4c01d86f10b2e19bc39b808483e70154533866f036a1ce418589ef063e27dc37140b3921205dc4a24085804e0f5429d876d010a217470f883d108e02ca042c02707aa12e429d876d010a21743b38823101602ce1b6857c812305e40b88902810b1de458d8c871b1101a602a80530cde06d439c806905ca25a40594069807622f401f89c300aa014c33781b50e72244c0428977050218444fe8ae70b52054429987cd0fa6211c52c809105ba2e4c0348f5713f214ec3018adf098204f42b085e302e22c6a048c9130cde06d439c808512ee18444fe85330f9a295416887370122253a0f4c6fd0a820bc410b8e86810b184404240d3848207ca059c7611409021633781b50e72244c1688c950e6e27f45738151010a253c75d87cd14aa0246091838a810b1c6401f89c300aa014c16e8b9312da0ddc1458b091d8627e43a5809d02da13d460d405580a619bc0da87391eb223bc57488ef00aa2044042405580aa01f4477870d00a6196c2148dfd1df101560798054810b1cdc72685f50161015636a803f00a606d44778bed1df22d3c6ec891711d223d41068aeb0bfa18d402a8650807f021401f846708e6173c6b380530cde06d439c8bad160e0b745828af70d721adc04881e912ee366405980630cc6343c577858f0bfa1d8410840b38d6e2864059810501a61d1a059c6b7016507a635b84ed12ca02ce614874b0a2a2242048cb050d6e1af42e78d670c222b9c57b8bad05920b74583803f08ce11cc048807d09da2594614874b00de03fc28a8309002607a2048c61117ee014c33781b50e722cb43e68a550ec224844ae8873071500fe2e780530cde06d439c803f012202cc1418327010a2eb458382dd160a1adc492806304e6286434980d38c8e1d840694283810a1c6401f84ed16ba25943a5851707be173c49280b31ace06d458382730c2210246de8400816700fc2e78d6701661894318863705061c64276896516ba1d2c28a851700120f7c6f18400850702cc31885fd1ace00fc2e7866f036a1ce44bb8085160e2c1435b892500c62864489860313f908466338603124102ce5d685cf0d2a1a2c3238b0d1632359c048803f036a23bc16e8611160a02cc18e8913129e0d4c4fe40d398ce24841a9895c81671adc35e816909da2bd43a580d3154502462e78af6810b359c477403f80ca019c2e78d6700a619bc0da87390c222c1457b86b90d6e02cc01f874b010a1a5c024808705ce27f45de869506ee022e2fe860312ed021658286b700a6173c032861115ee1ae4059866f036a084439c403f8c22173c6b3803f010a022c141840b0d261a542898de3087e196c004403f80a6173c032861115ee2c1435c86b70166359c15a86930d2a191c2fe803f07a602441738dff13f902461a8809085cf019403386970092236a01fc409080200fc6f142b580a6173c032861115ee2c1435c86b7016619bc0da8739010e0846204845b07bd05962ce84128167197c55488cb1632335c55a816880a706d402985cf08de2c1437c86b90d6e24940b282110166139c27482830a562ebc137808705ce10241ef865f17610a0e042808b08120f7c46540b3836a014c2378b050d6e173c492821100ca059435d86f90c22359c59a874b00f21d5404289730812102c6f183df0966001415a80b28423018c2858d7500f1059602985cf08de2c1435b892502ca0844031850b0c3908460238d690812139c1ef416580a6173c37c82dd160e2c1435b86b90c2211bc6b381b50cbe2c3c5ae88cb1432343c0c987550702259434b80070a561cd460683d080a70a0c30888f5042206d40b2819d05060b9c1f9805306ee)) (q (ReplayFast.packedGroup 6 0x7966c1882c80b7196c38687470e1a188c32d850b07d62c5c02d85fb18561ae436382150e5e25e4285865b0c460fac3488125109a33240318087003a0ba403a83f680b717dc285865b0c460fac348884d024a1c346648b1712d626fc211874907fe1a8c1f9872f09a207941c0800f051a04bc02d43ff907601cc0c78dfd03cd0fce36d83f30cb6188c1f586910a161c346648063010e01d44268125169a2c5c4b589bf003a0f7c2ed84031a86001c0f38dfd05d20fde065882c87e7196c31183eb0d22142c3868125162e3a2c57586b909a235e21f5c50b0c461c34287847515d6018c35c8e3e87cf0b7c72843e3848227744c843d192ba2acc49043ab8692264a1d3c7510733247c1c5c01d12390e2605280c686db120c5644327878627b4086431d824a347a186c46f11950c0e66c805485cf1b545c042dd88221eea141c303050601541a482dd1602265216ec30314ca0b9c186831d0b520544369803b060601541a482c905ba0b8c4be88af1516250c1938ae906a217f441a89dd065239fc3e687d3103e1df43e08a590386268c553822518ee193c2ff847f090605cc1f183eb09fa26221a8c453067f2e944b5432780aa0d24171875715150c76181828316020c72186c30305060c3418e82e31a5e274466a8a28863f05dc19489a30f5a1ebc42387cf151239fa18ec0550692265409984a2861b0c0c02a830d06922c045178980861b01541a482e706060c3418e8a6712850c7614182b51a5e34144ae430d8a760b3413f830d0c96344c0128164861b0d24017c01d005d0c0e14182b500aa0d2418142e785060ad402a834905ce0c0e5c5898685df097c46e83a485cf01541a482e7174e241a173c28314b90ad636a8e5c850701543a88282854f14ac721807885070d2400e8a0116022642016c01d0059015602a8a3d05060b2c4cb88ff1602281a141c283054e281c51e801d147223fc3b182b485771bc42b58b64854f1b4451f86d3145622b450386cd147a1bc44b586390c4e15ac62d8e26850723fc1418a07147a007451c8763054d0ad651e82a79602265a141ca3d140e0a0c00e88ff16023aca141ca3d050633bc4cb4283947a1b643788a3f174625ac00e8a3900aa0a0c2e588790c76249c4914283947a1b643788a3f174625ac532801d14720154515828312460b942df8ae91d7a18fc31580b0850728fc51e8ba312a60c2c4b585fd00aa09fc6838e2b145e274a0f8c6df07861734243849a83af02740624167847609240f88ab90f1a033c177405d8fb2017202ac95f00aa28e400e8a3c80ab059c4cb88ff00aa0b544bd405580aa36d20b3c1671479062e0c581d71881059e0b382dd11fd09ce25c8454844b09140a68bf084230144032856c841b246c6a441f392ee054456641ed8ba6345a0f4c13b03c907163188a30836b05dc13f803b029a249c4d186a70d361eb41a08847188e0c120adc2331b05048e33a868e821b29d42ab40d388d234ea029c1d90411008626f85071a8214bc54d8a6b07ba233a00ec66f003a014c010889f0e710086308853f1ace0082040c3591cc9008602980d305ae237c29f86d900a6034c16b808111ea034c13f83db0a7e1b640f6803b00420b24029801d0cde1b4c0a888ff113a239447888e9024613e41cc83371a420ca44e58977021a1f34383835914aa16dc447873d14e2191c1f34123877e23fa040cb051b4d0086029808100a623bc36c8b0301a619bc00e88ff06921ce416b88df04fe0b8446d802111fa0b240918e2b0ede014c069866f003a23fc1a4873905c2236c47786d91606167429d815105ae237c0bb827f004223f43688f43059229bc71587cd0fa617f4423877d14b225cc2c08bf30ac20f8c474412380a6008422340d397b2014e3088052810b18c4729405380a6174433780850692241439c408580a61744172801d0109014e00e866f00a630ec39c83491ace281a050c09f054d01a66bb87cc80a7014c580853f00a701a400e866f0e72128c1a489230142281c1a48ba3003a274c46a83dd1c0a014c04e8a6f152a1f3450a88471a59028600e866f0e720d244e98a070db22c0c1ee8e05013a05dc36985a91376235c14d89bd147e048c12883fe8123001444b40858e42281a034c01d0cde2dec39c834912be01565338a0680a70c2c18f86e2807f0534439401d80aa00fc029866f036a1ce403486d914ca299c30886f116060b242cb83dd0076021427f89551392231c13f801d12ee0c341a187cb0166282c04880a1185102ce3ef880b0f921f6c3f381770e6e12e41ea8ccd038a2ecc2c18581013e07a2050c05500d2299c00e81b5149a021401f86d916060f7430880530906290c5358517012237cc3a2874300c61064003822508f20a540ad8690803b01a436c805516061bc404284ff0c22299c4aa817704fe00fc4e4803b07ba165c53282c900a619bc0da87390e3202845b887df0efa02cc1bd81c51416120c0488d031be6126c00e80d302d218940f0820a838b1f7c40583d5117e346c2c140b380d21b6402a8b0314ca0b24378808509fe1844533895504fe02845b88177007e27241ee8053036a30a43a5809109ea22fc50540a180d21b6402a8b030de2021427f861114ce25540bb89a7118e00fc4e4803b07ba165c53282c900a619bc0da8739068239a41a5834d18521d2427a86470122) (ReplayFast.packedGroup 6 0x88e36f8af30cc2196454d8f1709be105c23a80630a1214ba04dc4cd0135048e11181231d8901ce03985fa81db0c6c4bb407185ba00745b984850c6234642a382890cde2a2c16186df0b2e01c41ed80ed0d9613145fe40ed85ba0b0c36f805501da121424e875309bd03b613e82dd058601541e58871104a256c368803b12ee03b41ac8eb5065639fc4d082a480e300745b984850c62151c38f86df033a16342c8867d061a15c45a48269062e0adc1578070862f121436584c509390c362a3858d0cf619842c8801d16e6121402a86df0aee0f2c18b887106190c5e242819d032604dc186c6cb099213143a98d4685bb3a7400e89cf0b52289a161c2c30b2e0b1e16385ab1dc6273a163cee314690b0e2cb801d1a3228ec02d8a2d0c5a11741e386590f42255a144c34900a909a61458e5e84af25ac31c862703c906460018019017a046c0c888550d8e1b242ca8591010619a433082830bbd006616a8f550196215400c849e84a31b7c2728b5883a70b8466240b5801e02d453c41af9326038479a416985e20bcc0e980d105b9038600e89930596022a05fc31707fe0b4a005c01d12b609fc04587b30016015401d88d11366149c1d183a104ce0c2c4bb835911f60b7c48f8a6f0f9a29543f28a710fa22c9c0b78c688017022c00e89fb017e11a423a806308fa002c2748c29176902fe04589fb024a1cdc1c3801d00b628ec36789b30cde1a4434985fd0b2e02fc1a0837106d6256c4bb831702d20384213863702a61ec46d687650fa61dec25f889b14b20fac3fe40e1803a03847604169803a13a421682c281c3007402d8a3b062e17f404583870aaa26cc33781530c8a1ec46d685e10eca1f4c3bd84bf1136296421587fc817f007404589fb024a1a4434988070e9a13a447d801d0b2e17f439b808b00b628ec08f893b14420e8448f895b06160544537827f088e1dec7158bb509a62d7421f8ba11405022e00e83ab00aa0fcc222808b137e139c5da846900f214b46c184430cc61a443aa8806811711141f9801d00b628ec4c98323075601540708bb508d206bc4ad801b0116197c4b689770e0a14cc3e98a4714b2222412882570bfa110c21f8169139e16e41868a9908161cd43aa80bf128d095e32f8469003a016c51d88f3162e273c30c816884a3142c1bf874c82d316a43678d530e460edc26984971405022e00e83ab00aa06bc4ad801b033a0fcc0708bb508d22844222805b1476264c19186cf0aaa23444d9859d04ae273c2ed825102da05a43238dfd01161a2a0b4c3d50a76054401d86cf027a37fc42885fd0c321f5c34a8269053205a4300827d01520b1a12bc3df07e600740708bb508d211141d5805504ae198c6c1861d1532142c21e8e2484af00741d58055035e256c00d83f301c22ed4234899300b628ec6fe89770c0617f430c86911406095c2728288835f0074222805b1476264c19183ab00aa11541ef83c506820d0c4bb87190892273c0d7891f19260d4a224c45507e600740708bb508d211141d5805500b628ec22d8637089201bc3318b168893007437684e514050f1622a83df0a7609fc1f9801d01c22ed423484271422111402d8a3b13260c8c1d5805500761b3c46889b31cca247c0d789cf07aa166c22d82630c6e1a44323857d0cc621444248d830fae0a643f1853b0b362214224817904fe0c8c01d86cf0142363c52283c500ee156c03186050a162b5a22dc1530a021ec222ac3f3003a03845da846900b628ec4c983230756015432f845508b61f343e98a550efa29c40b6883b0d7e2cd45ae84890b72276c58c448994e205b401d827f003a284405089b3139e0f6c2c9816b0b2e247c68e8b7c88b700745378535123e18dc57e4455803a0eac02a899306820d0c5dd897681c3007402d8a3b13260c8c1d580550cb603844ad8447123e332c285884d08aa16ec2a6830d195d115600e83ab00aa30a4665850b11a2016c51d89930646111450880e112b6111c48f87150bc226cc33783df035e273c2cd8837125a189423a850f00c6102435c86c50932280a224cadf19fe29c2223c05514de1f3452a8c29068229c4732816d0a9a20ea070c01d0756015438a865b00b628ec4c98323003637f44998c2902a225dc30c8241068214dc74687d3148e1f043fa81f901c20e3a222c01d11f510b626f8a0287e7007450183ab00aa137c274871707e510a638b8cd888271984346405b803a280c574805a867f07340e7877881eb0afc160819101e90a262348a091531085614481cd02e21ad202dc05b00aa08542098a4b192218cc19f8ad48827016c02a84190c46226456a44118c462c4c0398ac2881319743ad4403823e302a10ac2150c461c3c4b58401803a280a1ffc7cd0fca1f721f5c53d0c0e15721d9c2f11b52072c35842158766129454c811f01ed079622986dd085d016e00e83eb00b613a46d5405b80b6079416189d90429016e02d83f788a633421f5c3f70e1a25ac02d8cd103ca0fac416870d003a32cc16182a90a16049403186910d2a197c3a28b5f0bb50fde0f2847508fa1c3410a850b17d10fae12e8c2e83cb1c341f583f7094a11a454c83ff03c90fde1fb870d07d625ac02d889087ff198c480869087ef1c3427484e107e714bc4e38d7487d71c3400e8dab09d2260c50143b38026002400883b3165e224210ac70d0e95))) (q (q (ReplayFast.packedGroup 6 0xb940598b8910f204241ee8d8b0676021426f84e5001e020c4648a9300221c544cf8cfb01860144043807f041d003e007854b0132286c00980b703be17ec50680c30cce09e2042ca83193e14bc29584e90a16021424a8f171c460ebc0478a0c810b327c36286c91752360404285f103be06646204217842e31aa11ec0b311fa00745c740b38212043c02a870d0dae0074190803b070e3c3415d83050c760fdc5278e4d1712299c1a7887912ee25040898af71b822ffc1ee85970a9209a4207840d068605dc3e587db0fbe29543b187cf0fce202c3f88323080627340ac80b315ca08f4507824b09160ebc2a88647151215fc18886a9068a1dd2206c76312b10c16087805505760074182840c881f0074206c76312390c1608780550576007419082d1029a09042068a6715ee21e42cb840f12b209fc0bb81a502261eb43d78a5f108e1f3c1a08ebb1d9a0c12207c10f00aa1d8c15d440d821e015415d801d1e9d0aee38686d712d60aec12b4347939e00744e64345868e2d4a11ec23d068a0e3a201c8d1003a23321ffc4e900a90fde07b83f38ec60f6647d834b803a23e2191c9b3003a26ba15bc34b197109e6043827885530b7c05e8584826f054c19587b114da067a057c2c905aa0b7c4ad82a9123d01c6237811f0a89005e36f8137015e0f0c6018137015e1b7c51a85a10ace0f045ad80710b2e151c4588017025a163c3328acb1ab1005e09b80af0dbe28d42d08567078222c40388597033a058c00b8ac90d820adc36f8567078623dc2058d590cca143c3a342b7826e02bc51a85a10dbe159c5ad82fa826f1b7c2cb813707862cec19183cd13322ed209bc6df00e2165c0ce8d190a8e2f5c32f89ff079a0f6c2418137176a2dcc62a8b3b1e5626fc09183cb1b7504de65e874f026e0adc4ba43cd8dbe106448743238a8e393c68c42b18b5e152432c858e804b00940138bb7114d0a961a182a4836b280c084c8ef06920074500805505621b5c1c3834f170a2e2443c8913129e3704524810912ee0c8c0da8a4e82130d241ec805505621b5c5c2894f04fe0074500834f122609345c48a49070e370443c82ed1e961f2c1a1870d15e206d452a86a70c761fc40a0872d15ca13841fb81090a92221c1e68005000e0a54640848f09ce328452688e085630ac4501801d14020fcc4fe8ebd129e10347b888ee87e723bc4fe8a03003a280420683f305ce270c2d2834900aa1b54158860f081e0c141a083fe864700747a642b191de27f4501801d14020ac42d285a70806270a158ca03070e2b9c00e8a0111de27f419189c319d20ac2201cb0712250ac61c38c95003a280450282b505622e045c28913129e05443cd432394060074477834900aa0f841918403140a0ad438684170bfa1cb41f986f507ee2bdc17285d90cc9105e1f08a03003a28043b1840f8c8e0e1c64a801d140227f41a480551ee21bd457b894f05ca244c2ec824d14de19a433287d31b060fdc40b8a870a550c8e1918a0311de27f41f983ff081b2814201ca03003a1d7c50043ff870e325401d801d14020d2402a899d0e1a3dc45b18967129e0b2417289f904fe244c1268a6f0f9a1f4c52a877d014229c45cb8bbe87e7280c1ecc01d1ebd0c8e501801d140223bc1918f4a878b040c064432394060074500876314060d041a48055060a1b547b8894f068625dc19a85e511450c6e206840f0c3d0c5e36f89ed078611bc2e28b331676285c48786c504a10c362738054858f09b420142a986562fd2153ca270926128a144c7a10d150a0e24284df093108be02a8a3508522f720c0ca3500ca015423a8b170d2a176c32f40d5850a0bd417b835518d102161178380808f011c568407180e2280c14188ef00e3165c038843301aa16742d08a27146a0f0c042818116e62b720c0c4850dbe06747278ce719a6060449540ff89c627aa06ac43311f601c406a82890866264c2cb819d023e0b1c4ad830d08de13cc15485ad144e0f6415384e5176a03fc0378cf914650c3621980d500e228d42d38a270dbe159c4f687fa858f035414484331326047c0388b470032386442a806508e20a9a06ac43300aa0354161c753147508de70c885483472184329418182c6131409886ca81ab10cc03886dd01aa28d42d38a2707860b0c2b340d58dba0a24219899300e2165c4c288dd066625dc1868459164a289c11b816d01aa068c519895b0a6e2ed40c08485062d08de2198071164a289c36e82891326261419989770616015416382370d92256c18bccd31c310b1e36e82890866264c2cb8071130a23741868459066625dc1858055144e08dc4ad82c70a9a2ba45da4181861a0602163c6dd058e1b2a186c9850e4e1cfa0c0c9850666237436e859708b2060436282c7890a36ac7518659162623640f741818fa6296451386d3029a1b7420286cb176a253429c872d0bfa158c1db8180846f0b3453789a103f903fe46889b300aa246c23784fb1a920a9c03c8a3b09a6137c27280ff020a1bfc3678baf176a08dc3d986590c32053c197868b0e463954441888d12ee1f943e2835915550b0e62d8b5a80e3165c03882c6855f26442d5898084d318a42c540af939e16ac51a407180aa0b7416182890b2e0674337801d15163464038875304d1026e0578483013509a636f8af3079634c42a382230d1a1ecc0b1812d0b1d) (ReplayFast.packedGroup 6 0x4cc4ca86d101660a640a88087920e024c4714085826626543a8873880ff04cc4ca87390ea21152028c1c3131a04cc4ca80b30db21ce4771875d0b2e172c1418051092e12645d28cfd079615bc78b856b1b02238c1768b8512221544118819880a3238c09989950e721d741a885110ea2127c18680b30db20a0c2728c7108aa070c4c685491dc617242e5859705da2e1454b821b03aa021424d8c19018615bc028808700fe083c10582fd06750d4609989950e721d4405986d90eba0a0c2728c7108aa1bd416481c3131a3b8c2e483dd1302172c483859714d6015425e89890c8e0d041ea88e3027e09fc68042ed8266265405986d9003a02645c2890712860f8c5b5424f88a20ddc25841d5890e21ac49e41c38386075458388e283ab1ce409989950c16241c62288450fae02cc36c8db114de04fc47141c38aaa02cc00e88210bb23b8a0d5cdb1026702cc0d581330a2626320d5c0b30db21bc427e80b303561ce40e187570db2114c6a041c3928616f44c080b30b7e1404483859714a226343698739003a0f6c0ea8ae906a217f441a83291cfe0f8c3e9877d14b2205c0e189a3154e193c362816d07d2312c33b41d583561d5c39c41ab89fe06ac528898c835709fc14d850b1b82241c5d180b30db21ce400e897d115e169c2838151145e26040d589530e621cbc28a846117a217f41f18329139617842f58b370f9a1f4c25887e50efa1f0452c8817068232ec4d1824f18ee07d433b83b302e6145c0ea41ab8166142c4838507145e2ba44c0829b1b822e8c36c81ab066a20d43968bd10a9a127402a84b10bf6041456241ab8da6054439c85a7061629bc3e98a590bfe205c3e0877d003a183c32783e3197635e44d181ab03ea0bb40b983e903aa19dc28bc7b70cad14565d180b30db221fc534872e8a27141c483850b91c62aec5b145078da61ce405986d90a02238c5c2894304fe1fe4283850b106a1d5c5d1872f06160d4c3388e2a8a1702cc22986d90a0e20d4693450781661b6434f450185922d8a27fc94309fb3dc447144fb8c8e128a279c54d093a01542ca830d07b513c602a896f097913b635b837f097913a63128b1689cf11f425844d188d21a421c2c7370709133639b851a89831cdc33644bf8e6e147202ac74700a912f63a5805489631d2402a44a38e9a015224fc50b00a9127633280548927145402a448f8cce01521bcc37900a90dee1bd805486eb0dd402a437386e601521bec37d00a90dfe1bf8054891b144c02a448b8a2e0152244c66900a90dae1b5805486e30dc402a447d8cc60152234c65b00a9117632f805488b71d1402a437786ee015222cc71700a9115638a805488a31c6402a43a987522b8a1d9c3190765008e166802282cf0c640b3402b863200aa224c6a50d590c7e166831e830b0c640c2417d8e1205f204dc28f0135109636f88f6872f0e5c21244478dce13021c4c6d3187d0016002838888671b843b543378dba0cda109c2130f8d10a6190879a882f0b4468e440d8b5e1c6a1d7c5bb13e10d3e00287b8854b0a141524257915a095a09ec6e70279028637580a0844b0ca411241f38da607ca0c4ca7503110d1600e845c86871ba454243278db62e72182c6dd14e50b3e38e848c81ff007407f42bb8dbe0c9a137c6dd08b1094e166825283db09bc0f6418b94ea062a15bc2cf0f9509e62a4845084d3098c53e424b803a261211ec26f1db108ae1908eba812f1c3c04b421b8a9209a2103c01d17b907c600e8b7283bf1b5c10d41a985aa19520bac6dd1a8905663118b12821f00746d5410b897a02ca084c01d0f0102de00e88ea816706d44c3409985ca1bd204bc6271899021605b8cfb012d00fe72781f080531e9c5ab84a107b5003e00780b3003a36e2011c03b0fae1f8c3d4400f8046043c02a800f0e322e2443c83dd016600741c38029141e362c65089670c120de4278866a805300fc0878055047a21e436b8b85003a008c4ac817704fe02cc51b86d1171227342018323001e1c6437885970dea0b24190803b07aa0e0c41787ad0f9a0c440da82830c7a021401487df101616042c185390c8e056478b81e10bf5021601a8ce0804700fc0878055001e1c645c4823d10f20f7436b86f10b2e1bd41648b85016600ec12680230ebe26dc4e8895d04fe05dc0848d8b14260f5441787ad0f9a1fc411f8c31028a021434d858110a21f8c73a8028810b09fc126832100760c4401487df101605d43ba810b069a0e3a014c2b701421dd2011c0290046009c453882f035100fe36b86f1016600742aa803e801f1b5c37880b3003a1554007803f8ee61d7c48e400f8dae043c02a823d170a1bd40598b89059221e4378859702120f746c5894112ee0074190800f064628dc20189cd12b2283c3688705007e21cc1a187cb07aa051468087db0fce085c178400f8dae08f45c2894112ee21e4059800f010a0534368895d06861a9a042c6d7047a2e140598879001e249c3af895c801f1b5c3788109001e15bc0b08a750e01003e05983870dae043c02a823d02120cec007811d1b060a0c1158d75040e14444408496801f043c02a8b89003a003c032850b11c1003e059823d021e01545c486d7170a1bd4172887902120e1c00e833b010a139426f83dd1b16003c04c86c50d8236041348bfe81330e1c00e86d7021e015411e8b850dea)) (q (ReplayFast.packedGroup 6 0x77c0cc82c909a6016c00e80a7058e347c18580e082030dd41b9806281c3047c16480791b42041403180e106e503160cc86250592016c062826d058e082c68f40e19476273c513819f108630e2062c1df0c42029e00e80a681830b2400e85d311f6028c61640a792b6038451340a3822e14a464e4009801218942f781990b760b2402d801101821a1c294847508de028c1d281ed0745028e5ca82c90672028c728842081470b2406280a3014e018c1ed81870b2503062dd82c90d2609b412d884d0672360c03c81030a1a322c06483db075d00462dd80550962143c0828c9c801306642dd8443018204cc18180ed001200441da40c18332083c02d84430c8a098c2dd81df0592007410d81c1030e0eac1328a9b01820e1408080c511f5086e0cc801d040623ec16383aa841f06642dd82c90886016c00e86310c42151c07683ab04da2a441d283a304171a4c23a81ed80da0cf2076c133060603b20efc199033a007400d4015823e0dc43c9836f08ea005403c4199803a247c0cc82d11325066600e891f088a0b3408f801d0592256c0c9879308ea01e40c9837106de047c00ac4c3002a12fa0c9c11f1b3a0c7209ac371097904ce35f845908aa03b650b858c805703b451d401f803e00ac22e8ba309620dd4092837300c6064c1b8836b003a280c36e81910e5e188c5ff401f805611745d184b106ea04941b9806303260dc41b5805500b623741c88395003e16ec09a851903321b742418bff02b204cc20241998326224431184110d2212bc04480c911dd064e319846d0d2104d60158ba308ba015426184c703d9007e0158ba308ba12c41ca839111ba0dd4092837300c602d40c1837106d601543468e8f0d26188c394808917fe131c24683db0b2606ac0c9897f038e007c0658c5b11dd00ae01585b9026a0664776820b003a043c0ef870f13c61cb20efc1df1121082e10584850801082e09a81ed9b4a10020ccc40103da066439486330cb204d42b441ed805604d420081df8dba1cfc3964135833200ac2dc872b026a097420941358802066446e8333003a04d40f38159129904d6015840109c613ac2dc854f002619640ac81350b1d075643888548357153c60f41a3873a0e8405e82ea8333092c20041918dba317209fc61b09b201641dc879e8057060c200801d00560b7448f801d15f2253436e8ae9021e2ed409f872d086e3c22015c01d0802060c51389cf0056256c31788fb033a007436e82d5033212841ed818315d206440028df3018e271436082bd04de2b0c5da41999422388405688ab093500ae125833312ee0a0446e815306161b4c00e88d100761b740cc8e7f123e16ec1368af9129a00ac6a08a1080570d64383830b003a23444d9805b0cde13e425c81a3106220f401587e711261cf4323868d0e4a05ac087402b86b21c1c6d4802b01be0394231852483470d6438387e5111e1f7458a873d039e072c0d1419986b21c1c3e687d30fca29646d48b1507d6034458d855f0c360eb20c1c05b115a0d1431685af064e1964144416b8dba138c5a08c5a827f16ec5bf41338276079a05ac5b91a2d021e1868a8c80d3165c1bc837b00c60ddc2288341003a256c48f8049139e021c72d810f0c5a18d4513859b00aa12341ed82cb02d601a429a4087803a273c22e84690b36289c692894d016501261bd801d06f2018c1bb847303da08f44c7845d0bfa18b451381530a760124239895b0da614d43e98a590ac60edc20540858b7234fa03fc99300a302d40ea801d00a202cc36c807f0936120c1ed80851b02060c48382af090a125c2698ac1117606ac09989950e7213946388087131a182c0e187511286063c27940858e7202cc36c8133132a01440ea807f1176001c0428961016a126c242849709ca31c43a8820e816b04cc0168994810b02cc36c807f0936121424b8133132a0214638802d09c902160ea80b30db201fc24d848307b62b040288085131a021e2d8836103bd02161408133132a1c1405986d900fe126c23f849709a606ac0ea89810da200ec39c860b151e1c8c441888d041621bc3eb85591bea0b4a03fc0b300fe0144517407f80fe04cc4ca80b30e72021421e8c710eba137a042c07f01661b6404283c9158d021604283b7079e10dc0d58981131a2a3c02880b30db2021c4b08199016a2e6448340b58e7204cc4ca860b00a21b4405986d901261d743a8827f0a5a127c24c8943027e0c346c08377016906660288133132a02cc36c8739059206645118dc30ea200141bb8857031e3852043c0b30db237d41408981131a2a3c39c8133132a182c02886d10166021c049c1511642354a03fc07f010b014443c407f80a215341db8133132a02cc36c8739131a01fc26981ab03aa35040428751093902161ed805104fa163442285bf0fae241c5378f2f016501fe39c8133132a263430583b700fe01442a686d101661b640d5821b12c2024c38289b10e4622240428841093a28bc13ec73902662654305805113020f6c547858d1aa616fc483421b80fe10640288133132a02cc36c873903aa0f3c00387510eba083e24e84f3173212c41bc83770325082e39c8133132a182c02880b3111221046a9808683ab014451780b28387054465441998592288c6e040938e7204cc4ca898d0c161b4405986d912c21c14391888d0fae37d413e898d00a2) (q (ReplayFast.packedGroup 6 0x29640a88ae70b4e182c5fc8d6b0bfe051c21584d70ef1093603181e5891212c20adc03105c60e7c1d28d970201022e22a8bb4810f2e8c4b5863f0c560ddc0434031816600c40ce808b0dba056c317809901ed056e04580f70062022c5b780b302ea01fc02d893902b62e8c4a98453048e054c29a8ebd0fa629646bc81e51de217041268869172a0dec18441e58166022c229803116de2e8c4b585fd00b6091c13e8d9b0abd056e5d1896b06ee18ac31f83f7010f07941ff808710ed022e0ad808b00fd056e0598031033a091c5d3801b02b509365d184bd0962127c18441eb823a329a0d7c49f09d9056e51d81af12b5021e22981751a9900c61238087120e056c0f589211746016c48e80b308a61b744b588db123e3dc428080311206190475e85350bd62e043e684b107c6295442d41eb810e241c48f875f0715056e043891f010e241c1c580b30ebe24845d1896b0c5618fc5748c9881cf18ac64c408780fe021c04540a189ca125a045c3e91039021e03f82d101ce0c8c059808707a601fc123808b06420b9c51b8a351746114c4b584051ee217f4594824102b625646398a0f04fe2acc3e687d3170229543be80a1068d039e03f82470b4e19bc059808707a60c840f5838d174625ac2028b29064209345d1896b0bfa05442d381870f7e10140fc87f508a6125c57681e50bd612c41a080e6880b2e8c4b585fd0da60ddc315863f12ee07941408c5b076e024a1c6ca3b14ce25720f5c2470da6169c190827f071a183c04983b702a210a412683d30506125c22981ea871b169c1c683d38dba1b6451d438d82a21b4c214824d050607ac2298ba312d633f4315863f1d450dde228833512a507ae0a8832114de1f4c3be81a502da1f3452a827f147626dc5c089d107c632d427281eb01430284202408780fe0b44059807f048e1d7c367808b02a228d436c8a670de225642cb822b0f9a2954423838d141e0c34053808707a6027463d88a50b0e0dda1c6c1510d9e08ac3e9877d0f9a295451a8403071a0d1c2fc8a2e871b0544367822b0f9a295413f80a10fa61df41918417080a0e345be440582a210745cb81a486ef0d042514309891212746c18063062a359201cc78900710c0e228824f06ee0c0c184401188aa11a4008440188d2127c28784e882b72e8c18680110a5e056c25e43eb891e045a1f4c75f07b10b9e1238ae105ba169c51b82e714690f8e22a84f286f311441bc84e685af16e405a8e8f0579036e16b8371003a34445c586bd0d6e147c73782bf05fa04d4054823101b50f3e6ce836506390e8672883cf092d0dce1d185d502010d8616a84cf063a0cf40548afa86630b5468f4247848e289a042c46f0b720214004894a848f27f41b0898d048e28a43af8a25003a289a153c2e114c909d625e83a1093e0952123c373131a091c513801d0ec62892123c373131a0f8c02d8a250e3e0d245d188f50076289c63380990b861bd47b8891917ee165c164895504fe09d4573873b0852091c3e682e712e22954152816d09e635e4153427584fe0b241a4805b1746114c4b580310c8217ac25883410d4e0b9c279816d13462a9453842478e3e0dcc4c6834911ea289c7b8895504fe319c37a82c90b86165c1f1809917ee016c13a8919144a091c5d183210e7610a43e982e70efa1f044d1816d09e60cc439685fd0c8207d421d81c90a56360c1bc848904690f8e1b9898d144e0074512876306e626341f181b486631384252860c854f1c7c1b9898d0692319c5d182a71d2e0cc21f1c373131a1c7c6338349174625ac315863f050618321e4c10107450ed61b584b0875f19dc1d6c64705f90e5628c84bc87130dac25e437d8ba6334c025897e86e71c7c5138c67171623d21b0cb0111e90d463888e4a868b0ffc09a433b824a1a2203cc0790a550ce622d853086270484695430394b60afa102c45106f2081212cc11f008a04041d1826d1152096424f84a30cd6115425e42fd86e212c2176c491079621c47b642eb8a9229d42c5831310d50af622e8101055f04cc107413f88be04fa144c77919861c2c6d4427d946a289c2d289ce84ef127422a80730b29099613883a28437083c25883a3091209da107c45d096103d61b884b107461b0c08d80f484170dc41d1420583b20c020f6c5ed0179013e08f804e80f3002403c8691098612fc22d41df80b6007451d419f85aa06a418e419980121a320c9c2c71a3e0cf46d0806c830f291c420838882bf0cf402f806d08ea15ea08bc37d096103160a98bf8814f0c345354011861a0152004c11700b6007451d80a703e2289c3678443176a17ac2f78207001217f4269808b0656054c0628bf9139e166c2d48011123d045e02d801d1476029c0f88a270d9e081c00485fd09a60eac06289cf0656054c09b8bf90b5218ba070c7db109235c2062c01d018a0c5c50140c5803a10b400e8a270cde0f642378443003a2ed42f584d30bfa002402d8a3b040e0cac368815317f2165c349812504ba1874082849f026e256c16a8192814f00742164009801219ec33e85eb0cf2077c0cc82c90886016c00e88fb014e0b1c68f80c50af6011410281c70c8a057c02f40c58466047c33d8063020a01e2060c2330982066c0228100801300742218009085a2ed2053c95b0596264a004c01d11f618840cc80c10c4a002406286850d06) (ReplayFast.packedGroup 6 0xb541b880bd04ca08bc031416582a609fc53782cd02ca39943e687d31c5629543be860704a62db4077821282b32c044a741138da6230a07bcd2f12b502365d1826b115204040464049833a012448e800b0036000c583804b05be1d7451d8a03174630b436e85d5178a02f4080894d091e12c2024c01b00960b7c001826d0ba601240cd801b160e11f413685d30d1a0b7c1ce804b12fe03dc084c379067903de3958ef11405006e00d807e81cf211c56f881f0fca14ec1ea81bb050a111c14f829d09561aac19f82f081c7016422f8434816f07dc07182f6811b122c25e407597461cb4034894d149a0602034cba30e5a13ac4a6847909a1012658e819a8037002c1f9801b011a002c12380490ec602dc71440498ec6054c369819d01662dbc317822b0fa629645d18939049635e402485bb08ba083c03482f906f60564426816b03a1012649c81530da606745b7862f04561f4c52c87cd14aa0b2c36e8ba300920d1c1ee8e1f0bfa1cb44a68469096201541a0837b114a368c6e240498a762dbc02585d301ce01241ef840705420edc2b185fd06a22ed4234868d0946096c42680751655039e2e98ba300920de425e848d0916043c11e80628037023400580f7022624e431a82630e3e04245d1819d0036069419a80b30dba1cb4275894d08d21a3434885d301cd069649c824b0165048607988de822701fc3b1800a80630b9401840e788f22934258408d811a247c483840f0015030e31f80e6811b01fc04680f7064a002c08982d1048e053c1208ba301661d8c36e83d9018628d41258d7902421cb44a68469049e256c29a87d3148e1df43fa8b6d071e0d04107412195d2043a061c3230dba0c940a78241003a3dc437889590b2e14d43e98a470efa1fd45b6841d034a0e3c5c0834d172e0d1a046c0f700fe0fdc16880f701661b745d1800b048e1d8c18281f30f9a295409083510e5a13ac113801d176a11a413e83eb00aa12c41bf8b1700c61464044808d015a030a13ec469003a25dc4ad82b70a9a06bc02a810508120e02113c6dd1746048439684eb06a20c144bb803b05a228d46558f7112b20adc1528a2f0a9a12740b681d304ee1b2c2a883db069e0a52090c6350c5631d44d68b4281ef01fc07b812083a71b1424187f28243002c51d801d1b6d03de03f8761001502664ad801d12b100c62df8ad2801700c404c800b01ee074c08f8ba3024209f41d14121801600c404c8101051603da04cc03100162e8c090809911ba074c02d80f7023e0e8c5298d9700c6089c25841218062040403b83710682002c04c833311ba016c38f82a7123e3ad415f409983a6002c01881211746026425841218062040409081d3074a002c07b80310242074c6cb42bf848e25dc18c891f1366234451a82e712820862153c1d316c6002a0e9c00b0062074c16f80f684fb09f445441d3801600c40e982d501ed0a363978e970519074e00581d301ed0a362f5864083a7074c018811f001634bc146805b1746091c48f8a3512b609143078ab3035e12f42588315093e0ffc2448bb5019a018a146c00b174600c446e827484fb127c25e41d3801603dc018800b17460e444a981279a5e280a04cc39f073a0464093400b84fa002c01881d3013223ec16f811f0746097c08f839f067a114425e4099854e0a3425e86b7013223ba146c2e1020204841538c3511dd074e24f800b0062074c13ec0310016040413e828b82420b7c61a41d383a6047c13ec8fb054e23ba0e9c8a903a60e8c16f88fa845f02a40d48195051a39ba10cc60f029e061c59b87e90f7e0bc411281cf076501861ba812500c106be22a849d0961060623484b081f7139454c4061823e0dd407d8100804b0a6c0128a71034a069c1ab806081f711d40f5830d00f1023e238835e8017002c0478a3b006223ec07d895b01b3047c16a837107460e7c1b0833d14a611441458afb06060d1406c415b8202086a07dc32f048e186448f814f00620e1c13f82cd16c203ec71587d3146a117452c808505ba056a0a3c4df1769041e24f81068017023c01888fb023e002c4ad837105aa01ee1058255093e02a460e81348017023c51d832d0076247c58f88d100620e1c123829b059a29bc3e687d314aa211c3be81470bfa182c3028ea7001614ec0bb8e650b3a094c5b6821917e603bc030c07b00c1002e01887b3048e117404286910302040400584a2828f247c123832d14de1f4c52c8b1f00620e1c62280fb146a056c11787b308ba3a0a07dc91f048e0cb453787d314b231143e6881f007600c447d811f0d9e26cc2d38dd1117217fc0e181470d5e134c26b84dd0a5e1ff427a830d100620a450880fb07c20f5c25d84a681f723441238b1b139d023e04780311602207407d808e82b70c8c0a8832d0da6070c2ae876509ae137429e87fd113503ee018832d048e1b4c771859714ca0b2473b8b0111be0f6446d8c2704fe182c5fc8e590125023e5018a05035e023c018801d11de253c08f82d5170a1be41b886bd0d6e0e7c15f84b105820d1419e858917ca03ea047c91304fe091c30c832900620b3471588ef023e0b8c37c86f50b2e1adc0ad8853067a134c1b5852b0436023c1d141af940a00c413e88ef129e047c16a8b85041606bc12a427d84fa244a184c451071109f600e8a01059a0a6c123832d14de1f3452a80250fa6))))) (q (q (q (ReplayFast.packedGroup 6 0x5f470f883d10821f94179887d01ca0ee407140498ba60df4025848312fe0f7c59c4045857228d2013c10b1405006e22c808a80170114062800b024e0224062800b0eba006c0b28027003628d43d980e908ba03d475a804881d3006c51a819d0016044c75a837100df05ac07b806f05fa03a42514113946a044c00d80270f660314196800b09b6091c0a8819d0d9e2fe402485fd01ee0bf4346869108b211542ed84671769049e062800b01120b2402280c50036002c17182d50eba01264ad819d004e006c51a87b3009225dc228836b12620774107811b8346065c0ec847d0469012651a81130036009c3d98247018a0cb45378a4711121f4c3be87cd0fca295400584db04fe26cc0a8803b0d9e0e1c38287d10e4617f43028617004a05b40bb816f009211740b486910682280c10781af03a61adc22c86a11769044e013801b048e0b742ce8048808b03140058045011300b447d404580360314013800b048e0114005875d01890116087838b123a0e6419184030c5e280c3d980890aca25dc093811b017a11f409f85970b76174c1a380450bfa044a022c53b0e0a0cb426d86cf0e462224420855d0282052c14b84db0e0a0cb436787231106211c52a827f007601143b8816d0f322b7c1fa413f8d1a1a4c747820302aa11e2093c7b306e5043e084810f11b50486080839e808b0b7c044825f037e011408083a3017a11f411a820102271a4423c8437184a125a081c54d093a163a062c0c50206006c51d8b0111f9040e013801b17460cdc013801b11ba2e8c5808a76818b281406288ee81cf130c27840c5824e006a024c45d0f660b5a01cca3b003a28da018c4510769009e0058039004e039c00d800b160200b450240278062031401382cd0241009e06283290062091c0a986d3007601241ec860f048a169c0c38b370f7e07d40e4811312ee07cc14081cd03961f343e98c9b0efa38ec01381031d25031601c8d2f003500e647d8031007228ec0628eb50592002c024801b01fa1174044824f0679031600584db048e186419486d30092006c06282dd0b4e28d422e82d7024a0dd410786fd08a21c8c53681f2807323ec024801b003e2e8c018819d001600e41648eb506e204d40d781e5017a086c0328a030dba25343968b290c8210fc69e8518807300c412380490036007c51a85a7048a183c5d188d113660ca40a9800b030e219c3df8c7703ea0724089897703e60a040e681cb0432040c3e983410efa12c471d8bbf0c8e05fc33b87ab08c200e2089c0490036007c5d1836b06660ed418086bd0519040e30786d302a60ca473f87d30efa38ec0b985a7048a32ec13f81870f7e31dc10c8357143d03a63618459171a1462018c031123e040c46d40318062012400d811301d204fc6d98464827f00c408988fb01d3012400d800b01d2119401682b481d3091c024801b001628ec31780e912ee11441b5820f0eba2472074c27f09b6186446889b30652054c36987050e46220c446888b0fca1dfc3e280b7039a073c3b6819b139e04fc1448cc31572044402b80e88337012c2e08c2d1b2622a40f6411380360b7c087c2e111f5040e064801a8063012400d803102061b5423288da820723ec018c01b021200c448f80c99602244a018c0490062006c50181131746043c2ea83db020207940d784bd017a018c4a683a30206369406486c5036606f42c8410f9406006c2508e211b4a25340d7810f0201044e5d1804b0baa04040f284bd017a0f14031410985be0b8c48f40db8bd2212c32440498092002c06d88fb01cf039c1a540db81b6012412388fb0696044c09040db8092236c024800b01b623ec1c580e78eba23f206dc0490036262c47d408981b60e7459e839e80d31a4423c80891b7d0126024801b0016091c034819d0b3a039c084866f0c1e383412285d91082219c17d82e316021bcc35b89c308c21d7433b83ad07a104262ce819d0da6059451a8a3b0c320cac08484db1d6a03120b2cb010215056612e83a281cf091c034859d033a012400d800b1746039c0ac89cf0c1e3834122811308c221044ad8867075d05665d1819d068e100c51a83291406092c199897702b2256c07b82fc82b30a0436982cd1cca0d4c66f8e2b043a0d5c01a86071d0d039e00d801d02c901a600d800b00d21d7407384b71475039e034866f0092006c0cd801b00d20ca41238e0d108a1f5c41e81530da600ec00182ab12ee21d40ac801b05be2d8c12385990a76211c71a80490036002c4d989cf034a023450884b901cd0696501866f0092175c36e801b05be2e8c0058ae90baa04041d18115034a120c1ca41a5989e340c0e3415982b218ba0cdc91f02cb176437d4069848e1b4c024801b00160d1c1cc838b123a0ca40348a3b0c3230e426d884111121c8c382897706d629ec5af837900c5043e03382a9142101a650180490dba006c136800b0baa2ba4087806881b70dd419d81008093012400d800b01b6091a084c16b0212133a07bc47d02d5036e29d803b02ca183c2cc8e0d107a2114420881f108e1f144338e350eba06041228113044a03dc1b882d501b628ec5d182fd026a191c27a8dd50cee05b40b885231c2e0b144bb809d015a17a42548a1081ef03dc1e84181923e34bc4904165865200ec1f084030732059404c80db146a133c0b5847d06f20bf45d1833c82d7) (ReplayFast.packedGroup 6 0x2314005414796aa002a09fc621001504de313800a825315dc00541278ad6002a091c1570015044e2e2800a821f00541de410b8c72002a082c3c7001503de2b8800a81eb15bc00540e98796002a072c5730015038e2bc800a818b152400540c38c62002a05fc5c7001502de316800a816b1b6c00540b18786002a057c5c90015029636b800a81331b7c0054093801616bc36f83c313aa2cec21240859b3a0952038c4590689019e00585470dbe16bc318845d038a0f34091858e8097002c2a386df0af234c478b82771b8e0f8a020c00b0dbe11641ff84df090a0102024c00b0a8e16bc1e6845d169603b201cc455002500be00585af0c621ecc111868c8043002c2a385af079a117415e81330b1e163402a806704e202d476283db091a315200ac5550017008400580150eae009a010c00b010200bc01086d9160200e400583bf002900e646e81910aea02c40058081005e18fc27589a88043002c0108081002a00bc51d88dd0eae0112010c00b0ea60052002c00305aa2d1c0568005168a088200ac01511de0054501800b036a01fc08582e30dea1d4415a4015801602040428b01023e00bc0258049146a1ecc01082d5002900860428b01004200bc0258049146a2344123809901261f343e98a550efa00e41f080710b3a17e201cc247004200bc0428b010096047c024809901261f343f28a5504fe3ad451a80fb00161bfc19686d3007626cc58f82dd139e00e405284d309be2fe45da8605015e25dc1ac80bf03fa1f440948168815f099c43288ec814b091c04987cd111e1f9452a827f00161bfc196803b005e14bc29584f508ea01b44bb8359017e07f43e8873d0252179c0b440398c2e00e2036c06d04cd024e1968a6e810b0f64024881c80970f4c51d88dd009500f614382a28043002c01e80210692241a010c021007a002c01780850ea22482045c0a513d1021646e84530322030c3994081869201fa01ec03d01022e9c1d5800a8103008401e8ba7005e002c08f82df05de36ba025c453136900f640e80490043008404083a70015005668f8793002a00f2010c38b00160eac017891d01020e2c045811f05be03ec0258323080618bc1a38021010a051c1d04021848e00bc16f856512ee0a140258263023e0e8c1a082c70616002c01d80fb0dfe1b3c29d859b07ba008450883d50126220c1d084d30e46181430b80af03ae0ab2057c28502f605e40b48aff157d024e1ea82470b3614ec142800b005e1f944238b2715be15f40bc82168043012c08f80fb05be00bc13183a30aca000c0108207176a024c535802f00160414287838504662c5a049c093001502163128084812714bc6a081050d721adc204838481170e2c47d40858cb22b62040c1df1239012e08f82df1859011e52983a2805f00bc005875100160d2403f8047010a012c580881c80972814042804700160d2403f86d517162072023c04b00160d2403f8a0314760214229804711a226cc123802f0c1e19bc194881d023e05d41cb852f15d20ccc27a89770102022c4ad82d51b3a006425f8e1910d2063c5ba408b848e053c017860f0016022c5374047940628ec023802f0016247c04288fb08a60d2403f866f023e14ac1f38d9081170d6438386e50f9a1f4c3f2888f0f82061439e867303f1022666182f2808f002c0178751008e0224005834900fe2c04042881c811300bc0058751008e002c1a4807f010a0224688881c8113011c042800b15ce00bc12380890c1e192c531881d056a2e144a74089808e002c1a4807f1ada244a023c02f00161d440448a3b11a226cc1f0800b069201fc123802f0c1e280c1e9808b12b60214226845312ee02041168497103a001c0ea82d5008d022e19482470da600bc2d38245029e183c1668e7f04fe061c04987d30f7e1df41128cbb0775022648f800b069201fc042881d021e0e4a042c00b0eae00ba025c02f00931d4400540398d9e13741dc8f030e4500be0058349005e0f640058349151628d401c804b0092022438f84030646091c08f808b01323ad409b84d3041a0b74042408b899e0d841b2833c810b002c37f82470c320ca40a986d300760b3476581c3030e1f343e984d309ae13743df889514aa29642978c77199e13d43fe8ab114e2342c39e4071823e03ec03881a10109022651a800b0dfe091c30c83290da6100c191834915162d443d18081108a136c4bb87d71d9623ec04c811f015e0f3a025c03900160e6451a834915160f64136871f05be064c024c753001500e60058349151600e40858b0107b100e601c8329048e054c369803b08060c8c0058349151628d4501804500b6007c1e983330a7625dc383828100921674222804b01320b54044834707ba33b470e8a1109f20f540dd82db090202043038779039a05c43c784488113091c2ce800b0e0e14ec50181530da600ec040861b0c0e02242b0883d02862a0423f8aff19a6284470c8b2281130f841db83bb093611fc10a40818502002c3838329048e054c622883d108a1f940a187c5016e1db463b81cb00020d743ba404b8016020412340498072002c1a48a8b008a0ccc4bb8a0307a60f64005862f06b20d245458a35073209b41408707048e007c29d805b0652054c369803b08060c8c16f8049068e166c025861b0c0e21f43f488410f4a158423f8a9e8097002c38382470a76)) (q (ReplayFast.packedGroup 6 0xae008802f030628d4049801f02a2083c04c81d71362279c008809908ae00aa01fc01102a20064107809903ae077c0c681d903aa086411281570526127403f85fa803f024c0178011041e06d404c81d7090a019c1ed801f007e393402f8010803f024c00881b5005e075c0338183146a007c4f34093805e00440c1808f8eae28d2032c1b50132075c67684831362020c6dd40058022021c0148019041e06d404c82d5000a04d428c80f900ca056a043c20f013212142718acf04320a3c142841e810b075c09b827680bf049c62d403f83ae017a017c1b5007e00ba03fc1d703be07440f7406789060264271848d03862a0c033887680e705cc04c84991c7a08440634067896602ac06b40638436095a02fc5910356063a017c019002202c40e681c703da07f462d8a1c803f004400f8019041e06d404c81d7007e077c0a382ab07b6073c2c8805f0b1a11dc118857b093a04040318bff092612f2015c0190022083c04c81d70e5a393439784eb17fe12740d781e90bf500861418256803300441308215036a00640108183010e279c51a40218756006605d801180320044010802b00fe0ff40eb845d037a0a242c68133005e024c1ed402b8042004400c807f07fa02640eb845d037a0a2406181c511b21634099823d0516026c1d84021802200a400c81b505aa0dc4010811f074603640da82d50109008651d801900220dc407e81d708ba06f414482ae80230064010807307f60064010807300ce353c0da80110132047c10d80ad1476256c51a891f12ee00ac30980171d6a3b2c382808f0fa6291c3be888913461c8c0b684d3019a14bc2958157176a127c235849500c612240e940cd87c60734081408f842a071c2fe814110ea291c444808f09a61c8c3828976811f06d408f8233011e14bc3608101093e0932056c1b5023e0b7c19e8313024101ce0de820080cf0084008801900e60fec039806703ae06d40e184510132047c1b581af097a07940ab849f032e018c27280cc8043004400c8a3b004203f40eb81bd051202b400d80928043004451d801900e6019c3b08021132502b60da809903ae11740de82890b1a163c09983db090626c40d581ef052a301c24d848d040e2ffc07b85fa80cf114404c81d703be051c0338129093a048c6c086cb104a0a4c0ab84150c860392039c45103ae11740de8067038602b2033c1d70b1a06d404c803f028e2e540c983da809704142774011803228ec0338163002228d4611812d02c606d404c81d7023e086c12d804a80cf28ec00c806701f9012e11e804b00e608d407a87008387026424282cf043a020c20f4011837a0042033c0990456070c033421b87fe137c29741a588a20dac4988274832739ac4d8418f83ae27ca0b1c1cd038e01cc242822e815b02640eb81bd0512064a017c1bd03ae0a2401481b5013233b405684830966020c55784c9040e285c0b1818f04f900a60da803f005100661d5802f036a026416a800514761d4c045811f003208dc4e2813100f3019423a827100f106860d28a7f034106d647d81b51dc508061438010832f287410d409b8132075c10a80e501360f6a0c9c201143a081a04dc09b02ad06360eb81df028e02642428d8102a20742076c0b1042a316c0a840bf826e10ba028c0bf1271012600780508023075c144845d009203b400883da8043008407e407382c208d40ae81d701322d241d8819701ca055c22a849d00e6040a017c081147600bc098c751146904a60ef81d70132076409485eb020a190a096c15d03ae02640ef8283013204a40bf8156805f23ec3a981bd03ae047c143818d005e064c09683db169104b60c681bd03ae0264241808302c604c409689b1045a13141594193870e2aec1368192831b0a1c0de81d701320694103800902ea14ac29782b308ea19ec28483db00c606342c9421d8e3a0872148c45502ad002e176800a8307060c005428d97d6002a145c2eb00150a261e6800a84a30944005425784ae002a07fc0ff00150a1e18b800a802b005418d4097812e002a142ce91001509f6158800a802f005c00540298052002a007c00f001509e649b800a84d72cc400541c5838a002a01fc03f0015034e069800a84d30db400542658576002a0c5c18b001505860b0800a82bb057400542639c9e002a0f8c1f10015098631d800a817702ec005425b8782002a123c01507d908f62c5800a83130624005423594ea002a119c92b001508be564800a845b2a84005422b9482002a113c879001508964eb800a84470b64005421d8522002a10dc44100150866130800a842b27540054213802a234a107c8ad001508364f6800a840f315400542039ac6002a100c40d001507f613c800a83ef325c00541f59786002a0f9cbcf001503ae075800a83db113c00541df8b6a002a0eccab70015075e2a3800a83ab2a7400541d1916e002a0e7c327001507362d9800a838f22c400541c395b6002a0dec5af001506ee620800a821b043400541b58b62002a0d9cd8700150696518800a83430fe4005419b9712002a0cbca9300150646134800a830f3db40054185996e002a0bfc431001505f669a800a809b013400541758eb2002a0b9cc9f001505be599800a82d3221c00540838106002a0b2cc8f0015055e78b800a82ab205400541539ca6002a0a8cb5b0015053e692800a8297) (q (ReplayFast.packedGroup 6 0xa0423089b311a2021c0298831107220cc40f87c510121d9c6aa8273076e017c109824900ae109c30a81f9028205a462d8bb4810f001401d84b907aa01341408341020201dc03d87e1148901361ab804c806f001401d878b0eea1e0c01b8d55100a021c3398de903f1021e00283d50b3e17cc70d4085800a08ec326867680ff001401d859f07aa036c00283d5097211842cf807f100a35541238785006d01fe002881f035a05ec0bc829f075101ee002859f07aa036c25c8461101a206c6aa82730ece00dc10987830f0e185455c804d0f1608ec0e5864d02f6087c037c8630ced019e00283d50972135426c852110261ffc123880500cb207c42384a7095a1abc7044053800a19bc01189770176005c4e7859f00760f5406d84b90c5e0a0423089b311a2014c03287e1109e1fac43687d500ce1a6c34e857d0c8e128c27a852508960444411805f1ac1019e002803b01b60a044d988d1053205243b6876902ce019c088852509ea13dc25187790c8e185433b4067800a2ae40268a4480cb0014337802312ee02ec00b89cf07aa12e4317820f08c226cc468880d1aaa017c088852509ea12f202fc005006e1e1c55c804d0eea291411d81cb0c9a05ec3ce87de80a700141ea84b91366234426a84d90a42204c3ff8247100a203c40f87d708961a740d881490ef1013604f80f0809723ec022800114060014084891f041e02d400b83dd142238840468a9514d6020c521848d044a21a4146815102721b2c39681bf0276253405c8097091e1612022c2fb0029009600283550c9a3402011c20f016a0ccc22b8f1b00ce054200ac001002a28d4011805f01e5008e0028001002a02d451a80b708ae25dc140814f01760ca400b89cf041e256c47d8045123e2f1c75a80230d32280c4a68469012e072425883411d8e2f9a011c00505020ca401d89b311a239fc3e68143004500560028001002e0e1c46889b31476273c51a86d111f6017c4ad804d04fe247c5e3832d1d6a05dc00a814d1d96337c5b587cd006a08e452a825316e203bc1b187750f2a1db200ac005000228d447d805f009a247c00b89cf178e256c0bb8eb504fe00ec4d988d1070e00543e687d314aa1df45b88341009625dc3e88025028a008e3b487970045012e00287b308a224c40ee811a802b001451a87b30186000451d86d111f6017c026891f002e273c5e3832d1d6a256c13f803b136623441ee8311053205040a280271982014c04c879712ee008c00a84b9142238846a08a6b0936130c0254023800a29545fd8064802b001438288591056136c13f88051062220c3918015004600d455c8be70fb61f9c17882f3042e033c06f8d0107aa0f942828524804700143bb880102ee0c3c3bc810f155a178c1f7834307aa008c4284065800a05dc52a881f108e0fd465883d509ea13ec2c1405f800a0dc416a800300dd014e1b5893100a6068a026c005002e0b7c028826d009a24fc23e80bc809b001400b82df00a209b41d1893f08d20302022c2df0099000650180050586017c14d801707ba23ec0018ced11a226cc4e7862f142238745e3875707aa13e451a8045029e0ccc46e894d12ee0534140835b00ca191c41387ed00d220145d9807b050200043b4835d0f1901ee00281710a8604aa034c005103e211c22586af02790196002820f04de02dc16a8003002e025c35181a9024a01a202fc757000a0b0c47d805f002e23444d989cf12b6247c022827f1d6a0ccc46e8977029a0d646a587db0fbe1f9c3be8b69006a000202fc2df0eae013600280171272014405b814f04da1a5421c892e802f066c00b402184a62a944d14017802e0194501401791f60084107801700060b54026807b01760dc409a804700be280a03dc04d011d005e03d807f1406001401080bb12b623ec107871f03ea060400b81771d6a268c18f87ad0c8e29545f38341096101fe51a804d809a280a03dc95b1406001447d8021016a02c40fa8263009a247c62d8a35002e054432580e3063e058411a870080bf008405a80b113ca017c28c4047822a011a02fc2d5041e02d4241805f04460882033c0050846039a032c021003e083c05a820d08a602fc4b5404d81620084089820f016a02dc13781b306a200ba010c19b004228ea021c11f00060b541b880d900f50086501800511f61b44033832d009a047c05881f5041a098c48f802112b63ad413f80430f9e3b2c14c825b00c9010e00281f5123e05dc1438a350b4202c404c87db0f5e094c4d1809d04ca010c3804021823e0b541b8808b01b2082c1cd802080cf01345018287026101960a0814a809b019402680af1209013603288ef000a013413483de809b01341708d5680cb28ec002806507be23ec501875301fa098c0588099022607cc0b7873503e219ec08089e5094501961348a0280bf026461e8b8706de0dc44f284cc807f00141b882d5000605640b5402f8d7e1b1c0628ea28057132c5f282fe805317ac0be4005844e0014501402184aa03740548106803f083c05a810b198d006616f826d01a60b1c68f81f702bd004654d81a4801b12d404a800c800b06d40028b0100910016008801f010e095c04c801f0052006400880ed041e01941ed808702a2068451a8093000a279a00fc011003e0264010401f8022083c04c802f0126007c0a8803f00560f6c042894d0e59) (ReplayFast.packedGroup 5 0x47c01488fb000600045018005002a005c4e780090b3e256c08f80631476001c48f810904b2032a00aca03000a02ec51d832d1a9e005c4e780090b3e19bc4ad827f023e026410d825b002a067475a81770bba054c0ab817f02820a643e687d314aa1df412987ef034d005608f891f0212175412f83c8801300144ad803b002e273c4d988d107ba002451a891f178e016c0bb8a3b1a9e009c053801514223b2c5b583d50f9a090c11c8a55108e094c2c0854311650056061811f00c2086c07d801b176a11a42518551080205d2003c06b0009000e0008015000636bc501820f016a114c12b8175090a088a001c00511f6005416a80030002047c00b8a3500b6133c00c833d06ca0cc40cf831d04ba09c40ca80a9000e31f200cc2d5009e047c3d98020802b001400b89cf12b60054325859f00320c7c00088fb002a1d4451d866f123e280c00f811f002e114c2ea847b0a55006605d8dae802b001400088fb12b6047c00b89cf1366234451a805b1476353c1968019002a247c5e38eb502ee2dac7658cdf04861f340198a55134a00f200cc005146a016c51d832d1a9e256c13f811f002e273c4d988d10032030c3d9891f178e3ad4017897704ce01b4498834106ce0da423a8be7162e1f6c26087cf03c20a640a08208805f001419686ff04fe352c1ac87db0f9e1f9c1888acd0fba0bcc4158145042e033c06884331a020f542814029800600fc2ee8043000a047c16a820b007e01c400b80b5041e007c03182fd005e00a4600402382ae2b02004c11f00a20b7c49c8be304da040423a82790d26002419c4021866201e43c94019800a1ecc06180510322000c16f815d0452034c23a805d0381005602d80510031000600280170002005433788d11366273c2cf846111f6011410780bb004625dc01b819d048a008450884b9140600d44ad837105aa04d417e804709ea1464323835100d217f40374035800a0f540a682810b3e0b340bb83f1004a268c66680350f5a050c4594021800a00dc02280bb11f6005400b89cf0b3e0f74501800519da2a544ad8eb5013a05dc0104037808a000400a866f004602ec4cd804b000a19bc01189770176005c4e7859f00760f5406d84b90c5e11844d988d100a6019c01b807702220404026852500ca20c2026c0050492167c01d83d501b60a0423084f509ee128c323804d109e1fac436857d0b0619dc3548543053a1854044404d800a015c12484610b3e20341398297042618540fc87bd0ced00de002803b0b3e11841ea84b9009a01ec03f884f10da1f0c02c8615010a00da029c005140619bc01189770176005c4e7859f00760f5406d84b90c5e)))) (q (q (ReplayFast.packedGroup 4 0x400a80111476083c0408a350496053c05b894d018a11a42fd80171af20be42584017800200540088a3b010228d40a7894d016e083c06284690bf607cc07f824b01322c2c0ff81fb01c6002c03a401580020122008c7610002264a007c187093500360748ac104790026004800f11f5002600088e2800f11a422a8054800704bc0f34001800202946828001001a005440e8005000203ac00b8015003a002447c8e410076236c47488f107aa239444e88df000e0b340bb800300fa00443e687d30f9e211c3be80e10b0208fc2a18712802300141ea827f059a00943828177000e0cb4368803b05a60c440a28cc1002208fc3d687af0fca211c44286490b061604338827b01a90046002878d157222cc06780e1055a1f9c17a4003800a00340008003003a0dac0d2893100620c24008811917ca0ffc1838204801b003400080a51a09003600080a51716008400480190002007400b88f911fa02ec472889d11d223c446f8461097200d403e83330019008600080eb0192236a00cc02d0001002600080a5171600244774015814a2e2a006c0050002000c00e836b006200ac1844009800a0004001801707ba29ac24189b9091a00341488186800700040528b8b0012000c3a8881c80130d2c0004003800200744734001800a005c000800311f6) (ReplayFast.packedGroup 3 0x20400680191c32002c243800f84a2006c007400b8002020400a8e19013221a41468155021a004c00d800b003900660008009002202641418015146a07c40068017050e0204174801909ca006c5da80c508d217ec200855103b607ac2108d830121005e0008009002202641418015146a07c40408051002e054c1128157150611a40cc80a3036e06e200fc257003e121401040238022094404c80410072088a010c0090022114c02d825700c60ffc08e8202803b002409f80110132062c0c485511b0619fc295401980020054174800901322a0c6a08072802f004404c828304d6008c10340118002004400a89e68023)) (q (ReplayFast.packedGroup 2 0xa3c00740038002002c00880990506005451a81f101020024062846908aa093c2fd8117000500260058017002202641418a1d02ae0282003c1f1000e020c0b28172800f000400481f10102004400a80991c3221a414681850376008c0ab81e30922001c6c1849f0835002e000801101320a0c00a8a3503e2) (q (ReplayFast.packedGroup 1 0x400a8a3b13261d7c00080050022026414180151326020451a828707ba273c0538a1107aa005c48f8bc7001609041c18b6b02da256c0018007090e) (ReplayFast.packedGroup 0 0x3000202ca001c00300020204008801e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h10 h14 h26 h60 h64 h108 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z3641,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,⟨Z1111,(R Z4136 u42 42),Z1111,Z1111⟩,(R Z1865 u108 108),Z2755⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1242 26) 57),(R u57 Z2076 57),Z2892⟩,⟨⟨(R u71 Z748 71),Z3980,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1495,Z2401,(R u57 Z3110 57)⟩,⟨⟨Z945,Z4067,Z945,Z945⟩,Z1600,Z2618,Z3341⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3719,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u71 Z1158 71),Z4152,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u101 Z1899 101),Z2780⟩,⟨⟨(R (R Z515 u9 9) u12 12),Z3899,(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,Z1359,Z2170,(R u57 Z2919 57)⟩,⟨⟨Z804,Z3997,Z804,Z804⟩,(R u26 (R u14 Z1512 14) 26),(R u64 Z2438 64),Z3166⟩,⟨⟨Z977,Z4088,Z977,Z977⟩,(R Z1656 u128 128),Z2654,Z3479⟩⟩,⟨⟨⟨Z181,Z3778,Z181,Z181⟩,Z1193,(R u101 Z1938 101),Z2802⟩,⟨⟨(R Z593 u74 74),Z3924,(R Z593 u74 74),(R Z593 u74 74)⟩,(R Z1390 u123 123),(R u37 Z2290 37),(R u121 Z2940 121)⟩,⟨⟨Z864,Z4034,Z864,Z864⟩,Z1553,(R u57 Z2499 57),Z3252⟩,⟨⟨Z1018,Z4104,Z1018,Z1018⟩,Z1750,Z2683,Z3531⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3824,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,Z2028,Z2839⟩,⟨⟨(R u14 Z654 14),(R Z3944 u12 12),(R u14 Z654 14),(R u14 Z654 14)⟩,Z1438,Z2358,(R u57 Z3010 57)⟩,⟨⟨Z909,Z4050,Z909,Z909⟩,Z1572,Z2565,(R u64 Z3280 64)⟩,⟨⟨Z1058,Z4120,Z1058,Z1058⟩,Z1818,Z2700,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,Z4140,Z1124,Z1124⟩,(R Z1869 u108 108),Z2762⟩,⟨⟨(R u71 Z367 71),Z3876,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1253 57),(R u121 Z2102 121),Z2904⟩,⟨⟨Z758,Z3985,Z758,Z758⟩,Z1499,Z2411,(R u57 Z3123 57)⟩,⟨⟨Z952,Z4071,Z952,Z952⟩,Z1608,Z2627,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3726,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z4156,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 Z1908 37),Z2786⟩,⟨⟨Z525,Z3906,Z525,Z525⟩,Z1365,Z2193,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z823 1),Z4002,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u26 (R u14 Z1517 14) 26),Z2465,Z3202⟩,⟨⟨Z995,Z4092,Z995,Z995⟩,(R u37 (R u1 Z1672 1) 37),Z2663,Z3503⟩⟩,⟨⟨⟨Z186,Z3786,Z186,Z186⟩,Z1198,Z1957,Z2807⟩,⟨⟨(R Z597 u108 108),Z3928,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1394,(R u101 Z2316 101),(R u121 Z2944 121)⟩,⟨⟨(R u26 Z869 26),Z4038,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1557,(R u121 Z2519 121),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z1023,Z4108,Z1023,Z1023⟩,Z1756,Z2687,Z3540⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1224,Z2051,Z2850⟩,⟨⟨(R u14 Z676 14),(R Z3948 u12 12),(R u14 Z676 14),(R u14 Z676 14)⟩,(R Z1442 u90 90),Z2369,(R u57 Z3014 57)⟩,⟨⟨(R Z915 u90 90),Z4055,(R Z915 u90 90),(R Z915 u90 90)⟩,Z1582,Z2570,Z3319⟩,⟨⟨(R Z1072 u69 69),Z4124,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1831,Z2722,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z4144 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,(R u121 Z1279 121),Z2148,(R Z2909 u128 128)⟩,⟨⟨(R u14 Z773 14),Z3989,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1504,Z2418,(R u121 Z3137 121)⟩,⟨⟨Z961,Z4075,Z961,Z961⟩,Z1633,(R Z2644 u123 123),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z4160,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u37 Z1913 37),Z2792⟩,⟨⟨Z538,Z3910,Z538,Z538⟩,Z1370,(R (R Z2217 u108 108) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z845 65),(R Z4008 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1528,(R (R Z2484 u108 108) u128 128),(R Z3207 u128 128)⟩,⟨⟨Z1001,Z4096,Z1001,Z1001⟩,(R u101 (R u65 Z1698 65) 101),Z2675,Z3512⟩⟩,⟨⟨⟨Z190,Z3792,Z190,Z190⟩,Z1206,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨(R u14 Z609 14),(R Z3933 u60 60),(R u14 Z609 14),(R u14 Z609 14)⟩,(R u26 Z1405 26),Z2325,(R u57 (R u26 Z2953 26) 57)⟩,⟨⟨(R u26 Z879 26),Z4042,(R u26 Z879 26),(R u26 Z879 26)⟩,Z1562,(R u121 Z2532 121),(R u64 Z3266 64)⟩,⟨⟨Z1038,Z4112,Z1038,Z1038⟩,Z1763,Z2691,Z3566⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3835,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1228,Z2055,(R u64 Z2861 64)⟩,⟨⟨Z728,(R Z3952 u12 12),Z728,Z728⟩,Z1469,(R Z2380 u78 78),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z921,Z4059,Z921,Z921⟩,Z1586,Z2586,Z3323⟩,⟨⟨Z1077,Z4128,Z1077,Z1077⟩,Z1843,(R u101 Z2736 101),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z4148,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u101 Z1892 101),Z2771⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u26 Z1310 26),(R (R Z2166 u74 74) u108 108),(R u57 Z2915 57)⟩,⟨⟨Z794,Z3993,Z794,Z794⟩,(R u14 Z1508 14),Z2430,(R u121 Z3144 121)⟩,⟨⟨Z968,Z4080,Z968,Z968⟩,Z1644,Z2648,Z3427⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z3764,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨Z1183,Z4164,Z1183,Z1183⟩,(R u101 Z1933 101),Z2796⟩,⟨⟨Z577,Z3918,Z577,Z577⟩,Z1379,Z2228,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z853 65),Z4013,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1547 u78 78) u90 90),Z2488,(R u64 Z3220 64)⟩,⟨⟨Z1008,Z4100,Z1008,Z1008⟩,Z1724,Z2679,Z3521⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3813,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1213,(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z3938,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1428,(R u14 Z2344 14),(R u121 Z2975 121)⟩,⟨⟨Z897,Z4046,Z897,Z897⟩,Z1566,Z2551,(R u64 Z3273 64)⟩,⟨⟨Z1051,Z4116,Z1051,Z1051⟩,Z1799,Z2696,Z3572⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3854,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1233,Z2059,Z2886⟩,⟨⟨(R u71 Z740 71),(R Z3956 u12 12),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1475,Z2388,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z932,Z4063,Z932,Z932⟩,Z1594,Z2592,Z3328⟩,⟨⟨Z1102,(R Z4132 u42 42),Z1102,Z1102⟩,Z1854,(R u101 Z2746 101),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1120,(R (R Z4137 u42 42) u60 60),Z1120,Z1120⟩,(R Z1866 u108 108),Z2757⟩,⟨⟨(R u71 Z364 71),Z3873,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 (R u26 Z1244 26) 57),(R u121 Z2093 121),Z2897⟩,⟨⟨(R u71 Z749 71),Z3982,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1496,Z2404,(R u57 Z3111 57)⟩,⟨⟨Z947,Z4068,Z947,Z947⟩,Z1604,Z2619,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3721,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z4153,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u101 Z1901 101),Z2781⟩,⟨⟨Z520,Z3900,Z520,Z520⟩,Z1362,Z2183,(R u57 Z2920 57)⟩,⟨⟨(R Z806 u78 78),Z3998,(R Z806 u78 78),(R Z806 u78 78)⟩,(R u26 Z1513 26),(R u64 Z2452 64),Z3183⟩,⟨⟨Z979,Z4089,Z979,Z979⟩,(R Z1657 u128 128),Z2657,Z3483⟩⟩,⟨⟨⟨Z182,Z3780,Z182,Z182⟩,Z1194,(R u101 Z1939 101),Z2803⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z3925,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R Z1391 u123 123),(R u101 Z2304 101),(R u121 Z2941 121)⟩,⟨⟨Z865,Z4035,Z865,Z865⟩,Z1554,(R u57 Z2503 57),Z3253⟩,⟨⟨Z1020,(R Z4105 u42 42),Z1020,Z1020⟩,Z1752,Z2684,Z3533⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3826,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1221,Z2029,Z2841⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R Z3945 u12 12),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,Z1439,Z2361,(R u57 Z3011 57)⟩,⟨⟨(R Z911 u90 90),Z4052,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1577,Z2566,(R u64 Z3284 64)⟩,⟨⟨Z1062,Z4121,Z1062,Z1062⟩,Z1822,(R u37 Z2703 37),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,Z4141,Z1125,Z1125⟩,(R Z1870 u108 108),Z2764⟩,⟨⟨(R u71 Z368 71),Z3877,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1274 121),(R u121 Z2106 121),(R Z2906 u128 128)⟩,⟨⟨(R u14 Z761 14),Z3986,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1500,Z2412,(R u57 Z3124 57)⟩,⟨⟨Z954,Z4072,Z954,Z954⟩,(R u64 Z1610 64),Z2630,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),Z4157,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u37 Z1910 37),Z2788⟩,⟨⟨Z526,Z3907,Z526,Z526⟩,Z1366,Z2194,(R u57 Z2924 57)⟩,⟨⟨Z833,Z4004,Z833,Z833⟩,(R u26 Z1518 26),Z2470,Z3204⟩,⟨⟨Z996,Z4093,Z996,Z996⟩,(R u37 (R u1 Z1677 1) 37),Z2666,Z3505⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,Z1199,Z1958,Z2811⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z3930,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,(R u26 Z1395 26),(R u101 Z2317 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u26 Z873 26),Z4039,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1558,(R u121 Z2523 121),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z1025,Z4109,Z1025,Z1025⟩,Z1758,Z2688,Z3550⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1225,Z2052,Z2855⟩,⟨⟨(R u7 Z710 7),(R Z3949 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1444 u90 90),Z2372,(R u57 Z3015 57)⟩,⟨⟨(R Z916 u90 90),(R Z4056 u42 42),(R Z916 u90 90),(R Z916 u90 90)⟩,Z1583,Z2579,Z3320⟩,⟨⟨(R Z1073 u69 69),Z4125,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1833,(R u101 Z2729 101),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z4145,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 Z1889 101),Z2768⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1280 121),Z2160,(R Z2910 u128 128)⟩,⟨⟨(R u14 Z774 14),(R Z3990 u42 42),(R u14 Z774 14),(R u14 Z774 14)⟩,(R u26 Z1505 26),Z2420,(R u121 Z3138 121)⟩,⟨⟨Z964,(R Z4076 u60 60),Z964,Z964⟩,Z1634,(R Z2645 u123 123),Z3388⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨(R u71 Z1175 71),Z4161,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u37 Z1914 37),Z2793⟩,⟨⟨Z540,Z3914,Z540,Z540⟩,Z1372,(R (R Z2219 u108 108) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z847 65),Z4010,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1530,(R Z2485 u128 128),(R Z3208 u128 128)⟩,⟨⟨Z1002,(R Z4097 u60 60),Z1002,Z1002⟩,(R u101 (R u65 Z1703 65) 101),Z2676,Z3514⟩⟩,⟨⟨⟨Z191,Z3795,Z191,Z191⟩,Z1209,(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨Z637,(R Z3934 u60 60),Z637,Z637⟩,Z1425,Z2329,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨(R u26 Z882 26),Z4043,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1563,Z2537,(R u64 Z3267 64)⟩,⟨⟨(R Z1046 u5 5),Z4113,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1765,Z2692,Z3568⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1229,Z2056,(R u64 Z2868 64)⟩,⟨⟨(R u71 Z733 71),(R Z3953 u12 12),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1470,(R Z2381 u78 78),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z922,Z4060,Z922,Z922⟩,Z1588,Z2588,Z3324⟩,⟨⟨Z1078,Z4129,Z1078,Z1078⟩,Z1844,(R u101 Z2738 101),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3674,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z4149,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 Z1895 101),Z2772⟩,⟨⟨(R Z436 u74 74),Z3888,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1341,(R (R Z2167 u74 74) u108 108),(R u57 Z2916 57)⟩,⟨⟨Z801,Z3994,Z801,Z801⟩,Z1509,Z2432,(R u121 Z3149 121)⟩,⟨⟨Z969,Z4082,Z969,Z969⟩,Z1653,Z2650,Z3458⟩⟩,⟨⟨⟨Z178,Z3769,Z178,Z178⟩,⟨Z1186,(R Z4165 u60 60),Z1186,Z1186⟩,(R u101 Z1934 101),Z2797⟩,⟨⟨Z578,Z3920,Z578,Z578⟩,Z1381,(R (R (R Z2249 u12 12) u42 42) u60 60),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z854 65),(R Z4014 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1549 u78 78) u90 90),(R u57 Z2490 57),Z3226⟩,⟨⟨Z1012,Z4101,Z1012,Z1012⟩,(R (R Z1734 u2 2) u42 42),Z2680,Z3524⟩⟩,⟨⟨⟨Z285,Z3820,Z285,Z285⟩,Z1215,(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z3940 u12 12),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1429,(R u14 Z2345 14),(R u121 Z2977 121)⟩,⟨⟨Z902,(R Z4047 u60 60),Z902,Z902⟩,Z1568,Z2562,(R u64 Z3274 64)⟩,⟨⟨Z1053,Z4117,Z1053,Z1053⟩,Z1813,Z2697,Z3574⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3855,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1234,Z2060,Z2888⟩,⟨⟨(R u71 Z742 71),(R (R Z3957 u12 12) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1476,Z2389,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z935,Z4064,Z935,Z935⟩,Z1595,Z2594,Z3333⟩,⟨⟨Z1104,(R Z4133 u42 42),Z1104,Z1104⟩,Z1857,Z2748,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R Z4138 u42 42),Z1122,Z1122⟩,Z1867,Z2758⟩,⟨⟨(R u71 Z365 71),Z3874,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1248 57),(R u121 Z2096 121),Z2898⟩,⟨⟨(R u71 Z751 71),Z3983,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1497,Z2408,(R u57 Z3112 57)⟩,⟨⟨Z948,Z4069,Z948,Z948⟩,Z1605,Z2621,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z4154,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u101 (R Z1904 u69 69) 101),Z2783⟩,⟨⟨Z522,Z3902,Z522,Z522⟩,Z1363,Z2185,(R u57 Z2921 57)⟩,⟨⟨(R Z808 u78 78),Z4000,(R Z808 u78 78),(R Z808 u78 78)⟩,(R u14 Z1514 14),Z2457,Z3193⟩,⟨⟨Z992,Z4090,Z992,Z992⟩,(R Z1658 u128 128),Z2659,Z3486⟩⟩,⟨⟨⟨Z184,Z3783,Z184,Z184⟩,Z1195,(R u101 Z1940 101),Z2804⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z3926,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,(R Z1392 u123 123),(R u101 Z2310 101),(R u121 Z2942 121)⟩,⟨⟨(R u26 Z866 26),Z4036,(R u26 Z866 26),(R u26 Z866 26)⟩,Z1555,Z2511,Z3257⟩,⟨⟨Z1021,Z4106,Z1021,Z1021⟩,Z1753,Z2685,Z3534⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1222,Z2048,Z2843⟩,⟨⟨(R u14 (R u10 Z659 10) 14),(R Z3946 u12 12),(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1440,Z2366,(R u57 Z3012 57)⟩,⟨⟨(R Z912 u90 90),Z4053,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1580,Z2567,(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨Z1067,Z4122,Z1067,Z1067⟩,Z1825,(R u37 Z2710 37),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1126,Z4142,Z1126,Z1126⟩,(R u37 Z1875 37),Z2765⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1276 121),(R u121 Z2109 121),(R Z2907 u128 128)⟩,⟨⟨(R u14 Z762 14),Z3987,(R u14 Z762 14),(R u14 Z762 14)⟩,(R u26 Z1501 26),Z2414,(R u121 Z3132 121)⟩,⟨⟨Z956,Z4073,Z956,Z956⟩,(R u64 Z1615 64),(R Z2641 u123 123),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),Z4158,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u37 Z1911 37),Z2790⟩,⟨⟨Z529,Z3908,Z529,Z529⟩,Z1367,Z2195,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z840 65),Z4005,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u26 (R u14 Z1519 14) 26),Z2476,(R Z3205 u128 128)⟩,⟨⟨Z999,Z4094,Z999,Z999⟩,(R u37 (R u1 Z1678 1) 37),(R Z2668 u60 60),Z3508⟩⟩,⟨⟨⟨Z188,Z3789,Z188,Z188⟩,Z1200,(R u37 (R u7 Z1962 7) 37),Z2813⟩,⟨⟨Z599,Z3931,Z599,Z599⟩,(R u26 Z1396 26),(R u101 Z2320 101),Z2946⟩,⟨⟨(R u26 Z875 26),Z4040,(R u26 Z875 26),(R u26 Z875 26)⟩,Z1559,(R u121 Z2525 121),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z1028,Z4110,Z1028,Z1028⟩,Z1760,Z2689,Z3563⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3831,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1226,Z2053,Z2858⟩,⟨⟨(R u7 Z716 7),(R Z3950 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1447,(R Z2378 u78 78),(R Z3024 u60 60)⟩,⟨⟨Z917,Z4057,Z917,Z917⟩,Z1584,Z2580,Z3321⟩,⟨⟨(R Z1075 u69 69),(R Z4126 u60 60),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1839,(R u101 Z2732 101),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1141 7),Z4146,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 Z1890 101),Z2769⟩,⟨⟨(R u65 Z427 65),Z3883,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1282 u90 90),(R Z2164 u108 108),(R Z2911 u128 128)⟩,⟨⟨Z790,Z3991,Z790,Z790⟩,(R u26 (R u14 Z1506 14) 26),Z2424,(R u121 Z3142 121)⟩,⟨⟨Z966,Z4077,Z966,Z966⟩,Z1635,(R Z2646 u123 123),Z3397⟩⟩,⟨⟨⟨Z160,Z3762,Z160,Z160⟩,⟨Z1177,(R Z4162 u60 60),Z1177,Z1177⟩,Z1931,Z2794⟩,⟨⟨Z541,Z3915,Z541,Z541⟩,Z1373,(R (R Z2220 u108 108) u123 123),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z849 65),Z4011,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1535,(R (R Z2486 u108 108) u128 128),(R Z3210 u128 128)⟩,⟨⟨Z1003,(R Z4098 u60 60),Z1003,Z1003⟩,(R u101 (R u65 Z1704 65) 101),Z2677,Z3515⟩⟩,⟨⟨⟨Z192,Z3805,Z192,Z192⟩,Z1210,(R u101 (R u71 Z1988 71) 101),Z2830⟩,⟨⟨Z641,Z3936,Z641,Z641⟩,Z1426,(R u14 Z2333 14),(R u121 Z2973 121)⟩,⟨⟨Z891,Z4044,Z891,Z891⟩,Z1564,Z2541,(R u64 Z3268 64)⟩,⟨⟨(R Z1049 u5 5),(R Z4114 u42 42),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1773,Z2693,Z3569⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3839,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1230,Z2057,(R u64 Z2874 64)⟩,⟨⟨(R u71 Z736 71),(R Z3954 u12 12),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1471,Z2382,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨Z924,Z4061,Z924,Z924⟩,Z1589,Z2589,Z3325⟩,⟨⟨Z1098,Z4130,Z1098,Z1098⟩,Z1847,(R u101 Z2742 101),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z4150 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 Z1896 101),Z2773⟩,⟨⟨Z493,(R Z3895 u12 12),Z493,Z493⟩,Z1346,(R Z2168 u74 74),(R u57 Z2917 57)⟩,⟨⟨Z802,Z3995,Z802,Z802⟩,(R u14 Z1510 14),Z2434,(R u121 Z3150 121)⟩,⟨⟨Z970,(R Z4085 u42 42),Z970,Z970⟩,(R Z1654 u128 128),Z2651,Z3463⟩⟩,⟨⟨⟨Z179,Z3775,Z179,Z179⟩,⟨Z1187,(R Z4166 u60 60),Z1187,Z1187⟩,(R u101 Z1936 101),Z2798⟩,⟨⟨Z580,(R Z3921 u42 42),Z580,Z580⟩,Z1384,Z2276,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z856 65),Z4015,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1551 u78 78) u90 90),(R u57 Z2493 57),Z3237⟩,⟨⟨Z1015,Z4102,Z1015,Z1015⟩,(R (R Z1737 u2 2) u42 42),Z2681,Z3528⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z3821,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1217,Z2011,Z2836⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z3941 u12 12),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,Z1430,(R u14 Z2349 14),(R u121 Z2978 121)⟩,⟨⟨Z903,Z4048,Z903,Z903⟩,Z1569,Z2563,(R u64 Z3278 64)⟩,⟨⟨Z1054,Z4118,Z1054,Z1054⟩,Z1814,Z2698,Z3575⟩⟩,⟨⟨⟨Z360,Z3861,Z360,Z360⟩,Z1235,Z2061,Z2889⟩,⟨⟨(R u71 Z745 71),(R Z3958 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1478,Z2394,Z3105⟩,⟨⟨Z938,Z4065,Z938,Z938⟩,Z1597,Z2615,Z3335⟩,⟨⟨Z1106,(R Z4134 u42 42),Z1106,Z1106⟩,Z1860,Z2753,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1123,(R Z4139 u42 42),Z1123,Z1123⟩,(R Z1868 u108 108),Z2760⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1250 57),(R u121 Z2100 121),Z2901⟩,⟨⟨Z754,Z3984,Z754,Z754⟩,Z1498,Z2409,(R u57 Z3118 57)⟩,⟨⟨Z950,(R Z4070 u42 42),Z950,Z950⟩,Z1606,Z2626,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R Z4155 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z1905,Z2784⟩,⟨⟨Z523,Z3905,Z523,Z523⟩,Z1364,Z2191,(R u57 Z2922 57)⟩,⟨⟨Z811,Z4001,Z811,Z811⟩,Z1515,Z2463,Z3194⟩,⟨⟨Z994,Z4091,Z994,Z994⟩,(R u37 (R u1 Z1666 1) 37),Z2660,Z3500⟩⟩,⟨⟨⟨Z185,Z3784,Z185,Z185⟩,Z1197,(R u101 Z1941 101),Z2806⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z3927,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R Z1393 u123 123),(R u101 Z2313 101),(R u121 Z2943 121)⟩,⟨⟨Z868,Z4037,Z868,Z868⟩,Z1556,(R u121 Z2516 121),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z1022,Z4107,Z1022,Z1022⟩,Z1755,Z2686,Z3536⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3828,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1223,Z2049,Z2847⟩,⟨⟨(R u14 (R u10 Z663 10) 14),(R Z3947 u12 12),(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,(R Z1441 u90 90),Z2367,(R u57 Z3013 57)⟩,⟨⟨(R Z914 u90 90),Z4054,(R Z914 u90 90),(R Z914 u90 90)⟩,Z1581,Z2568,Z3317⟩,⟨⟨(R Z1070 u69 69),Z4123,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1827,(R u37 Z2716 37),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3660,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,Z4143,Z1128,Z1128⟩,(R u37 Z1885 37),Z2766⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1277 121),Z2112,Z2908⟩,⟨⟨(R u14 Z772 14),Z3988,(R u14 Z772 14),(R u14 Z772 14)⟩,Z1502,Z2415,(R u121 Z3136 121)⟩,⟨⟨Z958,Z4074,Z958,Z958⟩,Z1627,(R Z2642 u123 123),Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),(R Z4159 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u37 Z1912 37),Z2791⟩,⟨⟨Z535,Z3909,Z535,Z535⟩,Z1369,Z2214,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z843 65),Z4007,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u14 Z1520 14),(R (R Z2482 u108 108) u128 128),(R Z3206 u128 128)⟩,⟨⟨Z1000,Z4095,Z1000,Z1000⟩,(R u101 (R u65 Z1692 65) 101),Z2674,Z3509⟩⟩,⟨⟨⟨Z189,Z3791,Z189,Z189⟩,Z1201,(R u37 (R u7 Z1971 7) 37),Z2817⟩,⟨⟨(R u14 Z602 14),Z3932,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1399,(R u101 Z2322 101),(R u57 Z2951 57)⟩,⟨⟨Z877,(R Z4041 u42 42),Z877,Z877⟩,Z1560,(R u121 Z2529 121),(R Z3263 u123 123)⟩,⟨⟨Z1032,(R Z4111 u60 60),Z1032,Z1032⟩,Z1761,Z2690,Z3564⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1227,Z2054,Z2859⟩,⟨⟨(R u7 Z722 7),(R (R Z3951 u12 12) u42 42),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1468,(R Z2379 u78 78),Z3093⟩,⟨⟨Z919,Z4058,Z919,Z919⟩,Z1585,Z2583,Z3322⟩,⟨⟨Z1076,(R Z4127 u60 60),Z1076,Z1076⟩,Z1842,(R u101 Z2734 101),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3668,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z4147,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1891 101),Z2770⟩,⟨⟨(R u65 Z428 65),Z3884,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u26 (R u10 Z1302 10) 26),(R (R Z2165 u74 74) u108 108),(R u57 Z2914 57)⟩,⟨⟨Z791,Z3992,Z791,Z791⟩,(R u26 Z1507 26),Z2427,(R u121 Z3143 121)⟩,⟨⟨Z967,Z4078,Z967,Z967⟩,Z1637,Z2647,Z3424⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z3763,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨Z1182,Z4163,Z1182,Z1182⟩,(R u101 Z1932 101),Z2795⟩,⟨⟨Z545,Z3916,Z545,Z545⟩,Z1378,(R (R Z2221 u108 108) u123 123),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z851 65),Z4012,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1541,(R (R Z2487 u108 108) u128 128),Z3211⟩,⟨⟨Z1007,Z4099,Z1007,Z1007⟩,Z1712,Z2678,Z3519⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3809,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1212,(R u101 (R u71 Z1997 71) 101),Z2832⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z3937,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1427,(R u14 Z2339 14),(R u121 Z2974 121)⟩,⟨⟨Z894,Z4045,Z894,Z894⟩,Z1565,Z2547,(R u64 Z3272 64)⟩,⟨⟨Z1050,(R Z4115 u42 42),Z1050,Z1050⟩,Z1788,Z2694,Z3570⟩⟩,⟨⟨⟨Z334,Z3840,Z334,Z334⟩,Z1231,Z2058,Z2882⟩,⟨⟨(R u71 Z739 71),(R Z3955 u12 12),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1472,Z2383,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z926,(R Z4062 u60 60),Z926,Z926⟩,Z1592,Z2591,Z3327⟩,⟨⟨Z1101,Z4131,Z1101,Z1101⟩,Z1850,(R u101 Z2745 101),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1151,Z4151,Z1151,Z1151⟩,(R u101 Z1898 101),Z2776⟩,⟨⟨Z512,(R Z3896 u12 12),Z512,Z512⟩,Z1349,(R (R Z2169 u74 74) u108 108),(R u57 Z2918 57)⟩,⟨⟨Z803,(R Z3996 u60 60),Z803,Z803⟩,(R u26 Z1511 26),Z2435,Z3158⟩,⟨⟨Z974,(R Z4086 u42 42),Z974,Z974⟩,(R Z1655 u128 128),Z2653,Z3477⟩⟩,⟨⟨⟨Z180,Z3776,Z180,Z180⟩,⟨Z1189,Z4167,Z1189,Z1189⟩,(R u101 Z1937 101),Z2799⟩,⟨⟨Z589,(R Z3922 u42 42),Z589,Z589⟩,(R Z1389 u123 123),(R u37 Z2285 37),(R u121 Z2939 121)⟩,⟨⟨Z859,Z4016,Z859,Z859⟩,(R (R Z1552 u78 78) u90 90),(R u57 Z2497 57),Z3251⟩,⟨⟨Z1017,Z4103,Z1017,Z1017⟩,Z1749,Z2682,Z3530⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z3823,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1219,Z2022,Z2837⟩,⟨⟨(R u14 (R u10 Z653 10) 14),(R Z3943 u12 12),(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1437,Z2356,(R u121 Z2980 121)⟩,⟨⟨Z906,Z4049,Z906,Z906⟩,Z1571,Z2564,(R u64 Z3279 64)⟩,⟨⟨Z1056,Z4119,Z1056,Z1056⟩,Z1817,Z2699,Z3577⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2064,Z2891⟩,⟨⟨(R u71 Z746 71),(R Z3959 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1494,Z2395,(R u57 Z3106 57)⟩,⟨⟨Z943,Z4066,Z943,Z943⟩,Z1598,Z2616,Z3339⟩,⟨⟨Z1107,(R Z4135 u42 42),Z1107,Z1107⟩,Z1863,Z2754,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
