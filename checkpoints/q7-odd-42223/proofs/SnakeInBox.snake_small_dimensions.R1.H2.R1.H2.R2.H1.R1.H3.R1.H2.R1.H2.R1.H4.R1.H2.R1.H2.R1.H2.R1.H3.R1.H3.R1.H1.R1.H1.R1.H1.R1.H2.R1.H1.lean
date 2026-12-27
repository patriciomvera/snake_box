import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2472778 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 16643981398) (lf 95119098552453) (lf 95119098552453)) (lf 35738356260897) (lf 136905372803303)) (node (node (lf 918828892453732493) (lf 11274616839) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053937981860438178) (lf 8560262142083443753096) (lf 62129856929839)) (node (node (lf 10330320810210796666888) (lf 126454307012636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 132504104607919) (lf 120960776175764) (lf 69826438225983)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 12986944728738600452128) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 869299194305118368) (lf 8855486620552901755048)) (node (node (lf 3288604689) (lf 1695879) (lf 3288604689) (lf 3288604689)) (lf 130303739076749) (lf 14832771277) (lf 140203773485231)) (node (node (lf 7969822186296669536392) (lf 125355600674856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 66526963769369) (lf 3285391)) (node (node (lf 53330676293649) (lf 12885606464) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021037) (lf 128108474179749) (lf 3359023))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 57727649128487) (lf 15369609413) (lf 62129722662989)) (node (node (lf 1220629) (lf 85772107743256) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1958095) (lf 132507057856721)) (node (node (lf 51131384569877) (lf 126455380754476) (lf 51131384569877) (lf 51131384569877)) (lf 106115288719513) (lf 1810525) (lf 3211535)) (node (node (lf 123708011454617) (lf 16912449603) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956087) (lf 131407277777063) (lf 3359035))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (lf 8560118005452542083208) (lf 99135754527527676485877828) (lf 132507057823917)) (node (node (lf 30238247673875) (lf 136349643374616) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 132506252353737) (lf 16712007896)) (node (node (lf 6375612447) (lf 16107044916) (lf 6375612447) (lf 6375612447)) (lf 1414164371881811994) (lf 1135030266232406172) (lf 3375385)) (node (node (lf 24741763391523) (lf 15301640271) (lf 24741763391523) (lf 24741763391523)) (lf 106115691372703) (lf 66527500754985) (lf 3227975)))) (node (node (node (node (lf 10872733828) (lf 3539287) (lf 10872733828) (lf 10872733828)) (node (lf 774711505958748292) (lf 126458870415456) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238779502624) (lf 136904835915945)) (node (node (lf 1302673) (lf 425991) (lf 1302673) (lf 1302673)) (lf 59926672416811) (lf 1695949) (lf 69826438324327)) (node (node (lf 10330573015638421438472) (lf 139648446742556) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751766673) (lf 1540279456911376406) (lf 1720444884026638398)) (node (node (lf 35736342749209) (lf 13893058618) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977629) (lf 123710025113761) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196643) (lf 139654083887216) (lf 96218610196643) (lf 96218610196643)) (lf 565315) (lf 7449960491)) (node (node (lf 10805715085) (lf 15033491552) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486540) (lf 13758931085) (lf 9372026984762365821102)) (node (node (lf 32437673631771) (lf 138549740404776) (lf 32437673631771) (lf 32437673631771)) (lf 170427993604118) (lf 15101272217) (lf 3350935)) (node (node (lf 123705863954589) (lf 131954281152576) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 127558718357668) (lf 3375413))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 56630687899719) (lf 62129722466349)) (node (node (lf 15944596496389) (lf 100065759117336) (lf 15944596496389) (lf 15944596496389)) (lf 12819226795) (lf 62128917192777) (lf 1085498367919390896)) (node (node (lf 121506840682651) (lf 139649520484396) (lf 121506840682651) (lf 121506840682651)) (lf 136901614297241) (lf 53332555702301) (lf 3326223)) (node (node (lf 8265006124671624773776) (lf 13422477384) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576148511) (lf 127558852591782) (lf 3277119))) (node (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 32438747504683) (lf 99135754527527676485861384) (lf 139104127590605)) (node (node (lf 47832447000599) (lf 94568469331996) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446957) (lf 8855446076609906966728) (lf 136904768684216)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 69825498701911) (lf 3490073)) (node (node (lf 55528357404707) (lf 16107044943) (lf 55528357404707) (lf 55528357404707)) (lf 105015911309487) (lf 62129454227497) (lf 3424585)))) (node (node (node (node (lf 4630585349) (lf 3277149) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 132506789388457)) (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 90673421238057828838834188) (lf 1679437) (lf 110621361578709332567638062)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 132503030800529) (lf 53332287348809) (lf 17114579134)) (node (node (lf 35736342732825) (lf 126456320278586) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 1013431976714698912) (lf 3506473))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (lf 127005875314855) (lf 55530236715013) (lf 16040943787)) (node (node (lf 14026940553) (lf 16107044871) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 10404368998033204142098) (lf 102266124582956) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642742935) (lf 136904298930377) (lf 3383707)) (node (node (lf 88521223381137) (lf 13422362691) (lf 88521223381137) (lf 88521223381137)) (lf 1135012671898615964) (lf 61029942616103) (lf 3506485))) (node (node (node (lf 79790579942186610048679940) (lf 3375481) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318121824393) (lf 113263121064070) (lf 132507057873125)) (node (node (lf 10182728842672787832836) (lf 109961363914776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040583343) (lf 101553310987325458780586000) (lf 991333)) (node (node (lf 8117288054694580748428) (lf 548916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614182553) (lf 16980386013) (lf 3522835)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 62129454243941) (lf 3440961))) (node (node (node (lf 9887797112474236461060) (lf 3441023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 128106595131529) (lf 9298240007368016167116)) (node (node (lf 84023517438318590189256710) (lf 105563585773596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695639569) (lf 1810649) (lf 139104127525053)) (node (node (lf 12819112095) (lf 12214460470) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 140202833862815) (lf 3277083)) (node (node (lf 29139809902597) (lf 16912449615) (lf 29139809902597) (lf 29139809902597)) (lf 140200551866527) (lf 66528037642313) (lf 3162443)))) (node (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 56628003282983) (lf 138553766936676) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171361) (lf 136905372803273)) (node (node (lf 1187857) (lf 13422878792) (lf 1187857) (lf 1187857)) (lf 130304007577771) (lf 7315497029) (lf 140203907735783)) (node (node (lf 101715631349897) (lf 11274936360) (lf 101715631349897) (lf 101715631349897)) (lf 8855301943827497287824) (lf 48934106505241) (lf 3187075)) (node (node (lf 53330676293661) (lf 139650460008506) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 59930162274341) (lf 3375405))) (node (node (node (lf 1122439) (lf 3178861) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 125907840344261) (lf 68727060930667)) (node (node (lf 7674638256168252833928) (lf 16912449543) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 909391) (lf 13577312605488242360368)) (node (node (lf 1286173) (lf 13892943916) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 1117015867454455960) (lf 3260681)) (node (node (lf 123705863938193) (lf 15301640259) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244511) (lf 1612349146718330918) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 3506553) (lf 92918464454789) (lf 92918464454789)) (lf 128104447385737) (lf 44535120453641) (lf 130307900350637)) (node (node (lf 10268876933) (lf 123155503644696) (lf 10268876933) (lf 10268876933)) (lf 62125695688749) (lf 114912724066449) (lf 827445)) (node (node (lf 8117414157133615890572) (lf 704564) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1116994424628641944) (lf 16980353229) (lf 3211543)) (node (node (lf 11476967587) (lf 704591) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 66528037642343) (lf 3547567))) (node (node (node (lf 95118293049477) (lf 10200743943) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 7969930299079227113608) (lf 9298240007367613317292)) (node (node (lf 100066162565254) (lf 13892812828) (lf 100066162565254) (lf 100066162565254)) (lf 106114751783085) (lf 1810581) (lf 139104060407996)) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 53332690051153) (lf 3522847)) (node (node (lf 55528894341157) (lf 15033172054) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751483038) (lf 132506789404901) (lf 3293515))))) (node (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 16912449622) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 132506789404873)) (node (node (lf 918828892453707908) (lf 11275395112) (lf 918828892453707908) (lf 918828892453707908)) (lf 1053944579064430763) (lf 647245) (lf 69826572574823)) (node (node (lf 10330573015638421454868) (lf 131951865233436) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106114751766697) (lf 52232641372183) (lf 210015244632158)) (node (node (lf 18144022470681) (lf 139650191573046) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860085) (lf 12986944728738332016672) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 139653412798566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 869299194305052832) (lf 1925227)) (node (node (lf 5436088337) (lf 704519) (lf 5436088337) (lf 5436088337)) (lf 6936768500368374268044) (lf 15906513101) (lf 140203773452463)) (node (node (lf 7969822190145161576584) (lf 126455112319016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307581975) (lf 66526426767385) (lf 3293443)) (node (node (lf 87045020344130017658339344) (lf 123158187999296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100906021021) (lf 129757943210180) (lf 3457327))) (node (node (node (lf 22541666164741) (lf 3408241) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 13758931077) (lf 62129722662957)) (node (node (lf 15944596496403) (lf 92369177608216) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 1712209) (lf 1085498367919587536)) (node (node (lf 85837127663781805736280084) (lf 131952938975276) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184567) (lf 68725987057755) (lf 3244303)) (node (node (lf 123708011454609) (lf 17046683715) (lf 123708011454609) (lf 123708011454609)) (lf 69823350956079) (lf 130857454854342) (lf 3391803))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 99135164195684672269221896) (lf 139104396091597)) (node (node (lf 47830433718291) (lf 138548666662936) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 123709085524113) (lf 16712007864)) (node (node (lf 2080595991) (lf 16643981364) (lf 2080595991) (lf 2080595991)) (lf 1414163272302936090) (lf 1826911) (lf 3408153)) (node (node (lf 29139809902627) (lf 15302516836) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117047) (lf 57731273269289) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1026915284316102818) (lf 131956428636256) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1441187619047604256) (lf 128108608430249)) (node (node (lf 1433745) (lf 1105972) (lf 1433745) (lf 1433745)) (lf 59926672416805) (lf 1925325) (lf 69826438324271)) (node (node (lf 88520954929301) (lf 94569274638376) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833297) (lf 12617996333166656798742) (lf 140203773386943)) (node (node (lf 53328528793625) (lf 12482953274) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 1013431976714764496) (lf 3408169))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707747) (lf 138555109113976) (lf 100616656707747) (lf 100616656707747)) (lf 581699) (lf 1630363545496281130)) (node (node (lf 11879456909) (lf 15301640199) (lf 11879456909) (lf 11879456909)) (lf 8707709974640019669132) (lf 15906611405) (lf 9372026984762097385646)) (node (node (lf 32437539397651) (lf 139649252048936) (lf 32437539397651) (lf 32437539397651)) (lf 1396149973036613654) (lf 16711885001) (lf 3449251)) (node (node (lf 106113677910169) (lf 136352327729216) (lf 106113677910169) (lf 106113677910169)) (lf 139100905906333) (lf 129757741613220) (lf 3391797))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331913224) (lf 98530627489893313900199942) (lf 68726792429613)) (node (node (lf 29139004497941) (lf 102264782405656) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 53331750363153) (lf 1085498367650955440)) (node (node (lf 103914386186389) (lf 12214255668) (lf 103914386186389) (lf 103914386186389)) (lf 106115288604825) (lf 68725987057693) (lf 3457297)) (node (node (lf 8265006124671624741008) (lf 123158724870216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216705591) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 114912455614661) (lf 139104127590573)) (node (node (lf 47832446984211) (lf 10469408796) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672337) (lf 8265082710607389065360) (lf 136904768684216)) (node (node (lf 86441664369572614550798358) (lf 105565330604086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637226) (lf 53332690001951) (lf 3522841)) (node (node (lf 29140078370853) (lf 16107823216) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309471) (lf 66527500738633) (lf 3457353)))) (node (node (node (node (lf 1409392645) (lf 3211615) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 126459138850916) (lf 30239321546787) (lf 30239321546787)) (lf 106115691421857) (lf 136904835899593)) (node (node (lf 1695903) (lf 12886007872) (lf 1695903) (lf 1695903)) (lf 90673421238059478307602444) (lf 5436448837) (lf 110621361574202983892762670)) (node (node (lf 88520954929289) (lf 105564391079976) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607889) (lf 66526963769431) (lf 140203706269886)) (node (node (lf 53328528777241) (lf 131953878499386) (lf 53328528777241) (lf 53328528777241)) (lf 33538661785629) (lf 1013431976446263456) (lf 3522857))) (node (node (node (lf 188423) (lf 3506535) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 11953832472922519257092) (lf 130857723322538)) (node (node (lf 11879587985) (lf 16107233392) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 663631) (lf 13577312605488510992432)) (node (node (lf 102815008792731) (lf 105564659515436) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 123709622395033) (lf 3178761)) (node (node (lf 106113677893785) (lf 647235) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 57731273252903) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289447) (lf 1035941177416278150) (lf 139104396091627)) (node (node (lf 10182836931262867980292) (lf 10201194520) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1450033) (lf 101553901283135817486237712) (lf 991285)) (node (node (lf 8117414157133615939732) (lf 13422362676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 15101304989) (lf 3178773)) (node (node (lf 2886000675) (lf 136352864600136) (lf 2886000675) (lf 2886000675)) (lf 69823216672799) (lf 66527500755045) (lf 3473729))) (node (node (node (lf 86321394720901) (lf 3473791) (lf 86321394720901) (lf 86321394720901)) (lf 102816082665643) (lf 128107668971721) (lf 9298240007368016167084)) (node (node (lf 84023517546408279781031942) (lf 10469531676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62126769446929) (lf 1777861) (lf 16980476124)) (node (node (lf 14966595743) (lf 13893025846) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 123160269275294) (lf 3391773)) (node (node (lf 55528894308389) (lf 16913129596) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 66528037642281) (lf 3195211)))) (node (node (node (node (lf 4630814725) (lf 3342687) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 139653278580836) (lf 56628540153895) (lf 56628540153895)) (lf 106115557105825) (lf 136905372803241)) (node (node (lf 3288473613) (lf 647175) (lf 3288473613) (lf 3288473613)) (lf 103915460059301) (lf 5167947789) (lf 132507192058031)) (node (node (lf 6789122479188201341064) (lf 13892911144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 66526426882073) (lf 3195139)) (node (node (lf 35736342700049) (lf 109964048269376) (lf 35736342700049) (lf 35736342700049)) (lf 106115557187741) (lf 13134568226422339960868) (lf 3391789))) (node (node (node (lf 1237127) (lf 3309933) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 15369576645) (lf 62129722712109)) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 1712335) (lf 13577312604388730732592)) (node (node (lf 18143888236565) (lf 11543429164) (lf 18143888236565) (lf 18143888236565)) (lf 855785096552431766) (lf 6376104027) (lf 3326217)) (node (node (lf 123708011454621) (lf 15435874371) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956091) (lf 1612345848116068390) (lf 3473719))) (node (node (node (lf 92919001325701) (lf 3539321) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 44535120437257) (lf 139104127639725)) (node (node (lf 10537312389) (lf 125354526933016) (lf 10537312389) (lf 10537312389)) (lf 35737416622121) (lf 132506252353741) (lf 2039929)) (node (node (lf 2214846491) (lf 15033172020) (lf 2214846491) (lf 2214846491)) (lf 1116998273120665752) (lf 14832738461) (lf 3227927)) (node (node (lf 11476983971) (lf 1695830) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 62129454243913) (lf 3178821))) (node (node (node (lf 112711552966797) (lf 10201653272) (lf 112711552966797) (lf 112711552966797)) (lf 102816082649251) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 1253401) (lf 10469687324) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 1613973) (lf 139104060407996)) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 53332689952801) (lf 3277089)) (node (node (lf 95119098552483) (lf 15301640278) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588483047582) (lf 136904835916005) (lf 3342667))))) (node (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 17046683734) (lf 125905424130181) (lf 125905424130181)) (lf 1441187619047702576) (lf 132506789404841)) (node (node (lf 9961593105864873607174) (lf 11543085063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 876635) (lf 62129856897071)) (node (node (lf 10330573011789929414664) (lf 136349911810076) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 97318390276241) (lf 1540282755513507910) (lf 210015244632126)) (node (node (lf 35736342749213) (lf 105565599039546) (lf 35736342749213) (lf 35736342749213)) (lf 33539064438813) (lf 12986944727638820388896) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 136355548954736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194036617376) (lf 7449976939)) (node (node (lf 82209907429036952849055752) (lf 1106006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488486564) (lf 14832738501) (lf 9372026984762366017742)) (node (node (lf 7969822190145161560200) (lf 131952670539816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170428463505446) (lf 15101272265) (lf 3318163)) (node (node (lf 88521357631641) (lf 125357211287616) (lf 88521357631641) (lf 88521357631641)) (lf 106115557073053) (lf 129757943210148) (lf 3522863))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 15369543813) (lf 68727060930637)) (node (node (lf 29138736029715) (lf 94568200896536) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 53331750395977) (lf 1085498367919587504)) (node (node (lf 85837127663781805736230924) (lf 136350985551916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107875993) (lf 53332555816989) (lf 3260687)) (node (node (lf 7084274890716363292816) (lf 13422420040) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956063) (lf 130857454854310) (lf 3440955))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034107016) (lf 99135754527523827993837576) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 139648178307096) (lf 30238650343447) (lf 30238650343447)) (lf 62125695672361) (lf 132505178546321) (lf 16711876792)) (node (node (lf 4228112407) (lf 16912449588) (lf 4228112407) (lf 4228112407)) (lf 1414164371814563866) (lf 53332690034775) (lf 3424537)) (node (node (lf 55528088969251) (lf 15435874383) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117039) (lf 66528037642341) (lf 3375433)))) (node (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 136354475212896) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1441187618913386528) (lf 136905372803301)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 90671650296583557193433100) (lf 1925327) (lf 69826438291503)) (node (node (lf 84122774184073) (lf 11274715176) (lf 84122774184073) (lf 84122774184073)) (lf 106114751733905) (lf 1540282755446259734) (lf 17114710238)) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (lf 35738221912093) (lf 8302034753247350751392) (lf 3424553))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774371) (lf 139654620758136) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 16040960235)) (node (node (lf 10805715081) (lf 15301927012) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488437388) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 50031738724379) (lf 11543150636) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 14564270233) (lf 3482023)) (node (node (lf 123705863954585) (lf 138551351017536) (lf 123705863954585) (lf 123705863954585)) (lf 864795044787617948) (lf 1062977070777794724) (lf 3424565))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 98531217785703672605851654) (lf 59930162339885)) (node (node (lf 29138736029701) (lf 105563317338136) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 62127843385361) (lf 1085497268139327664)) (node (node (lf 103914654638229) (lf 12482723892) (lf 103914654638229) (lf 103914654638229)) (lf 136902151184553) (lf 12839492372788972978204) (lf 3490065)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 130857387475110) (lf 3375425))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (lf 58826892337187) (lf 128107132035271) (lf 130307497500845)) (node (node (lf 47832447049751) (lf 100066027552796) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 10805829787) (lf 12214362166) (lf 10805829787) (lf 10805829787)) (lf 104466222637210) (lf 69825498701855) (lf 3195163)) (node (node (lf 24741763391493) (lf 16643981391) (lf 24741763391493) (lf 24741763391493)) (lf 140200551866551) (lf 66527500738601) (lf 3490121)))) (node (node (node (node (lf 4630618117) (lf 3244383) (lf 4630618117) (lf 4630618117)) (node (lf 56627600613411) (lf 131956697071716) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 136904835899561)) (node (node (lf 1695919) (lf 1105987) (lf 1695919) (lf 1695919)) (lf 97318390292645) (lf 6241787981) (lf 132507192090855)) (node (node (lf 88520954912905) (lf 11274838056) (lf 88520954912905) (lf 88520954912905)) (lf 8855234388183685070992) (lf 53332287348761) (lf 140203706269886)) (node (node (lf 35736342732817) (lf 136351925076026) (lf 35736342732817) (lf 35736342732817)) (lf 68723570810925) (lf 1013430876934635680) (lf 3244331))) (node (node (node (lf 319495) (lf 3539303) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 11953940561512599404548) (lf 1941613)) (node (node (lf 14027071633) (lf 16643981319) (lf 14027071633) (lf 14027071633)) (lf 7449468971) (lf 647239) (lf 111225344864161882050265136)) (node (node (lf 10604478619) (lf 11543273516) (lf 10604478619) (lf 10604478619)) (lf 104465954168998) (lf 136904298930329) (lf 3211529)) (node (node (lf 123705863938201) (lf 704579) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244535) (lf 61029808136231) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289445) (lf 126457663250566) (lf 132507057873069)) (node (node (lf 86321931657349) (lf 13892780056) (lf 86321931657349) (lf 86321931657349)) (lf 26941189365801) (lf 123709085556937) (lf 1024101)) (node (node (lf 8117414157133615939724) (lf 647220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1116998273120780456) (lf 139103322218701) (lf 3195157)) (node (node (lf 1306066984232058915) (lf 138551887888456) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 96114251527134608856825886) (lf 57731273498697) (lf 3506497))) (node (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 128107132035209) (lf 8855504637150434525356)) (node (node (lf 100615985504407) (lf 109961632350236) (lf 100615985504407) (lf 100615985504407)) (lf 91882494582086001678942224) (lf 1777813) (lf 16980476092)) (node (node (lf 10671579287) (lf 12214517814) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 139652943691934) (lf 3522845)) (node (node (lf 55528088969221) (lf 17046683727) (lf 55528088969221) (lf 55528088969221)) (lf 140200551833759) (lf 62129453998121) (lf 3244363)))) (node (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199971) (lf 131956831289446) (lf 30239724199971) (lf 30239724199971)) (lf 7121298999747529801888) (lf 136904835670185)) (node (node (lf 2214731785) (lf 1695751) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 7315628109) (lf 140203907735727)) (node (node (lf 7969714099905612644488) (lf 11274993704) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557072917) (lf 66526963769417) (lf 3227907)) (node (node (lf 53328528744465) (lf 12885549120) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472891) (lf 130307766132933) (lf 3457325))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 13490495621) (lf 59930565189677)) (node (node (lf 1812127763) (lf 17046683655) (lf 1812127763) (lf 1812127763)) (lf 91277957943850287122169894) (lf 1695943) (lf 132507192107241)) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (lf 104465886920854) (lf 6376087579) (lf 3178765)) (node (node (lf 106113677861009) (lf 16107044931) (lf 106113677861009) (lf 106113677861009)) (lf 35738356211759) (lf 13208364209916567142438) (lf 3506487))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123428) (lf 48933703852041) (lf 139104396091621)) (node (node (lf 85772108734596) (lf 126454038577176) (lf 85772108734596) (lf 85772108734596)) (lf 62125695688745) (lf 123709085556881) (lf 206716307046488)) (node (node (lf 2214846487) (lf 15301640244) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 16980353181) (lf 3277079)) (node (node (lf 93469629776035) (lf 15033172047) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117051) (lf 62129454243881) (lf 3227973))) (node (node (node (lf 918820095555379332) (lf 10469212167) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167022243) (lf 8560262138234951729288) (lf 62129856929895)) (node (node (lf 18143619768341) (lf 123155772080156) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 14832836805) (lf 139104060407996)) (node (node (lf 14966579351) (lf 131953610063926) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 12986944728738600517712) (lf 3359011)) (node (node (lf 125905424130211) (lf 15435874390) (lf 125905424130211) (lf 125905424130211)) (lf 1581121) (lf 128108608659657) (lf 3178833))))) (node (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 125359358771296) (lf 125905692565637) (lf 125905692565637)) (lf 1441187619047702560) (lf 136904835915977)) (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 10330573015638421454856) (lf 138548935098396) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 132503030833321) (lf 1540282755513507862) (lf 210015244501054)) (node (node (lf 53328528793629) (lf 109963645616186) (lf 53328528793629) (lf 53328528793629)) (lf 35738221977645) (lf 123710025179297) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 138554572243056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869298094524989600) (lf 7315742763)) (node (node (lf 9731940489) (lf 15033171975) (lf 9731940489) (lf 9731940489)) (lf 8707655931444491223180) (lf 15906480325) (lf 8855513644349823500462)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (lf 170428463505430) (lf 16711950553) (lf 3326211)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 1062977070777794724) (lf 3178801))) (node (node (node (lf 40134925950981) (lf 3457393) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 1630279) (lf 68727060930605)) (node (node (lf 29139004465171) (lf 10200973336) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 88521223397525) (lf 138550008840236) (lf 88521223397525) (lf 88521223397525)) (lf 136901614297257) (lf 68725987057741) (lf 3293455)) (node (node (lf 8264866511433774596240) (lf 13893173320) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576148527) (lf 1071984270166769830) (lf 3522875))) (node (node (node (lf 7379454313395251101828) (lf 3506557) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 99135754527527676485877768) (lf 132507057627309)) (node (node (lf 47830836387863) (lf 92369446043676) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605713) (lf 132506252353681) (lf 136904768684216)) (node (node (lf 6375596055) (lf 17046683700) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 69825498701915) (lf 3473689)) (node (node (lf 29140078338083) (lf 15436734566) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117023) (lf 62129454227529) (lf 3408201)))) (node (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284316102788) (lf 138553498501216) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691421881) (lf 132506789388489)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 90673421238059478307651620) (lf 15705161932) (lf 110620845065368920025317422)) (node (node (lf 101715094462613) (lf 100066832859176) (lf 101715094462613) (lf 101715094462613)) (lf 132504104607913) (lf 1777753) (lf 17114710206)) (node (node (lf 18143888220177) (lf 125356808634426) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311917) (lf 1013431976714764448) (lf 3457321))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 139654889193596) (lf 100617059377319) (lf 100617059377319)) (lf 55530505183301) (lf 15906726059)) (node (node (lf 11879456905) (lf 15436144742) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 50029859659795) (lf 100067101294636) (lf 50029859659795) (lf 50029859659795)) (lf 105015777091735) (lf 16711884953) (lf 3547567)) (node (node (lf 123708011454623) (lf 139650862661696) (lf 123708011454623) (lf 123708011454623)) (lf 1135012671898730668) (lf 1892455) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335525) (lf 98531217821735768159698950) (lf 110016824868412175078228012)) (node (node (lf 29139004465157) (lf 10201096216) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 62128917192721) (lf 1024121)) (node (node (lf 6936696433977169445004) (lf 12885426228) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184537) (lf 15101305037) (lf 3358995)) (node (node (lf 2617548835) (lf 126457259802696) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 1908841) (lf 3408193))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 128107132035269) (lf 139104127393965)) (node (node (lf 84022336846697872777953286) (lf 102265050841116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446953) (lf 8855446076609906966672) (lf 1711436585126035516)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 105785658223678075989245982) (lf 3244315)) (node (node (lf 55528357437477) (lf 16644694136) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 57731139051561) (lf 3539273)))) (node (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 136354743648356) (lf 30239724216359) (lf 30239724216359)) (lf 106115557171377) (lf 128108474212521)) (node (node (lf 927837191354318982) (lf 13422362631) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915728511147) (lf 7315529805) (lf 140203907735787)) (node (node (lf 101715631349909) (lf 109962437656616) (lf 101715631349909) (lf 101715631349909)) (lf 8855301943827497320592) (lf 66526426882121) (lf 3162371)) (node (node (lf 53328528777233) (lf 138550948364346) (lf 53328528777233) (lf 53328528777233)) (lf 68723570810909) (lf 1876069) (lf 3309867))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 13758963909) (lf 62129722712165)) (node (node (lf 14027202705) (lf 16644104312) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 778319) (lf 13577312605488510795824)) (node (node (lf 12483543195) (lf 109962706092076) (lf 12483543195) (lf 12483543195)) (lf 104465954168982) (lf 136903761928345) (lf 3227913)) (node (node (lf 106113677893777) (lf 15033172035) (lf 106113677893777) (lf 106113677893777)) (lf 35738356244527) (lf 1612349146718330950) (lf 3408183))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 84122371432581) (lf 84122371432581)) (lf 101716168319113) (lf 1646665) (lf 139104127639781)) (node (node (lf 10537345173) (lf 10201251864) (lf 10537345173) (lf 10537345173)) (lf 35737416622125) (lf 132505178579145) (lf 1024053)) (node (node (lf 8117414155484147122316) (lf 1695796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1116998273120780440) (lf 139103322218653) (lf 3227925)) (node (node (lf 11208532131) (lf 139651399532616) (lf 11208532131) (lf 11208532131)) (lf 106115691405495) (lf 57731273498665) (lf 3522881))) (node (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 8560262142083443769540) (lf 9298240007368015970476)) (node (node (lf 86871620378758) (lf 10469629980) (lf 86871620378758) (lf 86871620378758)) (lf 97318524526761) (lf 1810629) (lf 16980345020)) (node (node (lf 12819095707) (lf 123157516910646) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 1843297) (lf 3440927)) (node (node (lf 29140078338053) (lf 17047347326) (lf 29140078338053) (lf 29140078338053)) (lf 7084410014100092207262) (lf 66527500509225) (lf 3260747)))) (node (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 136354877866086) (lf 56628540137507) (lf 56628540137507)) (lf 869299194305118384) (lf 9150666052579048063176)) (node (node (lf 5435957257) (lf 1105999) (lf 5435957257) (lf 5435957257)) (lf 130304812884133) (lf 14027432133) (lf 140203773485287)) (node (node (lf 7969822190145161576596) (lf 123156577386536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136010772) (lf 53332287234073) (lf 3252619)) (node (node (lf 53330676293657) (lf 13893107776) (lf 53330676293657) (lf 53330676293657)) (lf 103916399599773) (lf 130307766132901) (lf 3522861))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (lf 26940786663461) (lf 125907571875973) (lf 68727060930661)) (node (node (lf 1234000593027235859) (lf 17046757502) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11879702699) (lf 1827023) (lf 132507192074417)) (node (node (lf 33537319477269) (lf 125355869110316) (lf 33537319477269) (lf 33537319477269)) (lf 106115288719529) (lf 1558297154291458074) (lf 3162383)) (node (node (lf 123705863905425) (lf 16643981379) (lf 123705863905425) (lf 123705863905425)) (lf 35738356211743) (lf 131407277777095) (lf 3522871))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 57729796874249) (lf 132507057823949)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 132505178579089) (lf 136904835801273)) (node (node (lf 4228128799) (lf 15435874356) (lf 4228128799) (lf 4228128799)) (lf 1414164371881812010) (lf 139103053652125) (lf 3293463)) (node (node (lf 1351717) (lf 15034081376) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 66527500755017) (lf 3342661))) (node (node (node (lf 918828891648401540) (lf 10470088732) (lf 918828891648401540) (lf 918828891648401540)) (lf 837765199746654370) (lf 8560262142083443769480) (lf 69826572574827)) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849705) (lf 14832672917) (lf 2089087)) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 12986944728738600517664) (lf 3211559)) (node (node (lf 125905692565667) (lf 16107044950) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260913) (lf 128108608659625) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xed4518c2e90809 0x25145128a3386f2 0x174c50e4a35932a 0x176450a45d38bca) (w 0x235a2e9c5d31426 0x272a2f2c5130a42 0x272251bc9f90a2e 0x28de51b85130a3a)) (q (w 0x28e62a285650afd 0x28ee26385490b09 0x28f6076856b0a0d 0x28fe11086850b71) (w 0x290607485150a11 0x98a521c21b0b71 0x25a302c6050462 0xaa2522c1b90352))) (q (q (w 0x1e9a523c39f06d2 0x21417a873f10ba 0x1e9e43287aa85eb 0x1c9a524c7b5064d) (w 0x1eb2393c0010e52 0x154437947ad8e56 0x1c7442787f49497 0xfda526c001090e)) (q (w 0xeb2527c0890116 0x123a528c3e307da 0x1cbc3eb4a538ab2 0x271c52986f294ab) (w 0x295e331848e94a7 0x1c344e3869714a6 0x1c7638f871c94a7 0x217c3a0471f8002)))) (q (q (q (w 0x296600080850e36 0x214c52dc8550fa1 0x297e30d86e294bb 0x1f34530c86d0f69) (w 0x100c532c32514c7 0x20b2533c2e10436 0x14bc3724a6990da 0x254a536c34914d7)) (q (w 0x21944314a6f8dae 0xa12539c7cf14e3 0xa1615682a903b2 0x275253ac19f080d) (w 0x1692529ca5314de 0x20c42dc4a6f8cc2 0x29ba53bc7bb0e5a 0xd3452f4a798c1a))) (q (q (w 0x25a53ec91714f7 0x25a53fc1af0386 0x152c2bf4a81836e 0x21439487489507) (w 0x1cca3a4c7e30e53 0x21402a873f10ba 0x2a161a786e280ab 0x22543c1bf012d)) (q (w 0x21943b14a8983fa 0x2a2e08287ab8f56 0x1eca546c51b1391 0x21b43e647b38e5e) (w 0x2a460cf840a951f 0x2a4e1ba86350de9 0x200a54ac669091d 0x2a664388a9790aa))))) (q (q (q (q (w 0x21c43dcc8550f71 0x2a762ae86fa9537 0x1cbc43b4a9f8cd6 0x2a5632b8a949543) (w 0x15fa551c1910819 0x20042834aa58ad2 0x2aa62b48aa78e62 0x16aa555c5ff0b89)) (q (w 0x21544294aad89ee 0x20bc42a8870955f 0x2ace436886a9563 0x2ad64e686d912a5) (w 0x16aa55bc6d312a5 0x18542d24ab9888a 0x1efe39787be9577 0x1c1a417c855105d))) (q (q (w 0x15a43ebc7d71542 0x21ae547886a9543 0x2acc4204a8f8e0a 0x2afe3598703157b) (w 0x207a560c4fb0b55 0x1b9a431c86310ca 0x209c4124ac38a5e 0x15fc562c7d5104b)) (q (w 0x29965328404958f 0x17ec3714ac98782 0x2b362ae86f69597 0xc9a567c60d0dc1) (w 0x2b4e2038ad194c6 0x13cc2d44ad581d2 0xce40bd80f695af 0x217c3f94ad9866a)))) (q (q (q (w 0x2b6e04284870e82 0x1d8256ec6850cfa 0x40c56fc7b510da 0x2b8e1e5870695c3) (w 0x4d2572c86d1081 0x29843c44ae782f2 0x2bae559881c95d3 0x18543754aed8e06)) (q (w 0x2bc62fd86e095df 0x1e0a579ca8f0809 0x16c43824783907a 0x2bde187826295eb) (w 0x2be629981c10245 0x10ec57dc6170b45 0x2bfe448800895fb 0x168a580c8930011))) (q (q (w 0x14dc3754b038876 0x2c1e21d85a8960b 0x221c0044b098c2e 0xc7c3d387ce9617) (w 0x2c3e30986e6961b 0x22588c66b0de9 0x14b40914b139116 0x2c5e45b8008962b)) (q (w 0x1f3c3cdc8650f35 0x1d6442f876c9633 0x2c6e316848e8edb 0x102a58ec3a70de9) (w 0x14dc5874b1f94ba 0x2c863358b1c961f 0x2082591c6650de9 0x2c962c2872b8e56)))))) (q (q (q (q (q (w 0x123a392c7250ebd 0xf741b6475f8caa 0x20ae432882a964f 0x1e72594c2fd012d) (w 0x1cbc3ba479d9092 0x12ec25e847e8eeb 0x2cb639687ae9657 0x2cbe17e822f04c5)) (q (w 0xce2598c3df0665 0x5c404b4b338456 0x8ac1994b358586 0x2cc61178b30966f) (w 0x1c3a1edc3db012d 0x14d40914b3987c6 0x8ac12d4b3b8382 0x2cfe29586e6967b))) (q (q (w 0x10325a0c3e3066d 0x1cb442b4b4394ba 0x2d1e34c870e968b 0x9825a4c3511585) (w 0x12943794b4b8462 0x199436644a5894e 0x15043794b4d860e 0x16925a8c635169f)) (q (w 0x199437e4b538cba 0x10ec32e85ac8dfb 0x1dce432877296ab 0x123a5abc66b0b49) (w 0xe9c37b4b598ca6 0x2c763328b1c96b7 0x25a5aec1fd04c1 0xe2c4a34b5f8592)))) (q (q (q (w 0xe8c1b64b61870e 0x2d9606b812096c7 0x2d925b3c38b11c5 0x8bc04b4b658a5e) (w 0x18741a68b3e96d3 0x20b6572882c96d7 0x2b9613181d704c9 0x2db61f283e7012d)) (q (w 0x24c25b7c61d167d 0x2d625b8c38706ee 0x14cc2ca4b598cc6 0x144c4ac453389c2) (w 0x2dd628989a096e7 0x15745bbc3a90ded 0x2dee26a859496f3 0x1bda5bec43b0a01))) (q (q (w 0x18643704b7f8aae 0x2e0e06b811c9703 0x2e161a8861d1609 0xcda5c3c3ef06d5) (w 0xe8c37b4b8987da 0x2d7a5c6c55d1717 0x2d7e1b6837102e2 0xf6a5c7c5690e0d)) (q (w 0x7ec12d43d987b2 0x269432e89a887b7 0xfbc1f880969723 0x2e56586840c9727) (w 0x2e5e32d866f091d 0x1bca5ccc55d0df6 0xfa41b54b9b8c6a 0x1fce3f98486973b))))) (q (q (q (q (w 0x1bea5abc20316ad 0x1a0c3584b9f8c6a 0x2e8e1a786e49743 0xdb25cec2731739) (w 0x25c5d2c13307d6 0xf2c1934ba7973a 0x2eae1c48b949753 0x2eb64b181f3142d)) (q (w 0x1aa416882cb06d5 0x182c2284baf8c5a 0x217c38d4bb188aa 0x88410f8a589767) (w 0x2ed6193832501d6 0x2ede34185690e11 0x1c6638c87f1090d 0x1fc605982c5012d))) (q (q (w 0x25a5dcc3e50e1d 0x168a5ddc3130602 0xbfc04b4bbd8ca2 0x2efe0fe85a485ff) (w 0x10125e0c6950b89 0x3d404b4bc38782 0x2f1e34a85c2978b 0x16a25e4c65d0de5)) (q (w 0x2c1a5e5c205088a 0x1b4c4754bcd8bfa 0x1c5c42e8752979f 0x25a068c00101a2) (w 0x81413047538166 0x1f225e9c61517a3 0x10923e4c745107a 0x2f560de830d0696)))) (q (q (q (w 0x82e1058005041d 0x2002107c3d706d9 0x149c280480190da 0x18343714bd78aa2) (w 0x86c2f1824697b3 0xdcc0ba813497b7 0x2b261c38ac897bb 0x2f7e2eb821b0489)) (q (w 0x2f8601980350651 0x2a025f1c5ff04b9 0xe9420f842707ce 0x2f9610d83249503) (w 0x119a5f3c5230db9 0x1b725f4c5f50992 0x6b45434beb8a3a 0x2efe2ff8bbe950f))) (q (q (w 0x2fb61d082790555 0x16a25f7ca5b0ec9 0x209c3b44bf1887e 0x1b7408188590ed3) (w 0x85c1e3832497e7 0x2fde03d82ac97eb 0x1c8624387210fed 0x16aa3fbc3790809)) (q (w 0x8ac19a4bf98882 0x44e089825a97f7 0x16925fec07b02b1 0x14d43724bff8bfe) (w 0x13c0844c018692 0x301630986e09807 0x1d9a601c1931805 0x424603c78f1092))))))) (q (q (q (q (q (q (w 0x3026177804f0496 0x121a605c191080d 0xdec60547f58fea 0x303626485849817) (w 0x102c607ca5b0fd1 0x3046264819f08d2 0x102c52dca5b0f19 0x17e42d24c138496)) (q (w 0x1e3642a878c982b 0x1b7260bca5b0495 0x30660cc8b439686 0xa0a60dc2310669) (w 0x217439f4c1d857e 0x1e3a60fc0850ffa 0x14dc372472d8e5a 0x2d165a2878e9843))) (q (q (w 0x1b82611c07b0555 0x1ee45f24c258c0e 0x3a45244c278fa2 0x1f3450287318e62) (w 0x30a61a88a6a9493 0x16da615c34f14d5 0x1eac0844c2d8892 0x30c60f98c2f863e)) (q (w 0x2d0a3a0c7410109 0x1cbc3b54c3385d2 0x1dae42a87648e5f 0x3032601c51f1805) (w 0x21544108c358a3e 0x64c2c247658eca 0xc2417c8096986f 0xc2622485ba85f3)))) (q (q (q (w 0x2b6261cc0e9064d 0x2cb43c74ad98456 0x2cb610883388f1f 0x30ee07280e114b1) (w 0x186461ec5310dd1 0x31065318c38987f 0x11f2621c3b50806 0x311629b861d00c6)) (q (w 0x132436e8b2510a5 0x311e3698966964b 0x1402624c4cb08cd 0xca2625c5530a4a) (w 0x10323dac86d0f6a 0x1b82626c10717de 0x92a627c6190a62 0x28ba628c1f30bd2))) (q (q (w 0x1b5c4b34c538dae 0x101a62bca2f18ab 0x101a524c3b51492 0x1fec2434c5994c6) (w 0x1bae30d86ea8ff7 0x41a62dca690f11 0x281262ecc3915be 0x4540324c5f8a22)) (q (w 0x2cc2630c0ad003a 0x198c3794b31867e 0x1cae395880298c7 0x20043f248038afe) (w 0x170a633c50518cb 0x213c39b4c698d32 0x31ae06f85088e6f 0x214e42988551089))))) (q (q (q (q (w 0x23eec84f0fb9 0x56238bc85d0e2e 0x1412636c0770362 0x9d40ee4c6f8aca) (w 0x31ce10285a498e3 0x25a63ac6310501 0x183c2d14c779122 0x31ee26486ba98f3)) (q (w 0x192e32586471429 0x31f626084bb0d95 0x214263fc05f0171 0xfd404b4c819002) (w 0xc345944c8387e6 0x245c2f089ce990b 0x17dc2ef8922990f 0x7ac4904c87990e))) (q (q (w 0xf7c04b4c8983f2 0x37c19d4c8b87c2 0x1b342558b1a991b 0x3d45b44b1b8d96) (w 0x169a5b4c337066a 0x10b42d645a78406 0x1a5c32a86c8991f 0xe641ee84229923)) (q (w 0x32560f9893e9927 0x2123a2c83d0e89 0xb7417883d50f92 0xec01c8af887ab) (w 0x12fc25d85928f93 0x325e33d86b895f3 0x173264cc69f0e1d 0x18b43874c9b8cf6)))) (q (q (q (w 0x230c0f988da993b 0x328634b870e993f 0xe7c651c27906d5 0x31de4c48c76994b) (w 0x329e01d803d0665 0x49425680230105 0xa8a041c05f18fe 0x2acc42844ad86d2)) (q (w 0x438e876e9953 0x9dc0ee471d8262 0xc2c17d809684ef 0xc2e25180b885f7) (w 0x1f023b7c0b31669 0x1f643e347c190da 0x2cd62b187148f8f 0x21ba655c21b048d))) (q (q (w 0x96a656c7c310ca 0x1c6c0004caf80b2 0x32c6074898a8e37 0x1c52659c0e90651) (w 0x2ecc3ac4cb58cf6 0x1d140424bb38002 0x32de07485068e8b 0x109265cc6830b71)) (q (w 0x138c04b4cbb87c6 0x318601c8c60997b 0x1a263ac2cb18e9 0x130435640698072) (w 0x15ce25f85728d5b 0x1aaa2bac4bf0ae9 0x130435446ab8982 0x1a9626086a48d53)))))) (q (q (q (q (q (w 0x8da11dc03d0475 0x13043534237807a 0x8e601e82388d4f 0x3da07cc03b01f1) (w 0x12ec27440f78076 0x13be25d84ee89d3 0x13b2275c4bb09d5 0xe403244ed8976)) (q (w 0x19e01c806680cb 0x3c23f8c4c10fe1 0xcc07940f18066 0x134625984d081e7) (w 0x1132225c0370895 0xdc227444d806e 0x1460188050889f 0x10ca029c03100a5))) (q (q (w 0x10a421a44338852 0x15be25b856e886b 0x1a3a349c4b90d25 0x12cc269468f8972) (w 0x1a4625c869089a7 0x3ba112c0350449 0xd411140ef8066 0x89e01a82268447)) (q (w 0x2cba59dc34f1675 0x196c5f64b2f867e 0x32fe1a78b0497db 0x2eba02ac03100a9) (w 0x17c45924baf8982 0x30262fa8c08964b 0x2c6a61dc0331875 0xd145b44b1b98fa)))) (q (q (q (w 0xf5617783d496d3 0x212000c7230001 0x1cfc04247238e86 0x2163a380848e7f) (w 0x2923a1c74d0149 0x1d3c05f40a58e96 0x2fe3a880be8e8f 0x5aa3a5c77702d5)) (q (w 0x1df40ea416b8ef2 0x1d363d182bc83ab 0xaf23a7c7a10579 0x1fe424342bd8f4a) (w 0x1d46405853e890f 0x18aa29fc80d0a7d 0x21b43a3462b906e 0x75643681d48e8f))) (q (q (w 0x1faa3a7c86d0e9d 0x212441847779092 0x1df642488468ef3 0x1d32052c8490149) (w 0x209c3f6474d9092 0x1e8e41388068f43 0x14fa3a1c8270e85 0x21943e1453f904e)) (q (w 0x1d4643287508f4b 0x1e7a3e1c8550fd1 0x1f643c9479f8fb2 0x2fe3ec80be8f27) (w 0xaf20b5c7d902d5 0x217439f42bd8fb2 0x1d5642f87548e7f 0x1fca38dc85f0e35))))) (q (q (q (q (w 0x213c3f047d990be 0x1d5e42787568fc3 0x1e023adc84f0eb5 0x20f439c4781909e) (w 0x640c80008e73 0x121a042c8190109 0x1f2c39d44879032 0x1e1e3e587868e77)) (q (w 0x1132225c42b0895 0x10ac227444d8856 0x112e25a844a889f 0x113a226c4b50899) (w 0x12f4229444f896a 0x114625e845088a7 0x2222ac4bd08a9 0xfc00447cb912a))) (q (q (w 0x1fae01780088fd3 0x123a3f6c89f0011 0x12f45d847f39142 0x201e44c80088ff3) (w 0x22405c8830011 0x22b4004480d917e 0x209e43f80089033 0x22418c8af0011)) (q (w 0x223c0044837914a 0x211e43d8008907b 0x22424c8bb0011 0x22cc004484f9152) (w 0x217628e8b2490ab 0xaa242fc39f174d 0x7cc47f475f8ebe 0x3e408d486591ce)))) (q (q (q (w 0x21fe02c80b890db 0xdba450c3ed06d5 0xdca592c13307d6 0x148c46b4ba787da) (w 0x2a3446845238a2e 0x19c415645238a46 0xcda546c4450056 0xd0420e82f901ea)) (q (w 0x77220ec3d70732 0x2ec613a81fb0456 0x1f2e3e587ed14b1 0x206a3f6c69f0c65) (w 0x18e456d481b8e52 0x139c2ca4c7d85be 0x330e0ba80f89983 0x245648c891514b1))) (q (q (w 0xc92662c69f0b85 0x7bc1254cc7842e 0x332e04483149993 0x422666c6010dc1) (w 0xba435d4ccf97de 0x334e3c6884499a3 0xb9435d4cd58d76 0x33663d1850899af)) (q (w 0x2b7c5d44cdb8f7a 0x9a452c4cdd820a 0x33862b1871099bf 0x147c5f44ce38766) (w 0x2ba41224ce5809e 0xb843fb4ce797ca 0x33a65308be48fef 0x1b8a675c6350d75)))))))) (q (q (q (q (q (q (q (w 0x30e44ac4ced8c02 0x43cb827099df 0x33ce2638ada99e3 0x11a267ac7770ecd) (w 0x17d46084cf7981e 0x1c12608c04f05de 0x1fba67cc3251536 0x295c4a14cfb8f26)) (q (w 0x1b41494cfd9272 0x9ac0ea4cff85c6 0x13c2fa824a83ab 0x159c2b68ada9a03) (w 0x34161d386fc9a07 0x2112683c6070b89 0x1f842264d098f86 0x1a0c382444d8e46))) (q (q (w 0x342e30386e68fc3 0x340a686c44708c1 0x1f82687c4cb098a 0x344e2028d1190d6) (w 0x19ec3594d158776 0xb143534d178c6a 0x346e54c85049a33 0x170c2e482cf0d51)) (q (w 0x347e5c789749a3b 0x1692690c3750df5 0xb3411c4d238bf6 0x349e412884a9a4b) (w 0x141c694c8010ec1 0x34b64b9848e9a57 0x34be0cf819111f9 0xcd419c817b01ed)))) (q (q (q (w 0x34ce31686a69a63 0x2e3a69ac957091d 0x195c69a4d378776 0xf143914d398cd2) (w 0x7ac5ca4d3b8786 0x1f3455987089a7b 0x350633d85c29a7f 0x8446464d43888e)) (q (w 0x35163c7824a991b 0x123a64ac1eb1929 0xd0c3714d47933e 0x84406f833c9a93) (w 0x10841f082f89a97 0x1cf26a6c343084e 0xa3c038826f0e32 0x19ec3874d4f8526))) (q (q (w 0x354e1dd8c0a9aa3 0x1aca6aac6570df5 0x1a0c55f4d57957a 0x10e463c4abf8bba) (w 0x35661e787068873 0x356e33f86370d65 0x15ee35c857b0e11 0x30126aec6830e05)) (q (w 0xeec3f04d5f8a62 0x8943c187709ac3 0xae40e9853d0262 0x1c1c38280e101ca) (w 0xc941af83611ac2 0x29843e08ab31752 0x1e0e1da84070f9a 0x17126b1c66b0df5))))) (q (q (q (q (w 0x246c2474d658cf6 0xf3434387049acf 0x35ae2b68d589ad3 0x35b625c84b70e05) (w 0x5860af81610e0d 0x3ca6acc1671ab1 0x59c0814bb39766 0xedc2024d6f8312)) (q (w 0xecc3f04d7185b6 0x1dfe38d877e9ae7 0x35d625984b70b05 0x17cc1778b1f0db9) (w 0x35de3358a14963f 0x35e625984b90d71 0x41a349c83f0d25 0x1fda6bdc0330062))) (q (q (w 0x3c1244d7d8776 0x6642034d7f848a 0x9126c1c37b1b03 0x16126c2c21103be) (w 0xbbc4994d87832e 0xecc3874d8985ca 0x363632d8d349b17 0x37c19b4d8f8cde)) (q (w 0x240c32e88fe9b23 0x250c32e893e9b27 0x35de3328d769b2b 0x365e4b0865d12b9) (w 0x295e50a89e314ad 0x19a46ccc9eb091d 0x19bc6cc4d9b8cba 0xb8c1254d9d8cca)))) (q (q (q (w 0x295e6cd8a569b3f 0xeec17783770809 0x368e4f9848e9b43 0xc9a60fcc1f09a1) (w 0x352c1244da58792 0x36166c285c49a97 0x73e12581cf0491 0x7d602181f50495)) (q (w 0x9126d3cd4b020d 0x14226d4c1e10426 0x198c6b34dab9002 0x36be174890a9b5b) (w 0x22326d8c66b1215 0x3940834db397c2 0x66c206418b8316 0xe0c4a74db585da))) (q (q (w 0x8cc2e64db786fa 0x158c2c64db98cf6 0x36f611985c49b77 0x36fe16d83c30809) (w 0x1c326e0c3230491 0x3946d24dc38d2e 0x56e0ad83609b4b 0x371615c82b30489)) (q (w 0x56e1dc815b080d 0x371e1e483c70e45 0x37265f28a9b0fc1 0x372e4a9860712bd) (w 0x37361a18c8b0841 0x373e5c78a9b1871 0x131c56e4dd18796 0x2b7635d86b3099e)))))) (q (q (q (q (q (w 0x119a6e9c2ef1545 0x12cc25a8d791a12 0x23ac1d2892c9bab 0x2bb6576857c9baf) (w 0x30f26ecccdb0651 0x158c2824c3d8c26 0x14c42ca4ddb9002 0xb3c11b4ddd89c2)) (q (w 0x37862e485c31bbf 0x2acc2828d430e05 0x15a43814d439002 0x119421685a29bc7) (w 0x25326f2c5e30892 0x1dac4104de78716 0x19ec6c583249bd3 0x1c3a6c5c21b0b72))) (q (q (w 0x2af435846a18d42 0x1e8c2824deb8e06 0x86c2dd8ded9066 0x1e8c2834def8bc6) (w 0x33a43c44df18f7a 0x33a60f78bdf97be 0x37ce07380e314b1 0x2f126fac27d03b9)) (q (w 0x322c19a8337046a 0x3240844bc58682 0x15c465e4df78086 0x1eea65ec58f0b2a) (w 0x2f946fcc5bd0ef2 0x1d242254dfb8436 0x112e2dc85b70432 0x1d262b181810b1d)))) (q (q (q (w 0x1b926fec3c1064d 0x18642294dff8686 0xbfa700c6e10c02 0x76c14042ff8622) (w 0x3c6674281858e 0x3e0668b95081a 0xb3e16682cf0e1d 0x1f4a667c37712c9)) (q (w 0x381635d8e038efa 0xdf46f34e078812 0x38260c684069bcf 0xe6c09a4e0b877e) (w 0x2d4a706c37306d6 0x154437b4b538c22 0x384632e86f49c1f 0x2532709c51d1831))) (q (q (w 0x305c2064e158da6 0x385e02785e3182f 0x92270cca690b75 0x11246ec4a5b94b6) (w 0x2a5270dc21b1bb3 0x81c00449899312 0x3a470d4e1d83fe 0xd0c61589691196)) (q (w 0x265c37286f5075a 0x144470e894d0dae 0x157444884f11316 0x1bcc4a686d7132e) (w 0x184c4c88911130e 0x16ac2d185fb0c2a 0x26545eb898d1312 0x253436b89971c2a))))) (q (q (q (q (w 0x262427b86f29123 0x22444a686d7132e 0x261e701840c9123 0x208a4c5c2ef1a01) (w 0x147c60849958eee 0x385669386ba9823 0x13c1258c07020d 0x1b644a64c078bde)) (q (w 0x20ca448c891131e 0x298c2054e1b8f46 0x11246f74e1f97ca 0x38865598b8e9bdf) (w 0x1422711c1930205 0x1b5c4a64e259a52 0x1a0c53b83289c4f 0x1b8253bc5dd0436))) (q (q (w 0x34a40814e298a56 0x1c042c14e2b8a0e 0x1f4441086b90816 0x4243b3876b0efa) (w 0xbbc02784c90bea 0x389c4cb4701833e 0x38b629786e09c4f 0x38be5308a691b15)) (q (w 0x253436c8989131d 0x38c427c86f29c63 0x147c38048919122 0x38c629386e48e03) (w 0x2f0a448c8911c4d 0x389e17783c1184e 0x36aa719c1730ae9 0x1e3c6804e358892)))) (q (q (q (w 0x38e61708ce89c6f 0x41271dc5270dc1 0x109a71ec32915be 0x107a71fc1b7061a) (w 0x373464581a71652 0x16da594c34d1c7e 0x19ec3864dcd9bda 0x39061f286a69bdb)) (q (w 0x3082721c82d0b6d 0x14ac6124e458692 0x392632186b29c8f 0x392e26485f50d71) (w 0x1f7a726c5371809 0x187471447df8e4e 0x39462b1870c9c9f 0x160c729cac50815))) (q (q (w 0x1c3438785630766 0x395e72186b89cab 0x15ca72cc6090dc5 0x1c3472dc70f02fe) (w 0x397e40085049cbb 0x2a9c3e64e61903a 0x300a731c51514ea 0x13cc2d14e658196)) (q (w 0x39a653485b69ccf 0x141a714c6191c51 0x33ca735c0e90a2a 0x840904cf3899e) (w 0x39be2248d1a9cdb 0x39c641a87bf17c9 0x1bea739c1a10815 0x80c6914e758756))))))) (q (q (q (q (q (q (w 0x16dc53487e49cef 0xc9273dc4611cf3 0x380c35b4e7d8782 0x19ac73b4e7f8816) (w 0x1cfc39e80709cef 0x1cf6562858280e3 0x92a740c1eb0495 0x1e343b581090636)) (q (w 0x8441748ac89d07 0x1c2455e8e4a9d0b 0x2954741840c957b 0xc9a743c8291042) (w 0x13242c14ae195c2 0x3a2e17c841e9d13 0xcf270dce1b0a15 0x2a642854e8d8466))) (q (q (w 0x3a4671281069d1f 0x1c1a749cdab0fc9 0x1a0c6164e8f9d1e 0x32e62e88cb89d2b) (w 0x3a5e2ed844908cd 0x176c22486851cad 0x3a5c68486b89d33 0x172a684c04d099a)) (q (w 0x64c54145cb8c12 0x13242ed8ba09507 0x101c5f781069743 0x3a7655987069d37) (w 0x3a7e343867f15b5 0x3a862ee86850d71 0xf0c751c3c515b5 0x17a40f982449d4b)))) (q (q (q (w 0x3aa605a84789d4f 0x1b8a755c3471cb1 0x3abe1a38ead8c2a 0x6dc0d38c8b1d15) (w 0x3ac60b783369d17 0x297a759c5530b1d 0x11242844eb5868e 0x15ac2b28ada9d6f)) (q (w 0x3aee730857c9d73 0x1b9a75ec60d0dd1 0xd447564ebf8bf6 0x3b0e55987e09d83) (w 0x33e2762c0d70a01 0x17242e182110cf6 0x1f843418d5699f3 0x1e4c6e081069d8f))) (q (q (w 0x355c3824dc18e5e 0x1c1c575857e9aaf 0x3b2e39788769d93 0x2b40578b1b1bb9) (w 0x11dc23f802100ca 0x202258dc53109c2 0x18046344ddd94aa 0x3a428c8dd89d9b)) (q (w 0x85c1098a589d9f 0x3b46224850a94b3 0x31f2769c34d0dd1 0x29d263ec2f30c8a) (w 0x1cbc0834ed590d6 0x3b663448ada9daf 0x109276dccf51d2d 0x67c2064edd8302))))) (q (q (q (q (w 0x3b8622485049dbf 0x27604f809d0b05 0x10d2771c5f918d1 0x3ac43f84ee58022) (w 0x1fc61f18421083e 0x1692773c6530de9 0x69c04b4ee98406 0x3bb61018b529dd7)) (q (w 0x1bea775c1b71dd5 0x168a777c55f0cc6 0xabc2dc4ef18bf2 0x5bc09042b38566) (w 0xd145a5416f824a 0x2ee63518bb89697 0x1c5e38b87db0865 0x3bce2a285670af9))) (q (q (w 0x4fe09f81410b09 0x25c0a0c0f50675 0xd2c18682fd1916 0x3bd6264857c8677) (w 0x15fa77bc2310671 0x31a277cc5450ace 0x86c7674efb88a2 0x250449b893b1dfb)) (q (w 0xd8277fc1eb118a 0xb340ee4f01870a 0x147c0844f038592 0x27bc5ac4f05809e) (w 0x1d4e0b6875296b3 0x373254ac9ef1529 0x373622485110ad2 0x1b9a783c2ef0809)))) (q (q (q (w 0xe2c7834f098c12 0x3c3601580089e17 0x8cc3168d230b46 0x17ec2e48d1d0b86) (w 0x23e647c848e9e1f 0x8c4788c6090b91 0x7f43f485c89e27 0xe244d64f15840a)) (q (w 0x2bc1304397872e 0x1140844f1784ba 0x14b42804f19819a 0x5d407b4f1b81ae) (w 0x3c760cf8f0482eb 0x1ab278fc5d10b71 0x5cc3884f218c5a 0x3c8e04b8b6d084a))) (q (q (w 0x3c9626084bf0e19 0x1c3a793cae50475 0x107a794c3e50d3a 0x15047644f2b87ae) (w 0x3cbe36a895c9e5b 0xba449d4f318dae 0xf2c5c74f339342 0x18742988ed29e6b)) (q (w 0x3cde25184ee9da7 0x1c1279cc20504c9 0x11ea79dc3c30d1a 0x55223dc4c30082) (w 0x3ba44ae4f3d80ee 0x3cfe0ba83369dd3 0x1647a0c20104c9 0x33644194f43860a)))))) (q (q (q (q (q (w 0x8bc1f9833499b3 0x97478b83169e8b 0x3d1e0ba8ba6862f 0x152c2c288630ddd) (w 0x132428f88638326 0xec01e83389e93 0x3d36221802c9e97 0x235a721ce430d61)) (q (w 0x386c2db4f4f8892 0x39427a8c44901d2 0x13247034e518cf6 0x5f407b4e07833e) (w 0x9bc3154f538e22 0xfb4387462b8cfa 0x1b3479086ca9eab 0xce40bd83349e43))) (q (q (w 0x3d5e2b4850482f7 0xc227acc4cb08d1 0x1cac28543098baa 0x3d6e26585828e57) (w 0x3d7626581a10b09 0x37327afc22d0b89 0x3baa7b0c5db0d06 0x3d8e20f842105fa)) (q (w 0x2ca27b2c2310b95 0x14ac6ff4b298752 0x3da67b089589ecf 0x3cfe1ce8f3f041d) (w 0x1bdc37a84ab1b19 0x15a47444f6b874e 0x3dbe4128e889edb 0xcd27b8c0db1625)))) (q (q (q (w 0xcd27b9c22f07d2 0xfc2284f7587ae 0x3cfe1eb8f3e88a3 0x1bd27bbc6471431) (w 0x3d8448e4f798cae 0x3df62ff85c89ef7 0x3dfe3be8c9b0d61 0x2c4a7c0c5591a69)) (q (w 0x8046574f8383fa 0x3e1606d8b16995f 0x3df27c3cf611401 0x81458b4f898462) (w 0x14445004f8b83fa 0x12bc0a481349f1b 0xa5414e836d0172 0x1d4015801f0536))) (q (q (w 0x52624f84ec8057 0x27ea14ac7d10815 0x254a14ec9cd1ec2 0x27dc2474f699ed2) (w 0x146471281029f1f 0x31641924f918892 0x13242ed846098b3 0x3a428a8e229f27)) (q (w 0x3e5e32d86f49f2b 0x259a7ccc00d01a1 0x3e7650d8f9b8db2 0x19a7cfc27906e1) (w 0x33d40834067815a 0x132c0ce846719eb 0x994160823a9f43 0x9125e9c05b17a6))))) (q (q (q (q (w 0x4827d1c8350f26 0x3e9606f80410182 0x3e9e5ed8cfb08cd 0x3ea62ee82ef0489) (w 0x1c8a7d5c1db0471 0x101420683b70342 0x114e01f84529f5b 0x1fe222ac03f08a9)) (q (w 0x27bc24747f9807e 0x3ec649c848e9f5f 0x366a6bbcd771b29 0x196c6ce4d958cae) (w 0x367632e8ef09b37 0x333a67ecd9b19f9 0x197c21c4ccf86fa 0x3bc61a38f088873))) (q (q (w 0x3802657c305195d 0x186458d4e01807e 0x3ac61fa8eb09637 0x3a8274ac5d11d29) (w 0x1c56c42dd85ba 0x3a862ff8f1495b3 0x1c5a440c8811229 0x12dc68147178852)) (q (w 0x1f2e3f587ca922b 0x37ca3f5caf91979 0xd452c4cbd8066 0x340e25b8eb894b3) (w 0x3a7a679c4b319e5 0xe947454df38972 0x343e25b8d0e9d17 0x3e8274fc5191ea1)))) (q (q (q (w 0x9c5464eb98a3e 0x2a362b48e62804f 0x3c8a684c5f51a11 0x178c7d34e639e4a) (w 0x2b766bc8adc9e2b 0x19ce339848b0cf1 0x9a33cc04b1d71 0xbc468440278886)) (q (w 0xd2c02f811a9a13 0x3ae631783729af3 0x3c8e33386551b45 0xcaa6b2c2111ac9) (w 0x3322792c10715be 0x7ec6384cc98bde 0x39c673885ba98e3 0x1c427a8c21b0bae))) (q (q (w 0xd0419b4fa18766 0x197c3288da29f4f 0x7c40f1871e9f67 0x3ede2938dfe9f6b) (w 0xfe27dccccf1a29 0x5ec19a81dd0592 0x15a42888ec89f77 0x29d27dec54b0332)) (q (w 0xf044bc47d78fae 0x194c6964fbf9436 0x3f0e37a8eef1f83 0xdaa7e0c6631f81) (w 0x9cc1514fc58c5e 0x3f2636b894a9f8f 0x25fa7e5c6d71301 0xd3c58d4fcd8d9e))))))))) (q (q (q (q (q (q (q (q (w 0x1240834fcf987e 0xaec381419d833a 0x1e41564fd18e0e 0x3f4e369894a855b) (w 0x26027e6cfcd1301 0x3f5e7e18fd59f92 0x3f6636584a30d89 0x2e3a7edc6d312fd)) (q (w 0xf741b54fdd9952 0x2f9c5a28d009fbf 0x19a46964b458be6 0xc7a7f0cd550df6) (w 0x156469647ab8f56 0x3f961e583249fc7 0x3f9e4928f611255 0x1bda7f4c04d1891))) (q (q (w 0x11427f5c6f50956 0xf045794fed8a6e 0x32c0c88b949fdf 0x3fce36b895a9fe3) (w 0x1b5c4634ff5941e 0x28542f789d09fef 0x17a42fa89cc9ff3 0x1b6450c4ff99ff2)) (q (w 0x3cc47fec9651ff7 0x243436b89289fff 0x24942e88922a003 0x17a450e50039242) (w 0x177450a50058bae 0x400e80190051426 0x25da802c6d51251 0x1f844af4d1f9a3e)))) (q (q (q (w 0x3f9c491500792c2 0x3f9e48f8917123a 0x3a3a804c66d091d 0x230c2b4844901d2) (w 0x245c48e890f1246 0x199c3af4e8f923e 0xe7c5cc42a98552 0x26bc7b089a68ebf)) (q (w 0x2e664d189a91336 0x27ea805c6d712bd 0x2882806ca030daa 0xa84319500f9ec2) (w 0x217c1fd8f0305a2 0xf645c9837102ee 0xe7c03d8077091e 0x173203dc275000e))) (q (q (w 0x2732150cbaf08a2 0x1b644ad485f8db2 0x2852809ca072023 0x405e4b090158db2) (w 0x2482804c6592011 0x40663578ff90bce 0x3a428a819f15c1 0x283c36a8a06a037)) (q (w 0x407e36c89faa03b 0x3404486502192b2 0x408e463896112a6 0x335668084c919a9) (w 0x409648f82ef1415 0x2fe2813c4c913ad 0x330a5fcc1ff0cda 0x2bc08e8125065e))))) (q (q (q (q (w 0x5dc3b782c3012e 0x2584177890c865f 0x40ae36b89aca053 0x1b5c7fd502d929e) (w 0x40c636b8960a05f 0x1b644905033944e 0xaaa81bc90d206b 0x115281cc1ff2012)) (q (w 0x40ee24084790c0e 0x11b623685c508a9 0x257a81ec6d7144d 0x4106509903f8db2) (w 0x1ec81c875f1ffd 0x1ee1cf827506d6 0x9d64b086d31449 0x249c3afc6d31219))) (q (q (w 0x249c3678928a073 0x411636c8962a087 0x156c2575047942e 0x4126369895c895f) (w 0x1b4c825c6d112b9 0x413e3698926a09b 0xc92828c0d718d9 0x3a9e753905395d2)) (q (w 0x20ee243883b0c9d 0x1f44422857b0815 0x3a3408783348af7 0x2a3c785410f8466) (w 0x3a363c98248951f 0x415650981f312bd 0x258a82bcefd13a1 0x41664ae890d0bda)))) (q (q (q (w 0x114282dc34d1cb1 0x3dcc04b505d8a62 0x2cfc2284f7382f6 0x2aee0fe8abaa0bf) (w 0xe6c71f83d91ec5 0x38fe4f98007069a 0x29927b1c6d912c9 0x38fc4d682e9070e)) (q (w 0xecc108822b1302 0x129c33b8fc51bea 0x7f430a85a50b52 0x251c3578f631432) (w 0x38fe4b289f300f6 0x8441158ac91301 0x16a425386771bea 0x28640fe86150b4a))) (q (q (w 0x251c17486af0db2 0x185464e85a49ec7 0xecc532506183fa 0x2604108837520c2) (w 0x26b40fe8df50456 0x16a425386770736 0x1abc0fe86150b4a 0x3d8c517894705d2)) (q (w 0x259471f839b135a 0x2e347fe89f300f6 0x12fc38689f68cef 0xa7450349f78982) (w 0x3da44ad429d9426 0xb443554a658db2 0x38fe1c38af28d57 0x255a7b1c6d91349)))))) (q (q (q (q (q (w 0x1eda830c9ef0da6 0x418e5f2835f0f4a 0x419626084bd0b85 0x255a833c6d912ad) (w 0x7ac14750698dae 0x41a44f9506b85c2 0x41be0748eb6a0db 0x1234836906714ad)) (q (w 0x41c61d98b8ea0db 0x267a839c0631655 0xe8c09a50759f6e 0x41de049836b06e6) (w 0x41e617083870809 0x271a6eecddd0a09 0x14bc29588d51dfa 0x41f60e08af8a0f7))) (q (q (w 0x173283fc5510b15 0xe7437a50818422 0xab610082aca107 0x3b7a842c1a10e51) (w 0xe246c0508785c2 0x42261da8d829b03 0xc7a5fdc34517f5 0x84032508b83d6)) (q (w 0x418430686c2a11b 0x41b44f584bb0982 0x296e1088a5a93d7 0x278a7a8c4491ea1) (w 0x255c4f5906d8db2 0x419e83389e293d7 0x277a83ec53520f9 0x23e45bf88710af6)))) (q (q (q (w 0xdd41c489f30f72 0x389c34186d717ca 0xbbc24684890bba 0x41b22bdc3c113d6) (w 0x423e4f390650bf6 0x41922bdc9f70af6 0x380c35c50918bf6 0x42561d08b10a127)) (q (w 0x92c4f181eb1272 0x425e4f582ef18a2 0x13446a8e45138d 0x19248354e458092) (w 0x19ac8365099870e 0x1c2836c3a10dea 0x7ac14690991fe2 0x10c8368939070e))) (q (q (w 0x1e7c3c990971c8a 0xbbc44e84b1109a 0xf141e189eb0bba 0xcd41a488d504ce) (w 0x1b5c4f990771f56 0x25411e908f0b5e 0x25cc1d983bb1122 0x7ac7f840718af6)) (q (w 0xe841d1893911f2 0x1acc31a86f506ea 0xcd41a488d500e2 0x1b5c4f990771f56) (w 0x12241d983bb1122 0xbbc11e8095091a 0x17742d7857b12e6 0x1c64f5908f0d06))))) (q (q (q (q (w 0x3454258d06d1121 0x38fc49c8a8f13e6 0x15ee4f582ef0d06 0x24e42bd83770961) (w 0x1c454789f31c7e 0x27ac177908f0d06 0x12c683a807193ee 0x41c0c0852715f1)) (q (w 0x41f446a8519009e 0x2caa2bdc071133e 0x4044f180410c26 0x6ec47c80cb0db2) (w 0x271c29885930302 0x3a43de87690af6 0x235425889731872 0x12ec25f848920fa))) (q (q (w 0x276c038899f091a 0x391c5db89e68913 0x27ac61c87b910e2 0x1c47b3899e891b) (w 0x277c4fb848d12e6 0x423a246c9db0912 0x27ac24689c71ec2 0x12244ef89db13ee)) (q (w 0x1c4615899e8913 0x8da244c48911aa 0x29dc4f5448d83b6 0x123470644b181d2) (w 0x276c25889e70b9a 0x37fc4b983cb1122 0x12f404a80930982 0x27dc038899f047a)))) (q (q (q (w 0x91a04ac4890766 0xcda258c32915d2 0x3ec04980f781ee 0x267c1a184890766) (w 0x4204258409380e2 0x181c4f18ff903e6 0x41ec4f3909120ca 0x12f426089db01d2)) (q (w 0x12264b989eb0d5e 0x1224027852b138d 0x2352049c0950126 0x1c44cf80931856) (w 0x24e0eb8d3080e3 0x290a038c07112ad 0x3a1c7444095905a 0x67c17785f5009e))) (q (q (w 0x2f945318f0a8913 0x1c436989ee8963 0x86c65c407192ae 0x20b652c83288af7) (w 0x170a038c0711235 0x41ca44ec9e70c12 0xcd248dc52f0c3a 0x1c9c3f14939867e)) (q (w 0x255e1ce836c8fc7 0x10324f1c4cf1b0d 0x1ae24f3c1a105e6 0xe1c518409f813e) (w 0x28c62248f9293df 0x36aa531c19910b9 0xe8437d4a7781d2 0x2be60748e34951f))))))) (q (q (q (q (q (q (w 0x3ab2595cab31bc5 0x419c0388cb9869a 0x3836849840a9b0f 0x1b9a48dc91b00e1) (w 0x3b2c5db4e45868e 0x25cc07483c1020e 0x14ac23f8e450082 0x246c46a819f0a2a)) (q (w 0x12ec7b089c70c3a 0x27dc03889eb097a 0x23564ed8d87133e 0x2d2248dc5691be1) (w 0x235444e49738c12 0x1c603884bd0982 0x1c44ef852720fd 0x41a44f984bb097e))) (q (q (w 0xddc2034071a0c2 0x287c30d8a1c8977 0x12fe5668904897b 0x289225dc3bb0975) (w 0x28ac260c9450dfa 0x15742ac88f88dfb 0x241c2ad8da2913b 0x160a4cfc89d11ab)) (q (w 0x212224ac57f092a 0x35dc37a49c781b6 0x24142ae8a2a93b7 0x27ae2958b7c93bf) (w 0x27ce4c0855d11d9 0x35dc4a38661144d 0x361e32b8fb093ef 0xdd41c38d631289)))) (q (q (q (w 0x3a1e21f80089be3 0x3ca765c3751599 0x1db605e81310eda 0x2502785c6190dd1) (w 0xf42e44f6783d6 0x41961ba86f6a0c3 0x2dba833c00301b9 0x2dc1315069868e)) (q (w 0x15647d7506d8162 0x41d61d08944a0e7 0x23a25f1cea117c5 0x41de2ae889d04f2) (w 0x2dfc47c865b11d1 0x123a5bfcfeb0dea 0x3274247507b80e2 0xe2c478448f80e2))) (q (q (w 0x14021cbc397120e 0x24ca83ec0db0886 0xe565b089ad072a 0x113a09bc137029d) (w 0x1c4522444f8fc6 0x25e03880968fc7 0x2d7a1ecc07107b1 0x1c45404a4580e2)) (q (w 0x29fe0388a7e9503 0x2eea543c071150d 0x1c417d4b5f80e2 0x2da60388b6885f7) (w 0x2e4a5b6c07116d9 0x1c46414b9380e2 0x1dbe038876e9777 0x1072641c0711915))))) (q (q (q (q (w 0x1c417c441d80e2 0xbfe03882fe85f3 0x35325e2c0711789 0x1c47754c8b80e2) (w 0x3a2e0388e8a9a9b 0xcea594c0711651 0x1c43a9433b80e2 0x1ee038807a8ea7)) (q (w 0xaa2197c071065d 0x1c480442a980e2 0x2e5e0388b969dd7 0x3dca642c0711909) (w 0x110483d407180e2 0x161429d856e9ee7 0x41fe77585a4a013 0x4206280859d0de5))) (q (q (w 0x3a22847c5410b01 0x325448550918ac6 0xeac56650939912 0x36c66d88a4aa12f) (w 0x41ea84cc1f31315 0x4276379909b8ab2 0x101a84fc4fd0b45 0x92239ec19f0e7a)) (q (w 0x14644fe4cd399a6 0xd0c4bb50a1939e 0x19a46a350a39346 0x429e1d58b10a14b) (w 0x8da854c2e91dbd 0x59408350ab83ae 0x42b632d8d6682cb 0x322a3f8c7f11671)))) (q (q (q (w 0x1f8c3f54c8b9d16 0x42be34e80969d17 0x42c62fe8a951605 0x2d0a859c65b1f5d) (w 0x135c36150b58be6 0x277c6f844d78cc6 0x27426f8c6ed0712 0x244285bc5f70be6)) (q (w 0x36c280491186ee 0x77c2d550b9887a 0x42f621e8500a177 0x42d285fc0df020d) (w 0x2a5452550b585de 0x1a6430186c2a183 0x89e3c28226a187 0x41f2862cfeb1f5d))) (q (q (w 0x19a4379507d8ab6 0x41ea864c559218f 0x17b44e650cb8d2e 0x19bc83d50cd8bee) (w 0x434632b907aa19f 0x431a869d0c91496 0x14945bd50c78aaa 0x15647c750d58a9e)) (q (w 0x43667b985a8a1af 0x41ea86dc22f012d 0x437e32b90dd8cd2 0x196c83d50e19606) (w 0x43965cb86faa1c7 0xa8a873c3ed0679 0x16aa1b2c36504ce 0x58c3b650e98cae)))))) (q (q (q (q (q (w 0x26141c088f082c7 0x43ae2af8d2c8edb 0x265a57fc37715fd 0xddc47750ed86ee) (w 0x26b23b6c76d0712 0xe2c4c248efa1da 0x1732477c8ef1b6e 0x1fe42e249858d3e)) (q (w 0x157c37d4db78b9a 0x328c83d90ed8cde 0x2d9e5b388cca1df 0x43c67f590e30de9) (w 0xeac4488d7d1289 0x3fb42e450f38746 0x187422950f59de2 0xd1477b44538c12))) (q (q (w 0x43de1778e4a9def 0x49287cc1b10249 0x2b1420650fb80ae 0x43fe2938af0a1fb) (w 0x43d6118860921e9 0x2da25aec22b16b9 0x1722880cf4b1776 0x32d435b51038466)) (q (w 0x441633585aa996b 0x3674228846b2185 0x1b12235cee30cba 0x441e36190c3816e) (w 0x2c5a762c55d1d89 0xf6e657830507b6 0xce2880c3452201 0x13ec0925109868a)))) (q (q (q (w 0x443617f8604a217 0x1722887cfeb20f5 0x438c49e51118bf6 0x9146b290f6a227) (w 0xbbc2fa872d0efa 0x44561d086f49acb 0x101288bc2790fd9 0x3eba88cc3bd05be)) (q (w 0x25a88dc65f0ca2 0x16aa88ec1bd0356 0x4486222911f840e 0x448e58b82330669) (w 0x4496118833b04c5 0x1be324806f0525 0x2faa19dc2310675 0x130c2304beb8bee))) (q (q (w 0x44a62ae8e74a24f 0x24bc875839311d9 0x2c4437a86f70cae 0x2f5488050eb86ea) (w 0x44b62ad8d34a257 0x28aa69ec2e11a79 0x44be4b186d7159a 0xbbc65190730df9)) (q (w 0x28ac203840d0766 0x150437e5131928a 0x1f54412857f1d12 0x17e451246fda262) (w 0x285c4128e891a86 0x103436c87cd0faa 0x6641c4856905c2 0x44d64358d36a267))))) (q (q (q (q (w 0x44e61dd91379b06 0x44cc37e913b9122 0x66429689d30dae 0x143c89789050712) (w 0x15a44b189ab124e 0x44be5068a2d1402 0xe8c89ec6d71455 0x2954879913ca27f)) (q (w 0x44fc4488d3710ee 0x44ea89fca0112c6 0x274c89989450742 0x241436b852d1456) (w 0x249c500912f227e 0x258c50689ab145a 0x354424512f8a1e 0x44be297912ea277))) (q (q (w 0x3c461188fed1e21 0x3df47f6c6d9142d 0x3c444b1852d08a2 0x2622788d12f0462) (w 0x26266ca8d391b42 0x2592488c9111219 0x2c4a897cde711de 0xde44964aff95fe)) (q (w 0x24a289fcb71129a 0x24b28a0c90d0716 0x2d865b08965071e 0x450e32986af19f9) (w 0x3c426d6c6531b59 0x198c69a51458da6 0x2acc69b51478ca6 0x24ec69b8930a293)))) (q (q (q (w 0x297652e86dc9263 0x253449685f71afa 0x1b4c4b3890d12a6 0x143c56683ab0746) (w 0x1b3c4b2514b9e22 0x452c7889145229b 0x280c69b8996a297 0x4536369914c932f)) (q (w 0x25328a7c4f10ded 0x24b420383a10776 0x384c42d82e114aa 0x23ac2fb81990dba) (w 0x45144b3890d12a6 0x3c44287914f06ea 0x452e788914d2296 0x20042158f571369))) (q (q (w 0x113625a844c8857 0x452a8a7c3c51c11 0xe846b1514b8a5a 0x6140ca8722a2a3) (w 0xbb61768d3a830b 0x452c8a9c6d312b5 0x65c7ad514b9e22 0x3d6e369894e832f)) (q (w 0x412a8a5cf112296 0x14b48aac4511efa 0x456606a8b12a2af 0x452c118914522ad) (w 0x32bc4134f119e22 0x23a46388f4b00e2 0x8c41c483870eda 0x4ec1b04071868a)))))))) (q (q (q (q (q (q (q (w 0xb840cc88e898e3 0x10328a2c405080e 0x14b44ea514b85c2 0x143c36e86cf0bee) (w 0x456e8388336a2af 0x8e28aec2d11b6d 0x457e19e836b058e 0x4de09b8177029d)) (q (w 0x41e48b0c38911d1 0x24b41c688eaa2c7 0x25328a2d14522c6 0x360c20391638eda) (w 0x76c1b54d838332 0x32042835165867a 0x41ae1c3906a9903 0x25328b3c65320f5))) (q (q (w 0x2e3449886d31afa 0x216c52a88511566 0x321c36e90970ebe 0x24c6788850f0a5a) (w 0x45a60cc83892295 0x45ae01980370a15 0x30661c682e11831 0x23d28b6c6d312b1)) (q (w 0x12543fd516f8892 0x6643448c6f0e52 0x23ac6e68449032e 0x25444aa895f12a6) (w 0x3f741e283c30da6 0x20948b6856922d6 0x1b7442888591002 0x3c44287852d190e)))) (q (q (q (w 0x45948af47299262 0x454c3948c468ff7 0x27412547299eb6 0x1ca6394914c9263) (w 0x3fb28afc2790c65 0x45c629791659be2 0xcd47d5c2c71f55 0x14bc500517386d6)) (q (w 0x43cc06b8152a2eb 0x14bc09c86ed13be 0x12ec1b08181024e 0x34dc43b8a550f8e) (w 0x45d45c688910776 0x24128b8c72922e2 0xe8437e51778a5e 0x103237ec6ed128a))) (q (q (w 0xe240cc82e11bba 0x21ac25d4ddd8ad2 0x377437e88911a6e 0x274c50085690892) (w 0x664296850f143e 0x45c48bb852f0712 0x249a6eec7291e22 0x37763948ddd0a5e)) (q (w 0x1ca46ee852f1459 0x45c6297913c9bbb 0x349619c8d25066d 0x37763948ddd22e1) (w 0x1ca46ee852f12c5 0x45c65ec8a0a9bbb 0x28328bcc3ab1645 0x37763948ddd0a5e))))) (q (q (q (q (w 0x1ca46ee852f1355 0x37763678a028e53 0xcca8bdcd1b1a6d 0x46a86dcca721b6) (w 0x45ea8bec05f0362 0x254c4a689590892 0x3d5e4008f56a2f7 0x125477c819715b5)) (q (w 0x20040cc83c5103a 0x1a2434688eb0e0e 0x37345c68d1b0a0a 0x177c4ac917b0892) (w 0x25444aa895f12a6 0x3c4428786d31112 0x45fc2b4916ca2ff 0x198c8b3517f8a5a))) (q (q (w 0x460e1a28336a303 0x378a8bfd17f2299 0x12541e18adb0d12 0x101c8a78ef9032e) (w 0x20244008a55103a 0x112428281990ad2 0x15a42248d1b0ad2 0x346c1a2915aa30b)) (q (w 0x143c68dc5690892 0x287c29689d30e52 0x3a8a394d1751e22 0x378c3838f3b0d12) (w 0x66477c8197092a 0x2a5c4388801103a 0x3a8e22485690a16 0x241477ccb8d2279)))) (q (q (q (w 0x21c469b88911d46 0x1ca406f850b152e 0x274c8ba84490ad2 0x26fc45a8a1f0a5a) (w 0x143c8bf896313da 0x69404b47299e22 0x3548be811b1e23 0x3d6c4d540d580b6)) (q (w 0x2862394c72922b7 0x209442c517f8da2 0x46263698a0ca30f 0x2832788d17d1e21) (w 0x1ca63949153a2a6 0x27fa8c5c22f04b5 0x2852532c9fb14ca 0xe2447d429d853a))) (q (q (w 0x3da44b0518d92b2 0x1ca62978728a31f 0x96c17b8305012d 0x1b4c516519183f6) (w 0x1ca44b387292327 0xe1c8a547298a5e 0x465e2618584a32b 0x3f728ccc3a10ff5)) (q (w 0x16bc8b691990766 0x15a42898506a333 0x6641c6914aa337 0x466452a88eb125a) (w 0x144c36e885b171a 0x1b4c48685e112b2 0x320436e5199a29a 0x37c4ac85690a26)))))) (q (q (q (q (q (w 0x1b4c48685e12332 0x32a665486dc9903 0x25648ccc5131a6e 0x1b4c486894d0bc2) (w 0x41d48984c819902 0x2c0a83ac6ed232a 0x14448c251318c1e 0x197489889d3230b)) (q (w 0x1b646ae8a17144a 0x66483a87cd1566 0x27b48b28b8d120a 0x258c49388b5137e) (w 0x44f46408a010ad2 0x258a8b2cc8112c6 0x366c37d519d8dae 0x368487984c0a33f))) (q (q (w 0x34dc43b8a551afa 0x1bb448289df1402 0x2acc69b8a008983 0x4e46c191a18f9a) (w 0x22441dd89630982 0x249c8b28963227a 0x1b4c4d54c819902 0x3206640915aa2cb)) (q (w 0x25328d1c3872115 0x144c8b651a5a332 0x10ec32e8c78a34f 0x10ec307847698f3) (w 0x46768ce8a2aa353 0x24c21bdc37b22c5 0x28e456d42e385c6 0x2e448984931892a)))) (q (q (q (w 0x10325c8c9a9134a 0x36fc0c2840705da 0x3206640915285db 0x2f3e5e78b8d2299) (w 0x10e46dfc65120f5 0x254a8b1d1310873 0x41642f98d971606 0x1b4c8a685cf0bee)) (q (w 0x45b428986dd0da2 0x24b41d0919ea0b3 0x1b4c832914b216a 0x15a4289857f0a82) (w 0x2954412914d22da 0x467e0cc885b10b2 0x46ae2f98d971605 0x2f3e5e7919f20b1))) (q (q (w 0x41664a68d3712b1 0x21445598bcf0da6 0x29544c485a2a33f 0x257443b843b0bfa) (w 0x1b444af905912a6 0x32048a68beb0da6 0x43824c4d19f179e 0x26243af4bcf8bfa)) (q (w 0x262633d87088ebf 0x41e2870c6d312bd 0x467e1c381eb161a 0x3be444884c12279) (w 0x1bf2260c9630272 0x42c44e985112266 0x6642b486d9142e 0x1bf650089630712))))) (q (q (q (q (w 0x1bf444891a10975 0x24140cc86d71456 0x287c49389630982 0x13068ad8c810ebe) (w 0x454a21cc4391605 0x3d844a144c18982 0x345237ec93b126e 0x3d8447a475f85de)) (q (w 0x24b2640c9011206 0x112470d4ef98742 0x259270dc3090a22 0xd2437251339e62) (w 0x130639484c12343 0x46b622485110a09 0x281a62dcc5b0b79 0x1bf44a051af8db2))) (q (q (w 0x46c68c7895e8dfb 0x3dca8d9c55d2101 0x157476286f30cae 0x412450b51b58e52) (w 0x28028dad1b5236f 0x37c68d51b9a2da 0x274c4828f8d1d46 0x27b44df88b5143e)) (q (w 0xf144984d1b8da6 0x1a3440e8707032e 0x6646e68e5f0d12 0x28dc2ef84491cde) (w 0x25544af895311d6 0x15a44b1888912a2 0x24c626091b91a36 0x185c5ae8e8708f9)))) (q (q (q (w 0x46dc0318345146f 0x1ca48da893108aa 0x24c626083451e96 0x1b6468dc6d112c5) (w 0x36458b49319262 0x22dc51b8a169d0f 0x10ec30b847c946f 0x43e28dac0631d47)) (q (w 0xcd4168809700be 0xd1406b8db702f6 0x24c41a28f4b0462 0x412a87cc7290982) (w 0x45543058b4b1d42 0x457404b51558462 0xcd48aa915d80be 0x1b4c118834502f6))) (q (q (w 0x455626083451e96 0x8c42ff8ea11695 0x182c74489d29697 0x8c48868263144a) (w 0xecc20482d322ba 0x8c488480f5068a 0x2aa43e6881d066a 0x8c488480df068a)) (q (w 0x3fb2554ca010ad2 0x2aa428889d32162 0x280448280710332 0xd147a5915512c6) (w 0x456c87c84c11262 0x1c48ce914d00e3 0x24c65cb911480e3 0xa72038c07122a5))))))) (q (q (q (q (q (q (w 0x2b0c5b7861b0db2 0x13041a2807115de 0x186c8d84aa98e52 0x2aa41a28ac316de) (w 0x46ba554c0710982 0x256c1a290f995de 0x13040388ef11552 0x72409140718e52)) (q (w 0x130653485b88393 0x1ae2394c77710ad 0x1c48c94aa98b6a 0x14246328f929de3) (w 0x443636c8a1a98cb 0x1c44b38a6d1de1 0x28ec3128d0280e3 0x392c35d82dd1d12))) (q (q (w 0x1f0c3be88251fd2 0x10343e887d30faa 0x14440cc82ef0992 0x37146814ef18892) (w 0x457636a8a2ea2ab 0x44328dbd19312cd 0xeec4b451bb95de 0x8442e349698782)) (q (w 0x170c0eb8dde8b8f 0x45e449e4ddf8b92 0x287c2f189d2a37b 0x5c41fd4c87990e) (w 0xcc48d8be0a37f 0x47063698fec97c3 0x46e268dcd1b12b9 0x44d487951c38a5e)))) (q (q (q (w 0x4662879c3a31122 0x1b4c4a9894d0bee 0x1bdc1d191c321e6 0x40e4297852d0aba) (w 0x453489e50398a5e 0x258a89ec52f21e7 0x14bc89e91c3a29a 0x37766ee8a00a27b)) (q (w 0x455e1e08fdd22ad 0x14bc8ad90392279 0x40e42979152a073 0xcc01a832aa073) (w 0x6360c69084a27b 0x42168a28b232051 0x23d41e08fdd17d5 0x23b48bb88e711f6))) (q (q (w 0x471e7e9897ea38b 0x29548e4d065080d 0x2e3c76488770a82 0x6648dc91cb8ad2) (w 0x3f7436e51b98782 0xbbc7298e889fbb 0x471c28791b89ca7 0x14bc2969039238a)) (q (w 0x3ef451551b980e2 0x46e46ee915713a6 0x14bc8e291c70782 0x377603890390a5a) (w 0x247482183c12395 0x47140cc8ddd121e 0x14b481c850f00e2 0x86c1844ddd8a5e))))) (q (q (q (q (w 0x14bc6ee915a9f7b 0x14a6eec52f22a6 0xb9c20550399afe 0x86c7f251538342) (w 0x1ee44388708a2af 0x2fb483d51b98d06 0x358c2af8079040e 0x46e45f251c58746)) (q (w 0x2f865f088a2a373 0x46e2384ca990e11 0x194c69a4a998782 0x471e77791b98dea) (w 0x25828e5c3ab1259 0x24fa8e6c95f199a 0x25828e7ca151646 0x47468e5892d1646))) (q (q (w 0x1c1a8e9caf112bd 0x102a54dcfe51536 0x34fe17786831a7e 0x17128eac1770269) (w 0x476633d91d78bf6 0x130248dc91b064d 0x195c69151db8d06 0x47762fd8ddf1a3a)) (q (w 0x25140cc90971209 0x21dc52a9079080e 0x1b4c6f88a01171e 0x47040388fdb0782) (w 0x252a827d0f3209e 0x46aa8efd04f00e2 0x2fac36e89530b9e 0x144c5c78871155e)))) (q (q (q (w 0x46ae36883c112b2 0x85c22682411ce5 0x28f42828beb0dba 0x1e8c557832517ca) (w 0x21d44388a550f7e 0x15a42898b8f10ee 0x46ac4fd88ab0483 0x477c1e0904f0da2)) (q (w 0x413c486904f12c6 0x22e41208a029ce7 0x9067e683c10d9e 0x3f360cc8391080d) (w 0x39cc821824112c5 0x2c0a120c071209e 0xe848424e738c26 0x23ac0cc91450816))) (q (q (w 0x347a6c1c8eb1b06 0x41e4821c7cd1566 0x42168218d80a09f 0x24bc842909711d9) (w 0x129c33a504fa09e 0x1bec7e18fe11f8a 0x3b142ae90970746 0xe84591897c9f87)) (q (w 0x4654206892f05de 0x25e463c897c9fc3 0x46144b786d91aba 0x15a44b8896d111a) (w 0x3f843e68ab312ea 0x3f864b481990712 0x421628080c11729 0x25ec36c8af112f1)))))) (q (q (q (q (q (w 0x25a47e188ed1fc2 0x3774038904f0766 0x355449f4fc38482 0x4c0684fe19f62) (w 0x2e3c14980bb136a 0x2984559879b1bfa 0x1f343e780350426 0x41e41c3919f1592)) (q (w 0x1b647f082e103d6 0x1bec31a84a7212e 0x4e4762855d0746 0xdc2009c3c101f6) (w 0x23e2068c36b23aa 0x41dc13c86fb0cde 0x1bea068c3a101a2 0x27ea7f0d09b219e))) (q (q (w 0x1c1410889fd23b2 0x2acc73e8be5171e 0x413e36c83c114c2 0x41e48a28d8101a1) (w 0xf04009904f0f9a 0x36846bb86f28027 0x1b6482787cd20f2 0x41de44883c10aba)) (q (w 0x333454d821b1201 0x368447d89030ad2 0x41dc82787cd1b02 0x3f0c1e080131122) (w 0xa82009c2411bba 0x5dc1fd82cd1a0e 0x257c7e2862f06e2 0x2ebc2538a990cea)))) (q (q (q (w 0x471c37d89611a72 0x3b142ae83a3212e 0x2a846c141779296 0x252c2b483c102ee) (w 0x363c894417792b2 0x21dc52a8d7d125a 0x23aa150c89120b2 0x25a41508959226e)) (q (w 0x1c400981771122 0x40d2009c2411bba 0x1bec2538d671aaa 0x5de2ae8ec50746) (w 0xeac03fc4a900fd 0x54401080a70543 0x37c093811d02a6 0x12ec6fe83610302))) (q (q (w 0x21dc52a87bf0f8e 0x5dc44889111a6e 0xf0406b8ec50aba 0x2a846c04021921e) (w 0xf0401088e702ef 0x377448e890d121e 0x251a009c0710026 0xb3683c80218dae)) (q (w 0xcbc52386591ff9 0x41ec13c836b06e2 0x35c004907d00f2 0xb3445d807b073e) (w 0x4c42428270859b 0xd8405d87710f2e 0x1d140428dfd06be 0x1ecc3df87c7063e))))) (q (q (q (q (w 0x21dc109823f0342 0x35c425d8405229e 0x224447789971536 0x27c450182cd0ad2) (w 0x4e483c86d71172 0x8fe82787cc8263 0x37740388fcb0262 0x41ea098c0130482)) (q (w 0x241b5907d04f2 0x3f2a166c07b073e 0x4c03881310782 0xcbe36b89068263) (w 0x3f2c120823f1b02 0xf0403880130262 0x4c600980711f96 0x1efc7988be523a5))) (q (q (w 0x25944ac8b8f10ee 0x4c4038894b0782 0x4c66ee82410026 0x400211fc6d71219) (w 0x456c009c1310026 0x9065c8899a8263 0x42921b8cacf1351 0x47745cc44858cae)) (q (w 0xdc43578c0508a2 0x144477a43719342 0xdc47b144a98ad2 0x4c09880711bba) (w 0x4c8158013129e 0xdc63d191ac8263 0x4c44a7477190ea 0x2b3c50540138026)))) (q (q (q (w 0x265e1e08dc88263 0xc7a523c0132311 0xd84095813b1f6a 0xe244c68c5905da) (w 0x45e433288fd222a 0x1e943e69079127a 0x282c3db8a610f4e 0x277410d8dc917ca)) (q (w 0x4ee1e088a7136e 0x84433d91d7140d 0xf045648e3f0db2 0x4774581845085db) (w 0x24f48d7866b0bf6 0x268c666902505da 0x377409d8a0912ee 0x268c48f807112ee))) (q (q (w 0x283a09dca470026 0x4c09d82ed8dae 0x101a009c01312b6 0x3f1a09dc199071a) (w 0x8b42e448a785ee 0x291e32b85a4845b 0x179c32184c919a1 0x2dc793906c9533)) (q (w 0x1b9a5c8c4ef0116 0x1c47ed445388a6 0x1b4c4ef86f6975f 0x334637683750712) (w 0x892683c3c102ed 0x11241af878504d6 0x141444882af010a 0xe8c20291531cfa)))))))))) (q (q (q (q (q (q (q (w 0x1efc3e387a3128a 0x21d485386f714aa 0x1b645c78a1710ee 0x3b4683917713be) (w 0x45d44e985691236 0x2f8466886d313da 0x4c11e850f0a5a 0x2165d783c10dda)) (q (w 0x54402d805f00fd 0xd840c08127023a 0x21dc52a87c7080e 0x1bdc1d188911a6e) (w 0x277c06b8ec5212e 0x37c0bb86ed120a 0x4c3698a011236 0x33440428baf0782))) (q (q (w 0x3b1421d8fec80ff 0x14444e98177120a 0x21403f86d31402 0x2e4203fcbaf0782) (w 0x1874622847f086e 0x2161a8852f00c6 0x25f44ba8f6112dd 0x4632157c97b02ef)) (q (w 0xe1c37e90971902 0x2bbc5324b918712 0xd44375897313fa 0xd7c4484a658a5e) (w 0x1f34133827b0f82 0x101c114825903ba 0x6047888ac30012 0x2d9408f803900b6)))) (q (q (q (w 0x8a61a8852f01ae 0x54c0a8805b0541 0x3e404481a502de 0x3b142ae82291986) (w 0x5461a8852f01ae 0x1bac4b98c8114c9 0x27fa0d2c52f06a2 0x2acc37589fd0fc2)) (q (w 0x2e3c1e08d810f9a 0x6946c087cd1566 0xabc1e08b9102a2 0x25cc3758453010a) (w 0x1c403f852f06a2 0x2a84203407f8026 0x3df44ae41518782 0x2a6c4af85eb0422))) (q (q (w 0xe8c4a6917b2332 0x15a41e08451238e 0x46920d2c95312c6 0x258456685f10746) (w 0x25644b18953034a 0x14b4038850f1296 0x1fc475801300fe 0xf0479690648453)) (q (w 0x252c4ac81990ad2 0x8a403f80710a1e 0x2564114819902a2 0x8a603f80711296) (w 0x156469a865b2229 0xdec1c6892d20ca 0x9661ba8acd11d6 0x25744b0843b0349))))) (q (q (q (q (w 0x21dc52a86d11466 0xe8c289894d20b2 0x425c5668959125a 0x258c00982291d8a) (w 0x69603f80711296 0x23ac0cc815112b1 0x1fc12c894b034a 0x320447d415180e2)) (q (w 0x114c04291b0834b 0x14bc1a889730dd6 0x4c038807f02a2 0x54687991c280ff) (w 0x1fe0098c2900fe 0x4592114c5ff0b51 0x2145cc425980fe 0xd444b986eb08a6))) (q (q (w 0x1c44d082590a5e 0x1fc4a7807f0026 0x18541a88bd280ff 0x9662d78454810b) (w 0x43e2150c07f2311 0x4c150852f06a2 0x2bd473e401380fe 0xa861e08a611566)) (q (w 0x212229ccad06bd 0x4c4ad4085800a 0x1fe8c9801380fe 0x3ea22f5c04d14b1) (w 0x182411649738436 0xc945548460845b 0x1f4c53087c30efa 0x28ce20287cd0fa2)))) (q (q (q (w 0x2424532d0971291 0x2a864d78389070e 0x288c4cc83b51465 0x17d428891dd0746) (w 0x275c2288d550992 0x1abc4c1843b1ee6 0x10b42ae892b05de 0x28ce2978ec5140a)) (q (w 0x17ec6b28c0513ad 0x1f4c3c689731446 0x24240cc840d0fa2 0x7ac36c8a1b1466) (w 0x24ac177852f1306 0x288c2fd8d649467 0x3bc45024aa992e6 0x2aa40ef8d231446))) (q (q (w 0x1f4c4e188bd0bea 0x66420687d10f1a 0x39cc4eb48bd85de 0x1b6450d866b117a) (w 0x28cc4a48a651212 0x24ac5508983135e 0x28a4567910c917b 0x46ea45ec52f117a)) (q (w 0x1fc29788bd06a2 0x259c03880131422 0xd4457740718026 0x4c0388c5280ff) (w 0x4e009896700e3 0x1d1245ec5670e0d 0x1c1c382856d0d16 0x22f42a688110e42)))))) (q (q (q (q (q (w 0x1ec8e288468d17 0x270e33786fa917b 0x250c7778ee71f61 0x18747224a33a1de) (w 0x196c13c82a49543 0x2b368de88fc9553 0x2acc24a868b0afd 0x1a2e3ea88250f9a)) (q (w 0x291a48dc0e91235 0x1cec3ff4a478c2a 0x1ffe33486fa8e77 0x29ba15bc2b70b71) (w 0x19ac2d34a6f8c36 0xb8466445a78c2a 0x197430886c695eb 0xa563b582949723))) (q (q (w 0x1b223ffc55f0ffd 0x20946ba4b99a32e 0x2f4e070871c975f 0x2da402f81bf0249) (w 0x176c2db4be1994e 0x329e2248c458d06 0x32b62ef85e3124d 0x1bd2661c2e91c91)) (q (w 0x15543794cd196b2 0x1b3432986ac9acb 0xbbc6894d718d96 0x360e36a8a149a27) (w 0xc401a8c5b0491 0x13c60f4dc9806e 0x9cc18c4c1f8092 0x92c10c8c1e8633)))) (q (q (q (w 0x307e2ee82ef1f52 0x1dac3c68d4b0201 0x66c6da80490fa2 0x352e02782488203) (w 0x36162fd8d851a45 0x1ec0ac80791625 0xd7c0e982249b6b 0x348c68b85c483a7)) (q (w 0x345e77e8958844b 0x2c6e2988e011635 0x37761088fa30b79 0x3632724c5571715) (w 0x24b473ed1151fd6 0x474c4cb89609dcf 0xe347d84eef8a6a 0x1bd47f5865711f2))) (q (q (w 0x3bbe777894a9de3 0xdd41c4838716fd 0x3c467f5916696ff 0x15544e14f278dea) (w 0x240c3af89009f47 0xdd47248ef09f87 0x3ec63348fb09de3 0x1d7c7e3cdcb0dc1)) (q (w 0x389c4bc4fcb92c2 0x236c50a8a131802 0x2584713895e9fb7 0x284c3af8a149ffb) (w 0x44547d190aca09f 0x2ac474a4fa38742 0xba47f84ab18fc2 0x3e8c473890b2126))))) (q (q (q (q (w 0x195c6b34fa39c92 0x2a862988aa0a0ef 0x3b9a83ec351118d 0x199488a4ee79df2) (w 0x19b432c8d34a14b 0x43e631a86b2a14f 0x65617981950819 0x1acc35c849709a1)) (q (w 0x1ff43418ca7226f 0x17cc12451458e7e 0x454e69c86faa29f 0x12328bac05f04b5) (w 0x4174700448d858e 0x3ece32e8fb29c03 0x4062791c6651e45 0x165c4fb501988ae))) (q (q (w 0x41761fe912e93ef 0x35e2643c23d190d 0x3b4c7e74d79837a 0x3e3628e8f8c9da7) (w 0x11321bdc13906f5 0xe84554444d806e 0x3f3e1d590ec9553 0x4642236c46d08a1)) (q (w 0x175c52150ed800e 0x35600180d4a25f 0x43ba8bdc52b1809 0xe247f850ef8746) (w 0x38fe1708e3e9fe3 0x2a6a69ec3871a79 0xe8c5194a9b8796 0x36d61cf8db49467)))) (q (q (q (w 0x4492778d0951de1 0xd145f05125867e 0x29be1018a6e97c3 0xaa5dad13d1769) (w 0x7fc882402b8112 0xdee1fe837aa20b 0x39ba315c63b0c55 0x8140424e6f8a2e)) (q (w 0x122628f8488810b 0x1aca60fc4b3183d 0x23a289ec683173e 0x2d5a8c6c3a30742) (w 0x29846634b578bfe 0x74e0e98fe4a323 0x1c941b080bd01e1 0x35a40e98d590f0a))) (q (q (w 0x36bc20647259752 0x25123c2c1911ba6 0x35664b189271a7a 0x465e1ba83a10f09) (w 0x74c3478787107d 0xd7c38282b90c52 0x29843e08ab31fca 0xdc01a85ba8d1f)) (q (w 0x15a4730857e8f0f 0x3d844684e618892 0x1bca8ccc52b11ae 0x116c35d51a596b2) (w 0x1e343be859b0496 0x1f3c3e887d31056 0x292a22dc64303de 0x1b6446d51ab96b2))))))) (q (q (q (w 0x3eac6768f0ea377 0xcd419b817506e6 0xf0446588c91e96 0x46f637f83b30776) (w 0x237433d85fb0b85 0x11441779199157a 0x235c2b4852b11a2 0x237a55ec52711b2)) (q (w 0x11448de8abd17b2 0x231c8dd823d0a56 0x41868308f0e957b 0x23148ca8d430f99) (w 0x237427886f70742 0x23040cc8389230a 0x233c43c88cb171a 0x350e2b4850f11a6))) (q (q (w 0x35f446f91791189 0x230443b8a551b42 0x238c6a191391a6e 0x234455e86df0dae) (w 0x149c29588d911ae 0x18d47394abd918e 0x437c3794d4391a2 0x46162a891bb22f3)) (q (w 0x350e7258d430d65 0x46f66aa87ff20f5 0x66446091c58746 0x350c4268a55081a) (w 0x1774341875f1196 0x11c785de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(7,217897094172643672122158424069),(9,139653010686105),(16,138550008258604),(19,623994323982972075288208711813),(21,4219248810406530747288944932692101),(40,9740061028098951421956),(41,9740205143287027277828),(42,193140408490553001469529890820),(50,756688309946753156),(51,900812295256481924),(52,900812294652502148),(55,742798178566701107933872422941),(56,1144037463540572213),(61,102815948365981),(63,1121522215793533081),(65,300845505733192607123278528083850012336273),(66,75264118804708954087825541),(73,828762947824410776),(74,13614192579538177155113),(75,95668115996806),(78,12986944728738331500553),(79,111225344864159679268397065),(82,128451320029296518781566984),(95,1950072933779144723),(104,9334894769545576546332),(106,55617007930405251917725829),(119,10256632915856673923090),(120,10256777031044749778962),(121,10256777044239291965458),(123,855785096552366232),(124,12215107735),(128,31572876838360395666906319100676571153),(135,8523251546599267180693),(137,455615133428830169469295992983),(152,9187509996181823291488),(155,57733144700127760042066060),(157,11806353092076256993309),(159,106389051190798418794749973),(160,7010591510957521100953),(164,1080978822957408400),(168,2064632),(173,11807330373195262287903),(176,210015244001311),(177,3320801272524366372887),(178,84628054283725385901481992),(181,130869688240410236721250326),(183,7969822189595405746312),(186,10403119255),(187,72542928694232192385818678),(189,101167352037535),(194,119686534126683053747314694),(197,84628386437721347741392904),(198,123616244075262640916799494),(202,11806425149670160572433),(203,106389051217824415410790417),(206,84628386437713650757320721),(210,72544035579957352780800028),(228,37222765357876624705280241754222755976),(231,10920940892388331905032),(233,427446166400878266673539187374803858604072),(234,15237276342003666550819),(250,89464348029139843910148101),(261,125355869667493),(263,869298094726373530),(273,10846928735012546469922),(274,61149538700571441563366353491154763824),(275,14905428608409210773538),(276,1040457421158686884),(278,1121523314097201315),(283,819750800968704162),(284,1035923583082487970),(285,1035927981531652258),(287,11275313192),(288,9334917254004850884672),(300,1630311),(314,16644964464),(315,1058441031329284259),(320,128654404575399),(322,584378427639960483573290868876),(330,1265547233580154912),(334,72544035706095530641711204),(336,15237582619768038891575),(340,8892177417026584002700),(342,71333560125763489614766213),(343,72544035579971646431961142),(345,1612345848115896367),(347,13208364209916567085103),(350,130870278536229392593797158),(358,7969849226587675009158),(359,17114194087),(366,13577312601638340780073),(369,58492035665299827393081978341587976209),(374,138553498271797),(378,2271823009066154195719340926566406),(380,869292046472691846),(381,1085464828586475654),(383,1085464828318040198),(388,13208332683068834390054),(389,71636418769958504596865160),(395,4868352767089857845237123508388004),(396,594269254196203549972615200912),(407,138548934516764),(413,69822587350213336656715910),(434,6369142134200515191263295030386714),(440,15827770339337037340745),(445,102258943959069),(458,1135012670756855861),(459,1135012669683114037),(490,2555863408085367002833756348465158),(492,869299743993495686),(493,614073876456585538401729577080),(526,58337570702943275355152518),(533,1860056471602659395),(537,1459208065542299652),(538,1459221259950268420),(540,132506722279625),(549,487302628425351562695454515688255405555718),(550,3763460089245669244944),(551,252565762539074205341745987588),(552,1638599),(553,1724912746170376234),(554,1884359),(557,794791661212995920788770365481),(565,1148557009375518949),(566,130855911088294),(573,8560194582591138570249),(578,1139541013222129728),(579,14942340130748496445506),(580,279803768797938281252567457817),(582,100067035119783),(583,140203639013566),(586,12986944728738331992096),(594,16980222149),(596,106390158108042179981795401),(598,472949921420412164803229081740),(599,8707800064226497896588),(600,309519165776071229247465103401),(605,11806488200064876847136),(606,8597218659179732795494),(607,1139547057784029212),(608,1860047126223708198),(616,12396644407632368042000),(617,12396716465226405969936),(619,9335137999664684048585),(628,1080987069898653896),(629,1008921229187940496),(630,1080978823225868432),(631,1080987069898653840),(657,109961364316249),(665,8892344074403931488409),(671,1932095923363209242),(695,12913288357382577635358),(697,15034212510),(698,17047478430),(701,108203546837467422882455593),(723,9335174023511484506281),(739,1071984270166769703),(741,9187550532425552830630),(745,1080990369707925609),(754,83571004678233),(757,12961453738228705761251635348446978052),(770,72846303856306410151551112),(789,15495773987504701005869),(805,1080989263283986477),(825,1135039063399366828),(827,75262532114492191258148977),(828,31435650307131915578294289),(837,29322792865067519280029688223933483922759104987142),(839,8376949636931804735936859004657704),(840,13503584177088541573166),(841,15053110678730052517934),(848,140203504681135),(850,1144046262788374758),(851,1080995317913796782),(852,1144046262788374702),(853,1144046262788341951),(854,1144045712696983726),(885,1121528812863422633),(894,72544035579966148873822252),(896,314470925711887851907893633044),(900,1544804498559189054),(907,22972247214591635689095172),(908,14352044320389790793794),(909,14499438098204019703812),(910,1825580282690812405835944039596036),(911,14647012050793696116740),(912,14794766178158820032578),(913,14610172612439680614406),(914,34896853230242715248507827697782687749719344873496),(915,15089733908562725355524),(916,3088713),(917,13023824702788266934294),(918,3481897),(919,3547417),(920,1860034479021023257),(923,3252489),(924,3285257),(925,2760969),(926,240188780625111997797395562521),(927,14351918195407746891782),(928,14462598659850004201478),(929,129660245848911147956273160),(930,14794640053176776130566),(931,1860000941231734803),(932,1013430876933709857),(933,126940679326662691903455254),(934,128452426897000134244384806),(935,124825649438156246720266278),(936,1878052727834763290),(937,797232802361991302),(938,3219733),(939,3252501),(941,3252503),(943,38387564200831634429665321),(946,84931208228988104170799129),(948,3514649),(949,3449113),(950,864793393506000949),(951,105015240040582),(952,14130669884555758592073),(953,3416349),(954,3547421),(955,3481929),(956,3481959),(958,3481969),(959,10883876259756947587076),(960,3252519),(961,21103786506321093292463018965465268249),(962,792333615151501756252408750105),(963,196819561537543),(966,3449129),(967,2531625),(969,3547433),(973,3416365),(974,3481901),(975,3547437),(976,3514697),(977,3514711),(978,3416379),(979,3416373),(981,1265544484197007380),(982,3449141),(985,3547445),(986,227052842434582),(988,3449143),(991,3547447),(992,3383611),(993,3449161),(995,3547451),(996,8301940162809621061767),(997,401132468977764085492573405188),(1003,38386973864488879211905049),(1004,14499618272979467206722),(1006,3252549),(1007,11990680904179520684036),(1008,1720444884228038718),(1009,1013405584475791494),(1012,13355991172),(1013,631417430230437543553942159494),(1014,1148547663124029610),(1016,9408708775686396371078),(1017,15705145479),(1018,14610298737421724516418),(1019,11806208975238712369193),(1020,15637995689),(1021,69520245237368733740368022),(1023,1139536613564973213),(1024,3383639),(1025,12654903335411828588576),(1027,109962035494984),(1029,92369849450536),(1030,139648849444990),(1036,125355198283876),(1037,12949965645805820968966),(1042,3514721),(1043,89070911914012),(1045,3416421),(1046,51509167028039284333773623038140612612),(1047,3449191),(1048,126454709911654),(1051,10872717398),(1053,2515288693821595319438654726225964),(1054,100066430844982),(1059,89070643478552),(1060,138549337817212),(1063,123156175028320),(1065,3088753),(1066,131952268050544),(1070,4464621025928092917792),(1071,125357747929141),(1073,309517654397539374763851620377),(1074,8412471988114417819676),(1077,3137857),(1078,55617303037778584380014728),(1087,62870636635070970534658181),(1088,415961757322706005379592093700),(1096,1523770),(1102,139103926198300),(1104,1148521271623344298),(1107,56826413392396192471875724),(1118,76473007541679302886227992),(1130,1135035763789889564),(1143,1135012671696379957),(1148,128656551936028),(1160,837761894030221352),(1162,2576128492272046993798200480104454),(1165,38386973837479376075546649),(1176,16980074669),(1180,869299193969451174),(1195,1139516821349032090),(1204,837769594772398143),(1209,89464680079549716725309476),(1218,1148547113099509926),(1219,1661864000654540832),(1220,1720506457818644542),(1221,89464679944441726964629529),(1226,2892105),(1227,4685981958109330333737),(1231,128657692524572),(1249,1139531665762648237),(1251,1134996177076527228),(1261,1139514067334758444),(1263,1117014211945234460),(1265,106389641527147773028442129),(1267,11806425167262682415121),(1269,1121522216062230676),(1271,11806425149670294986797),(1273,995395581528948764),(1275,1067479014090604588),(1304,812122821726079750340384202820),(1305,9334908288041107718188),(1306,792356587398734402421600559159),(1307,41210449367518525230849456903348486244),(1308,106389051204313617468227613),(1309,106389641527145573267013661),(1310,12618009843965538787359),(1311,13208377720715449131055),(1312,12618009843414642122777),(1313,13208364209916567019561),(1314,6936818033366131671174),(1315,9335174026812233949348),(1316,628911623518638018466926559257),(1317,16980476129),(1318,2150158270771006118228631549427716),(1319,864796144299327633),(1320,9408699769036830245020),(1321,1148550411030429768),(1322,3547457),(1323,1139541013557018724),(1324,1582191373794258791636246970105860),(1325,11843561853637129216008),(1326,176479737282648),(1327,136905372401833),(1328,3383607),(1329,36574175444402937182822429),(1330,1144053404110143532),(1331,255035295425023585710525194272),(1332,3383655),(1333,16711614617),(1334,16711606425),(1335,1121528813735747753),(1336,3416445),(1337,3121473),(1338,11806353092076257116185),(1339,15237406969484752117785),(1340,1121528813735747748),(1341,136905372475561),(1342,9187564026181668372520),(1343,1013416030708703366),(1344,631407757495534894384887865478),(1345,106390084249006641569308697),(1346,136904768495769),(1347,1013405584475758726),(1348,1031417234474451076),(1349,11400484168065083408392),(1350,314466089639638481471992438806),(1351,1139540462862295213),(1352,11806353092076257017881),(1353,16979435581),(1354,1139547061073256568),(1355,3449175),(1356,111225344823623436009480237),(1357,572008833682432038),(1358,139104060145821),(1359,1139536612423999645),(1360,1121520015763759273),(1361,11806208974138462412825),(1362,106390158035981836896362528),(1363,1860038329056813078),(1364,9335110950025614958756),(1365,1071983720276500646),(1366,129757741818020),(1367,3449209),(1368,38387564200851427451019326),(1369,3383679),(1370,15302459464),(1371,13422764104),(1372,129757741351045),(1373,1121526064956645539),(1374,75263638842555622781952024),(1375,38387564223370525569056809),(1376,129757741351061),(1377,136904768422041),(1378,2892097),(1379,11843246596168608317472),(1380,38385793097221178323738662),(1381,136904701681848),(1382,9335137991958974529564),(1383,136905372770520),(1384,176475777458198),(1385,2398355985748178763798),(1386,26296534932603932728623129),(1387,127558718529700),(1388,828762948092846232),(1389,2150158270771006118235229424582662),(1390,500914421643819640010762882085025894088710),(1391,2547993),(1392,26598655675502555197259796),(1393,1720444882952609847),(1394,8560118009301034098824),(1395,14966554779),(1396,2548009),(1397,3137889),(1398,38387453493361539474456656),(1399,1121522215793655977),(1400,136904701681880),(1401,4685968426419526008880),(1402,89464237222583958203867144),(1403,72846340790327503503016072),(1404,124825391300854247319855129),(1405,1062975419631304873),(1406,129757741654185),(1407,837758599991664701),(1408,105563988983872),(1409,129757943210185),(1410,1121523864054464665),(1411,127558718398628),(1412,125907571646628),(1413,94568872706092),(1414,1445688469291827220),(1415,1121522214787023001),(1416,139103590383789),(1417,10872717364),(1418,7416419867933875028104),(1419,136350314561656),(1420,2629933),(1421,9187564039926101377176),(1422,139104395731117),(1423,36574175403855696391118880),(1424,139103590424749),(1425,139104395690157),(1426,6936818045461833441437),(1427,1148524020469555354),(1428,76473745438469347396001926),(1429,1860056472475148375),(1430,101167351906343),(1431,8560158545546373832840),(1432,869295345141883030),(1433,828762948092846230),(1434,140203706007647),(1435,7010591510957722460310),(1436,140203706032311),(1437,9187491964736656031880),(1438,55617340003330373889319048),(1439,136904768561336),(1440,1148524020201087126),(1441,36573843362462369485029408),(1442,36574175336292354722398233),(1443,140203907670206),(1444,136904768299161),(1445,8523427186985137283208),(1446,9335137996364538290345),(1447,16980475997),(1448,16979435613),(1449,1139543212245196964),(1450,9335137996365947805860),(1451,1139537714687090857),(1452,1139547061341757560),(1453,139102986444973),(1454,70126146975197199200444552),(1455,1085473624947933318),(1456,138550008356925),(1457,1139515171880018074),(1458,9187307297360724541576),(1459,9298023787845046935576),(1460,7010586999660439797894),(1461,136902688121001),(1462,1148524020670529670),(1463,136902688047273),(1464,837764093053476917),(1465,66526963769396),(1466,864757655418904640),(1467,139102986444957),(1468,16980123805),(1469,8302025743848334500000),(1470,1031445275444060308),(1471,1139534405145436213),(1472,136905372664009),(1473,7969714102104837243016),(1474,136902687924377),(1475,1148521271623278762),(1476,1148520721666203798),(1477,139102986395805),(1478,16980074653),(1479,1720444883154165822),(1480,76473450493251442659688617),(1481,1148522920890466438),(1482,19647258416743740181053460),(1483,16980484269),(1484,7140004939524117465482027539824672),(1485,16980344941),(1486,846779546565206189),(1487,139102986403949),(1488,111225861386506744732852297),(1489,136903694753945),(1490,846779546565075101),(1491,1148520721598988442),(1492,1396185707433091094),(1493,19647000139802112772251668),(1494,1117018059966849061),(1495,1932097572362117152),(1496,842273747243442339),(1497,1744450650320982405170890815881220),(1498,51509674140279809521464314399241142276),(1499,115457101755155197662519358),(1500,140203236270255),(1501,1148522920622030982),(1502,1085496718383685828),(1503,1062976521021759651),(1504,1085496718383702182),(1505,11806488200064943972400),(1506,8523265057397478129798),(1507,1085496718383702214),(1508,139104396026076),(1509,127558718136453),(1510,127008962584740),(1511,139103724937417),(1512,70126146975189502417502341),(1513,122512619338119789594256380648257753235460),(1514,869299193029795985),(1515,1139547610023493780),(1516,136905372770488),(1517,89464311009554755215458312),(1518,855786744947376279),(1519,31133566376633007266406436),(1520,68010047202547279460507796),(1521,8523427187535362990246),(1522,1396172513494884393),(1523,1693419987324706841),(1524,812122821504678280811744927752),(1525,1693419986854944809),(1526,9335110950025413558412),(1527,2629913),(1528,1044961021121560709),(1529,36573843362444225194147860),(1530,1396148323769245737),(1531,71334187369106840803901597),(1532,125907840114851),(1533,855784545857069209),(1534,66498484090646673965162644),(1535,1062976521021759652),(1536,136904298651801),(1537,84628386370159656615223316),(1538,136904567357641),(1539,2048741269480400219812491260272662),(1540,2292130184724847454198364400459796),(1541,11806208975238712238105),(1542,106389641527147773028802592),(1543,2695489),(1544,279803768023152512159233417241),(1545,257511175503540295367609548808),(1546,1085497268072390820),(1547,257511175429753319072771342344),(1548,299612925157436709688140177437),(1549,1040435979876753577),(1550,1053944579265757355),(1551,3300664114128138246754772526737410947513786374),(1552,136902688047257),(1553,71334187369105191335133341),(1554,136904701575369),(1555,1445712109395959849),(1556,16711491737),(1557,16711688345),(1558,13208364209916567281737),(1559,217895582757038166813528195080),(1560,2048741265551575773503484044935176),(1561,299615645498785259636723654688),(1562,106389641527147772021833753),(1563,106389051208817216625811481),(1564,1396163717401862169),(1565,1582191373794443236556237485244420),(1566,1121522216397775032),(1567,1121528813467541688),(1568,1445703313302937625),(1569,215421214094099937019488895001),(1570,13208440776058034790470),(1571,17046683769),(1572,812120101421584147896101642248),(1573,1013420430231576724),(1574,217897094172621145327458762760),(1575,136905372737737),(1576,89464680070535919931039752),(1577,139654889193525),(1578,17046683773),(1579,17047715966),(1580,2398355985748178812960),(1581,10957861432924001845286),(1582,217903743338447527280149446664),(1583,1143983581094944841),(1584,92369782481033),(1585,139104395952333),(1586,2292167330180429690707703436443670),(1587,1481735960357691462),(1588,1148550411701772486),(1589,1540314091594899526),(1590,66497856833785376866992273),(1591,12618009845614873600070),(1592,94902964506261945648914453),(1593,1062977070777573509),(1594,131403183644834),(1595,837765198806908986),(1596,139104396026057),(1597,111225344855152483302449200),(1598,20771479616322655426023469252228661254),(1599,62870636635070971071570060),(1600,594280739471010633980314312732),(1601,869299743725060230),(1602,869292046204256390),(1603,1117019164847710249),(1604,1026913077574344741),(1605,616552477171720317420596076678),(1606,855785096551391255),(1607,1062977070777532485),(1608,9408924974308643963053),(1609,9408708775136103604384),(1610,1026915276597567525),(1611,13577880060690558484528),(1612,140203505017022),(1613,127006881923183),(1614,140203639267518),(1615,8412471985915394564120),(1616,140203907702974),(1617,1058450378654703789),(1618,1058450378587480221),(1619,13208440776058034905161),(1620,210564597743704),(1621,89464348038150891455676424),(1622,1116985073611890761),(1623,6789181034780523896965),(1624,837701420219310103),(1625,1396163716931960857),(1626,911200946126250429721539641392),(1627,12617996333166656675865),(1628,136904567169193),(1629,9408708773487305949344),(1630,1764762774112797123438590556241924),(1631,1121523864054538393),(1632,8892344074404938121361),(1633,111225344864159682825560109),(1634,1148547113166889158),(1635,1396149973036687401),(1636,89464237222574612355031048),(1637,8855234388183685071007),(1638,136905372786904),(1639,138542827675707),(1640,1139547061341356152),(1641,13614165527149926465544),(1642,2292179711696774707165239630397465),(1643,111225344855152482161369129),(1644,1616840650576674838),(1645,1400667868462891030),(1646,314463368523481624088825462792),(1647,106179065807071620372715647736749119029252),(1648,17114316895),(1649,17113538623),(1650,99136086609449551411879961),(1651,257522660298858163390787141668),(1652,31133566376633007266439209),(1653,13577871053491303743536),(1654,136905372786872),(1655,1396149973036728345),(1656,2150098839976533167854894152990724),(1657,2292174757820739162940200003551238),(1658,12138353934861957513224),(1659,97020134343202075430125576),(1660,8560329690575329017911),(1661,2695465),(1662,1139541013557018668),(1663,742796666782169733297973993489),(1664,89464679944432381115793433),(1665,2150175607069896720337866078683142),(1666,1139543211641413805),(1667,38386973832963681350492189),(1668,279807698138960988214537822225),(1669,1121523315305423032),(1670,99139259480963673854910532),(1671,2576128492272047016320048250077190),(1672,1445725306958438462),(1673,38387564200831634563891241),(1674,38387564200831634429665328),(1675,3800358072197025439769),(1676,1080995317913796785),(1677,16644866100),(1678,9372026982013452738758),(1679,14094321378694709887030),(1680,139104060407869),(1681,1121526065091354788),(1682,8486331036854419472534),(1683,3023201),(1684,2810137),(1685,1265563178243907606),(1686,128656552149046),(1687,1008892082800304153),(1688,101167352037528),(1689,1080995318115123374),(1690,15705145396),(1691,14093884482798926438459),(1692,139104127590452),(1693,119688341966159519812812806),(1694,2398315445104255696916),(1695,314470925933343356385992450080),(1696,127558852591727),(1697,500937020974038390889019992058984980095000),(1698,11400556238304780255240),(1699,128656552230976),(1700,136904768495799),(1701,89464347903039054343880729),(1702,869290396399935622),(1703,224496517633718386492145986908729745885438107503951876),(1704,17114316911),(1705,11806488200064876650521),(1706,1139539913710731452),(1707,38387564232380474274070576),(1708,74959747252739077375787028),(1709,111225861386506195044180016),(1710,1720444884228038750),(1711,136904567431369),(1712,14093884491596093202491),(1713,1139536614571606189),(1714,139104060448973),(1715,128656552034344),(1716,1720444884227678255),(1717,1720444883153936415),(1718,25636626511),(1719,84628312650750550461325332),(1720,628950013407439410043406385326),(1721,1720480069539733607),(1722,1585320401054588960),(1723,1139541005369638956),(1724,7121204404911619604625),(1725,1261056276323049479),(1726,11806488200064876781609),(1727,10920940892388331929605),(1728,11806353092076257058845),(1729,131956697178224),(1730,6004209808760252735595927931584553),(1731,9335119980316492922924),(1732,864785694038827049),(1733,108210298985310097554989097),(1734,1139541011544252468),(1735,139104127131700),(1736,104465954168855),(1737,9335119940178143903772),(1738,139104127590512),(1739,1139541005369638964),(1740,131957100478576),(1741,139104127131760),(1742,1139543212379906244),(1743,89464347776934416151093256),(1744,96718751551107552183230505),(1745,138554170245244),(1746,1396148323769114649),(1747,402940849268354554979701151309569871519752),(1748,89464347821974261319671843),(1749,1860035030454681622),(1750,1139543212782059560),(1751,6346436628220253446184),(1752,9335083949318033735720),(1753,20805238791),(1754,66497819940298878983766068),(1755,130857387237542),(1756,1040440377855991919),(1757,8302025743848535490655),(1758,1071984270166646947),(1759,132507057823948),(1760,71946574860353840919886549875855400968),(1761,140203907703006),(1762,10920972448372451778596),(1763,119686534117683002794442758),(1764,4058752127205418278919),(1765,1121524407165583412),(1766,38387453524891685003911241),(1767,4685909891718998056985),(1768,4685909891718796730393),(1769,96718234826097956214775833),(1770,34155991723240808589426696),(1771,869298635421351964),(1772,31133086873886977576714262),(1773,1860109247556804678),(1774,413505222418743090697946341412),(1775,8560329690579020873893),(1776,8560329690579020873890),(1777,1720444884026662999),(1778,54503135050321405615291169881274523656),(1779,102262970523709),(1780,2892057),(1781,38387564232380474274332752),(1782,17114579055),(1783,31133308239327159508197417),(1784,76473708707076144965853237),(1785,2576145827663652890332513010057222),(1786,1058448727910678691),(1787,84628054184646193965113349),(1788,11474370266987869290534),(1789,33249297426078882578489385),(1790,1396185707835744278),(1791,136903694753975),(1792,136905372737735),(1793,3023169),(1794,11843318661460032880688),(1795,18777536198219978401174215792364224537),(1796,11806353092076257116191),(1797,11806353092076122857503),(1798,279807698175818435469571915808),(1799,16980385980),(1800,139104396026044),(1801,299612925157369155694736310301),(1802,13023910282177444184112),(1803,2089268948069116113408595908100121),(1804,1860043827621445670),(1805,255046177048825342514161827862),(1806,125905692565638),(1807,31132238211059700178690080),(1808,1860056471602651198),(1809,84628386437707053687554068),(1810,1265559879641776150),(1811,38387564200831634429632553),(1812,16712081609),(1813,28413003779731519931858964),(1814,16712007833),(1815,15238159079970586419241),(1816,16711950520),(1817,17047478433),(1818,15237474524030059487254),(1819,93393688858179925933588505),(1820,31133566390147654909009961),(1821,16712007905),(1822,26598397344520481106198536),(1823,38387453349228756594958377),(1824,77077876514076959710912703),(1825,34156213174255431560331334),(1826,1121523865061089449),(1827,16711999689),(1828,139103321940125),(1829,111225344864155832655675433),(1830,136904567234713),(1831,16711753897),(1832,17113669727),(1833,2292152473993263838378639399133216),(1834,631421354700875721686137569312),(1835,34156213156240481751449648),(1836,136904701313193),(1837,140203706286303),(1838,17114710240),(1839,1860038329056813126),(1840,314467903397424396375348027424),(1841,77076142272404161911980166),(1842,84628386370166254490329113),(1843,129757943210201),(1844,1860047126223708230),(1845,12618009847264073670681),(1846,65289263105101471140708485),(1847,14130750952647586144329),(1848,31435871654545605177712678),(1849,136905037226185),(1850,1139540462862180509),(1851,9335174024613210726569),(1852,1481744757524586566),(1853,272378244514519280773090558020),(1854,1139514072368521268),(1855,279807698323392388059248328736),(1856,89464347812967062064930824),(1857,69952732866675862573834055676009324552),(1858,50477338950847985982283821),(1859,1116981778298609784),(1860,106389641527148872540430368),(1861,631417430230437543553942134918),(1862,15975348768584749072392),(1863,38219848633798577357894618489110904872),(1864,26599578080260235085398024),(1865,1481732661755559958),(1866,108203546837467422882717769),(1867,812122821726039217393512292360),(1868,34155954825249611298766895),(1869,217897094246462164817825415176),(1870,227057674731582),(1871,272378244514546306219145355289),(1872,1040457419346722981),(1873,8449581673792694198408),(1874,21103644591356310488466182758950109190),(1875,279804976543085203773632880678),(1876,65289410742128095838478472),(1877,136904701305001),(1878,136904567095465),(1879,136904567087273),(1880,1148519072331473055),(1881,1013431976445870237),(1882,136905372393641),(1883,12618036865563303157782),(1884,1067482317055287450),(1885,29319919527920164951162950),(1886,1121528813736100024),(1887,1121523316177961144),(1888,136904566972569),(1889,1860056472676524094),(1890,1139529466135158937),(1891,38387564223371075928965168),(1892,38386973864503724363726880),(1893,16979828797),(1894,1148554810352263366),(1895,3800421132487614578713),(1896,103366958029716727928528918),(1897,9187564039926101622977),(1898,14130642845363660619801),(1899,15975276702193544249352),(1900,172881887523589297107181947861687311925254),(1901,695756458033213471552994615304),(1902,869299194036617249),(1903,11806353092076122800153),(1904,12618036868861905264713),(1905,1148550411634647238),(1906,1459221259950268425),(1907,139100770697260),(1908,8707908133023556337716),(1909,15906676909),(1910,1139543212245229737),(1911,41377089714154929730394194283025825833),(1912,9335083949319308976189),(1913,106390158035981287140491293),(1914,106389641527148872808988745),(1915,1040432130579177622),(1916,1139514622123343916),(1917,9408924972660920221830),(1918,3800421132487614603289),(1919,569512870708620196651905392677),(1920,11584834533905108541466),(1921,105015105847459),(1922,84628386370159656816549908),(1923,11806425149670295044137),(1924,1121523315305283753),(1925,1121528812863561912),(1926,108312969625734),(1927,628948804444721803116758360198),(1928,139104396091580),(1929,1121523314097316009),(1930,2089306090804246212804507454439432),(1931,8560118005452542083217),(1932,84628054328772927114387461),(1933,990902432094724249),(1934,84628386370172851560062996),(1935,13208377724013984391206),(1936,76775681921134051944956078),(1937,132507057365116),(1938,217896187293743957622208512008),(1939,16980517052),(1940,140203907358895),(1941,7121289991998519304368),(1942,66797837443603830936158240),(1943,15301845044),(1944,1867901),(1945,864785694039130161),(1946,14093884482798926389303),(1947,1080994217730908304),(1948,70126146975193350909526149),(1949,1720444883556638767),(1950,66497856833787026402918545),(1951,9334921798841802350744),(1952,70124486732196270763475077),(1953,8560118007651766509701),(1954,1148519072331587753),(1955,9408681751338913300631),(1956,309519165960682791220285775897),(1957,12349530247),(1958,7563903741933061734533),(1959,684603773108674584),(1960,31133566489232894494957609),(1961,140200484470935),(1962,140203705983159),(1963,15237582615368985927750),(1964,812120101421584147895967424520),(1965,12885893184),(1966,106389051208817216156344337),(1967,1071984270166532259),(1968,4685981958111478079561),(1969,125357210992693),(1970,9187550532425552945321),(1971,8486276949120951590949),(1972,7379269648765816676404),(1973,139101174341684),(1974,871548175221081536211844669472),(1975,129661463554730484153524256),(1976,89070979162164),(1977,15705350341),(1978,869297544769233062),(1979,9298185895994377142317),(1980,139103993372860),(1981,50779570405772536815624232),(1982,1040457421292904614),(1983,1052318856164314291355876393040),(1984,139103926198324),(1985,1031417234474434612),(1986,1116981778567045240),(1987,74958086829595815662329929),(1988,1040457421293019305),(1989,1117018613012013176),(1990,136345952133193),(1991,139653681873022),(1992,31133049917325893372657684),(1993,812122821726079750339444654148),(1994,84628386433217747979804692),(1995,139103993036973),(1996,163418362088262686699541307398),(1997,17046683749),(1998,17047519358),(1999,1058449279075852442),(2000,17114579007),(2001,344403642885874796302685119575159612964889),(2002,7969822186288145670153),(2003,869299193969320086),(2004,89464680079549715785760804),(2005,126455314186407),(2006,65803276402610448316467349202323881990),(2007,136355146989688),(2008,9335119983066949713964),(2009,132507057823868),(2010,119988322805682997972582406),(2011,136904298733751),(2012,76167012617679747336855600),(2013,628931575259332240216985731235),(2014,108202661339699891323461673),(2015,9371972910221762240575),(2016,1139543212782174262),(2017,4868347804447264907406019033112604),(2018,1067482317055295675),(2019,1121515061316747316),(2020,12214837302),(2021,41377089681938865967713698903516151849),(2022,11806479210458210877469),(2023,139101979648157),(2024,210015244501039),(2025,12214804534),(2026,16912924726),(2027,1085470876504399926),(2028,1085498367650930864),(2029,338961118958647034590269830840385540530200),(2030,38387859353258007475183678),(2031,1148524020469555370),(2032,139103925928109),(2033,1139539363417735222),(2034,1396185707433091110),(2035,76775645018635406199291944),(2036,812120101421584147896101838865),(2037,16980222140),(2038,136354743648309),(2039,4685968426419391750192),(2040,2398315446753187569689),(2041,15033409632),(2042,16913268832),(2043,10201571352),(2044,1080989268317118505),(2045,138553766936629),(2046,594280736777376134816170672169),(2047,2064612),(2048,16912810024),(2049,1080990369708310633),(2050,138549740216360),(2051,14094393462677026881588),(2052,58493130969887786348735114278743572510),(2053,15436062822),(2054,16913301590),(2055,623991297720491002931641507913),(2056,15033213024),(2057,15302656096),(2058,131956697071669),(2059,16107995248),(2060,1026913081601368137),(2061,29319661151891647279341588),(2062,138553767755872),(2063,15301525557),(2064,1867862),(2065,732933046185576318278356566052),(2066,8855446054062535483441),(2067,9371846778646742966353),(2068,1080956273908154417),(2069,138551350526005),(2070,16913006656),(2071,16913301557),(2072,16107151472),(2073,16913399920),(2074,125355600289832),(2075,15302197288),(2076,49186790657690541945617043362045624329),(2077,9187451440589568508040),(2078,138554572144693),(2079,15435874405),(2080,15436906598),(2081,11843818601702144589878),(2082,16643981413),(2083,16644866168),(2084,15301812324),(2085,15301812276),(2086,1867897),(2087,4868347826207929818098079982116905),(2088,8117414164280441512081),(2089,163281637924902),(2090,1035953265466220581),(2091,594271669280497854515320791065),(2092,14094150211670286802996),(2093,136904701386921),(2094,138550947881021),(2095,136904768544952),(2096,628948804444726307817977856183),(2097,31132127521590258159665193),(2098,16980344893),(2099,85772108734599),(2100,136902688039081),(2101,90673421260580225223573545),(2102,8560230603689764896913),(2103,103366958002694579468820505),(2104,1720480069539602519),(2105,1139547060871864440),(2106,53174251895101139983896485984649682976),(2107,9335119980316492890152),(2108,11806208975238309716009),(2109,1917132),(2110,1121498023382646808),(2111,127558718169252),(2112,9335101965919057543316),(2113,139104060186811),(2114,4462664962140102285638681428787232),(2115,96717644530287597777657881),(2116,11806353092076055748637),(2117,11363464594522804396052),(2118,887301495770448009),(2119,12987503176741796053024),(2120,106393699882904331947155488),(2121,1026915284315185189),(2122,139103590375597),(2123,16979959965),(2124,732894659137920337414279471129),(2125,16980459741),(2126,16980476138),(2127,1062977070777999577),(2128,1035937872303824921),(2129,9187487456735156240438),(2130,139104395681965),(2131,130307497238580),(2132,96718234970215894344900633),(2133,819750800968704165),(2134,9335119966570517168168),(2135,9408924976504311513222),(2136,9335169521013583585400),(2137,9335169524310440517752),(2138,36574175403855696256901152),(2139,1080973869852729385),(2140,990910678767476869),(2141,129757741613093),(2142,990910678767403141),(2143,10330856773201741160456),(2144,1139547060536352888),(2145,8892402629997261103249),(2146,1139547060871594104),(2147,139103590686925),(2148,16980418765),(2149,140203907735756),(2150,1026930674324283433),(2151,139104127631533),(2152,139104127590604),(2153,16980418785),(2154,123708817088672),(2155,1144053409278304382),(2156,128658431582372),(2157,57430765657765662059315344),(2158,139104127631589),(2159,16980484325),(2160,15436030054),(2161,139104127385773),(2162,139102986404013),(2163,1148520721598955670),(2164,1139539913710534820),(2165,9335083925671353172021),(2166,55616971036922052972101768),(2167,1139515171880149149),(2168,16980082861),(2169,16913465397),(2170,1121523313090568345),(2171,111225344864155832655814697),(2172,13577871053491706593328),(2173,65288783381669163501232261),(2174,1589806406616612896),(2175,136904701681889),(2176,1148518521636069520),(2177,1044962120432017571),(2178,1139536612960870563),(2179,1085498367919587473),(2180,824251651682672790),(2181,7969880750134926712968),(2182,139653278580789),(2183,16980459708),(2184,1121523316177813670),(2185,9335119977567713230892),(2186,139104060137645),(2187,9408902456312050704557),(2188,11806425149670160785455),(2189,1117025214645706872),(2190,869290396399902854),(2191,1062975419295572101),(2192,129757741424773),(2193,74961924067654159196782712),(2194,574474000815766656490729963654),(2195,99139628415845147576156228),(2196,139104060022941),(2197,9408708776785840775321),(2198,128657692794932),(2199,13208364209366676987945),(2200,132506990715081),(2201,16913301556),(2202,11843381705806361141307),(2203,7464758664006427647793953608433680),(2204,4685909891719199416349),(2205,9297888682611179692156),(2206,7464553198301549745027288893546544),(2207,102266124640317),(2208,1134999469436674088),(2209,139104396091436),(2210,275402995014725828207656393666073790980849989662670854),(2211,139104396091444),(2212,15237582615368918638651),(2213,11806208974138261184544),(2214,2064505),(2215,89464975272481545563455496),(2216,1139536614571597997),(2217,1139536614571606068),(2218,27039018126277227942404603511050983243172121018374),(2219,11437553339481406758953),(2220,729669461565677620),(2221,16644571200),(2222,139654889193573),(2223,1071986469458370733),(2224,6346382558636177530924),(2225,16175112393),(2226,136352327270453),(2227,139104396091596),(2228,96717644530283749486960669),(2229,1540282755513507847),(2230,991318),(2231,7379400247656378327068),(2232,9187509996179675807840),(2233,69520245237368733807599784),(2234,55617081717386495296479377),(2235,977366891315003420),(2236,16980418780),(2237,16711983305),(2238,55616823408919120069165201),(2239,138553766936697),(2240,16980517101),(2241,855784545856987286),(2242,1139534410983841816),(2243,3088737),(2244,136354475016245),(2245,55617340003333672759754888),(2246,1139514622123278364),(2247,8855337945131960246324),(2248,1860020734655848489),(2249,139654620758069),(2250,11806208970289970487328),(2251,6490997527957057753823879413080089),(2252,616559729398215688222191394840),(2253,12618144970096973111318),(2254,16913465464),(2255,2398355981899217051668),(2256,136903694672025),(2257,11363487112520941248532),(2258,1139547061341618296),(2259,8120967257),(2260,8892362086603887812806),(2261,1139547061341659256),(2262,12618036870511575359561),(2263,125359358738485),(2264,8855473093254566387764),(2265,9335101965918788624532),(2266,8449581673792694198425),(2267,17047683198),(2268,1139543210567630900),(2269,125354526547992),(2270,1139536614571606173),(2271,9371810785588483047585),(2272,16644866101),(2273,16913465396),(2274,1139536614571597981),(2275,23112771394807324409381336014194426378141254885400),(2276,11807055738830479409184),(2277,1139514620110077996),(2278,1121515061988081716),(2279,9335079425373683613740),(2280,1139497024904134700),(2285,15237582624166152822822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472778,get4 s2472778 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472778 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232c46288bd1181 0x22f61bb83870712 0x350c33d90df1b09 0x1f4c3be87d10f1a) (w 0x10ec0ef90849a87 0x350c2fa88d1179a 0x2b3c46f82ef081a 0x47144655085917a)) (q (w 0x45ec46851d39b42 0x474c6a185f523ab 0x237484281991182 0xbbc8c288d9238e) (w 0x46ec45e8acf11be 0x1a0c6c288dc9a87 0x234487b85f50cf6 0x1f4c3c6877d1ce6))) (q (q (w 0x195c0cc840d0fa2 0x15642ae907b1182 0x237c17788bd1a86 0x461446c91bb159e) (w 0x231c55e8ff711c6 0x466478988dc917b 0x23641a38a5f11be 0x2af629584510a4e)) (q (w 0x2d5c7be8e851189 0x14ac228919911ba 0x2af4464852711b2 0x350c5e488de9a87) (w 0x23042ae86d911b6 0x238c55e88c91a0e 0x149c46c88d71fee 0x2af645e88c3118e)))) (q (q (q (w 0x1b826a1d1bb118d 0x230c55e8d430c2a 0x14d400948bd917a 0x361671c8ee6957b) (w 0x14cc270811908fd 0x3ef44a98c3f0c32 0x25347f287bb0ef2 0x258470089591b0a)) (q (w 0x154455e821b132e 0x29b4486894b0782 0x4661fe86ff0026 0x6fc243849109d9) (w 0x9c42c7858b0f2e 0x1c1c10985630a7a 0x25347f2836106be 0x46443be8ee71ab6))) (q (q (w 0x116c53087c11566 0x25445e187cd0fa6 0x1bfc1fe801312aa 0x254c2f482ef0782) (w 0x257c8e68ccd1c8e 0x252c55e890d0232 0x25942a8906514da 0x1bfc1fe80130daa)) (q (w 0x2f7208cc95d1852 0x36487d4491859a 0x30fe06c88548a67 0x361645e86d70231) (w 0x17aa6d6cdad1495 0x1b6408c45eb808e 0x194c52b4e39917a 0x16bc7138fdb1496))))) (q (q (q (q (w 0x2864536897916fe 0x1bfc1fe80711b0a 0x3a1645e81191c72 0x18d435984511935) (w 0xc9464dc2111496 0x1f343e98a610efa 0x28547fc82ef1e0e 0x3a145098ccd1c8e)) (q (w 0x3efc4bc8b7f157a 0x1c46c28a1914da 0x22f408c86ff07fa 0xd4437241199c72) (w 0x2af471c81191242 0x4661fe86ff117a 0x3bba6c2cacf12c1 0x243455e8a6d159e))) (q (q (w 0x38e637f83fd0026 0x3640048bf920f5 0x457a742cf730a02 0xcda742ce850cb2) (w 0x1a9435586310922 0x387455644919d0a 0x1b5c71c46a58cb2 0xcd2355c8bd0232)) (q (w 0x7ac71f83b31bba 0x153c3528da29bbb 0x22446ee89470922 0xbbc5018fb90892) (w 0x275451385cf0d06 0xd2461e8acf1586 0x16bc37f83fd00e2 0x2b3c51344919176)))) (q (q (q (w 0x24a42488981132e 0x1bfc1fe8abd0d56 0x124645e81191c72 0x292c33486571a59) (w 0x1de42dd46a5932e 0x2f942f184490f76 0x27444ff83c10436 0x292a352c6a512fa)) (q (w 0x27bc6d846ab8cd6 0x24941e08ec30f9a 0x2b3c352c6a5121e 0x2af42488a6d1abe) (w 0x38e437f83fd00e2 0x1c2248c8bd0232 0x38e437f83fd1802 0x30063168d229587))) (q (q (w 0x30f668e85c31bbe 0x2af436b8af11441 0x36c61fe8e390dfe 0x92c0f586ab1281) (w 0xc9c07580ed0bd6 0x27f4530878d064a 0x2f0c2fa87cd0fa2 0x28744e783c105de)) (q (w 0x2bc44f289bb12f6 0x2af46d88b7f1abe 0xff471c86ff00e2 0xff437f8abd159e) (w 0x1aac57889228d57 0x22f455e84911586 0x1fc08c83fd0dfe 0xff445e8abd0232)))))) (q (q (q (q (q (w 0x440c78641198dfe 0x12462fc8c150b46 0x1402355c52917c1 0x2f7419e48bd81b2) (w 0x4672561c1d703b2 0x4648234be18232 0x22f622288bc9b63 0x14042d08df51ee5)) (q (w 0x43e08782332206 0x41d46ae81811b75 0x20bc2618a5510e2 0x1a0c6228e57106a) (w 0x11245e48a2505de 0x11440878a1f190e 0xecc1dd88911402 0x2c5c6f889d3124e))) (q (q (w 0x15442948db1117a 0x1bfc1fe807117c2 0x43e08c88e112c6 0x344c5798db9143d) (w 0x2f242288a2505de 0x22f458b8df1124e 0xff403885510a52 0x46447089630dfe)) (q (w 0x43e5f08db1021e 0xeb22d0c0d92179 0x1bec2d583b31586 0x25140608a95233e) (w 0x10ec76291050a02 0x43c2d08b171b62 0x2f842a88529124e 0x258c37f83fd00e2)))) (q (q (q (w 0x1c0a087c11911c2 0x88c2de882f10e2 0x163469d85630f02 0x96c04b80b70132) (w 0x3d4086810b04f6 0xf0c3558b371122 0x27b445a83b30776 0x1c42a88529116e)) (q (w 0xc844b186ff07fa 0x4644708345047a 0x2de341822b039a 0x37c2b187090a19) (w 0xd9c2618b370b1a 0xba4085d13d0d72 0x2ec413d8945150e 0x21043418345116e))) (q (q (w 0x8ac0ee80b71d86 0x3e2450f84490bb6 0x28944e98a0108a2 0x22f458b81fd16a6) (w 0x1c46d885510a52 0x258c37f83fd11c2 0x43608c810f17c2 0x43444884531ac1)) (q (w 0x289413385db016e 0x7f42248b5303ba 0x3e2458b8a1f0456 0x11446d88df1117a) (w 0x154429489d31402 0x1bfc1fe807117c2 0x43c08c88e112c6 0x43608c9044816f))))) (q (q (q (q (w 0x43450b861716b9 0x2dc2d08063162e 0x1544294810f068a 0x1bfc1fe807117c2) (w 0x2de08c88e112c6 0x37f418f8fa50495 0x1f4453087a70f1a 0x17d478387cd0f9e)) (q (w 0x2892087c3c105de 0x37c408782239792 0x154429489d31b62 0x1bfc470807117c2) (w 0xd54493897f12c6 0x43e05b83fd0232 0x37c450f8e270445 0x43c0868a172162))) (q (q (w 0x1c45f08551124e 0x258c37f83fd11c2 0x43608c80b712fe 0x1a0c50f8a95177d) (w 0x2dc4bf82e91fde 0x7f45a98a251be2 0x154429488bd162e 0x1bfc1fe88e100e2)) (q (w 0x4640868be112c6 0x101c638831e821f 0x21dc52a87b30f8e 0x44a44488d61120a) (w 0x2d5c3359151143e 0x2d4c512810f128a 0x37c445e8b1703fa 0x1c45f085510a52)))) (q (q (q (w 0xf0447086ff07fa 0x4644b180b712fe 0x4644b18fed021a 0x74c075877e816f) (w 0x43e45e8b16821b 0xff41a2822b1f75 0x2dc0ef88e10dfe 0x3ed43ca41d38232)) (q (w 0x1c1431482710256 0x2acc1af83611ad2 0xeec6d087cd0f82 0x45448948891120a) (w 0x26fc0f589450cd6 0x7346f880b7116a 0x36c45f08551021e 0x1bfc1fe80710a52))) (q (q (w 0x114e08c88e112c6 0xecc1e08bfb12fd 0x14a45f08551021e 0x258c37f83fd00e2) (w 0x114c4938db111c2 0x2104085450d8232 0x1a0c2ed84491d86 0x3e2413d8a1f150e)) (q (w 0x8ac500845103ba 0x43c4e988b7068a 0x2f0a085c5510a52 0x17fc7af458d9a22) (w 0x9ec354858d143e 0x2b241088df503ba 0xba4286810b12fe 0x2dc0ef9151128a))))))) (q (q (q (q (q (q (w 0x15440878df10d5e 0xff4038852917c2 0x36c447089630dfe 0x42e08c8453124e) (w 0x1c945d48d690219 0x345453087c11566 0x28d40fb82e90f9a 0x2dc45a89bf128a)) (q (w 0x22441dd81cd0d5e 0x43c08581d312fe 0xff403885290aa2 0x114c49388e10dfe) (w 0x258c6d88be11be2 0x329c078410d8232 0xd840c2812b0eb6 0x1de4203815b1752))) (q (q (w 0xb7c52a87bf0f8e 0x3454482887710e6 0x19ac50f91291ac2 0xeec4bf810d16ae) (w 0x249c085889103a6 0x15446f8810f08a6 0x22d44e98db117c2 0xff4038852913da)) (q (w 0x46447089630dfe 0x10ec882894481e3 0x42e4b18bad03d6 0x42c4938b091fd9) (w 0x2f842a885a1162e 0xff4038852901e2 0x46447089630dfe 0xc9205bc0b703be)))) (q (q (q (w 0x2f22078c21114c2 0x46ac5f0410b8aa2 0x238403880b7144a 0x1bfc1fe811912c6) (w 0x91c10a8cbc80e3 0x147c28c89f8816f 0x43e2938ccc821b 0x2a320adc61b0dc1)) (q (w 0x252c4ad83c101d2 0x1f8c6da418592b2 0x154c0048b9d01b6 0x222c5b088eb00f6) (w 0x34943b090be839b 0x119a0e9c5af1cbe 0x2c9213dc583132a 0x1b0c36582fb0532))) (q (q (w 0x150c40144538dbe 0x303c548450d98de 0x12b22c6c2ef19ca 0x1e46da81570ede) (w 0xb3458980db0402 0x1ec44585270aa6 0x1aae4008ee0895b 0x41a384c2e1182d)) (q (w 0x2c342034295852a 0x45aa392c1910196 0x3e423b7cd7b1a52 0x119a3bfc3c3197a) (w 0x3a923c0c0370062 0x67c5d747958996 0x200e6b689dd10ea 0x21244eec0db02b1))))) (q (q (q (q (w 0xfa43f1809700ee 0xb3403d839f07d6 0x114a1f4c5531176 0x9ec0e9867b0986) (w 0x15a428f84491b9a 0x3aac80741d380f6 0x114e50789d5144e 0x21045348c2d12b1)) (q (w 0x1a0c2fa86470d66 0x369c28c89588fc7 0x374c3e8876b0f1a 0x24b416688eb0322) (w 0x222c293895f0fc6 0xb364a985f5009e 0x257c16683b31a25 0xb342288f0e859b))) (q (q (w 0x222c48689612052 0x1c42938acf0dfe 0xdd41c881cc859b 0x3ff20e6cfff059a) (w 0x252c1a98ebd1d7e 0x149c07d83fd121a 0x25844cb895e859b 0x252c1a98ebd1d7e)) (q (w 0xff40e682cd2282 0x149c7ff807101f6 0x77c1088224839b 0x1df481182258492) (w 0x1f443e985fb0f1a 0x1d7c2fa840512be 0x24344b09029009e 0x1c407d8acf12a6)))) (q (q (q (w 0xdf41dd85271ffe 0x2b3a0e6c1cd1122 0x8944c542cd8a4e 0xbbc2fd804f0bea) (w 0x23ac1cf84ac844b 0xba40c8892d095b 0x29543f1cbc3080e 0x36141e087e110ee)) (q (w 0x149c30a8e451296 0x1f8e1e087e2932f 0x1c1433d8f5f1625 0x25843f187cd1566) (w 0x265c4af810f1796 0x1854722894b0782 0x12b45b047e38a4e 0x3aca256c7e30722))) (q (q (w 0x1c1c47581810ac6 0x1f344388d53080e 0x149c6778a610f72 0x22446f389691296) (w 0x73430a8e45095a 0x7362938fff00e2 0x12b62ed85dd122d 0x12b449185f5139d)) (q (w 0x265e2fd90608fc7 0x20f20e6c6d70399 0x397c3b0483d845a 0x1e52546c449146b) (w 0x143413d8689098a 0x178c2b484491b9a 0x24344ac895f009e 0x67c444895112a6)))))) (q (q (q (q (q (w 0x1e56287880312b6 0x27243128f3b1a1d 0x2e3c377858513fa 0x1c1c1c8854b0856) (w 0x35ec4ad8ab30e0a 0x1f54538876b104a 0x101c3e687cf0fa2 0x143c69788eb0722)) (q (w 0x74c5b04ac38f2a 0x178c2b487d706ea 0x25644af819f009e 0x222c4a991b1121a) (w 0x74e3ca8ac312b6 0x15a46f18aeb1505 0x2c4a3cac95b12b2 0x34ec3ab80d30016))) (q (q (w 0x41c2c180bb0996 0x21d439788251e3a 0x13c2b48de310ee 0x25544a9890d12b2) (w 0x1e544ad819f1112 0x198424847578a1e 0x1f5c7298b6112c2 0x254c48689590ad2)) (q (w 0xf43ab895b033e 0x440c2e185c90cf6 0x114428781d30bf6 0x132c76c41d38dae) (w 0x143413d8dcd098a 0x14362b484490bc6 0x1d5e2fd8ddf15ad 0x13c0cf850d12f6)))) (q (q (q (w 0x25b4446897512ee 0xf141e1890f12de 0x143c40184510782 0x25dc77e8a088f2b) (w 0x252a446c9cb13f2 0x2e3c43a87a31cd6 0x1e5444689590ad2 0x3ec3ca8e8f03a6)) (q (w 0x11440e987570a1e 0x15a44ac41d38dae 0xeec36b8ff30fae 0x1b5c496479586fa) (w 0x74c3ca88908faf 0x74e0e68fff00e2 0x254c4af804f0a19 0x25642b4876f12a2))) (q (q (w 0xf144ad819f1006 0x14544e4450d8786 0x1dc44af476f821a 0x25642b48b8f12a6) (w 0x14364ad876f0a1a 0x1dbe086876f1395 0x2bc411f86d70a19 0x7347ff807103a6)) (q (w 0x143632f85a283a7 0x2b647a58bcb0011 0x1dc630a834701f6 0x25643cac3c11b9d) (w 0x1dc47f986d71296 0x3ffc03881cd03a6 0x29a44229144839b 0x4120e9c7890f1a))))) (q (q (q (q (w 0x32f40628e350ec2 0x262c0e781f11f6a 0x1a0c6848d3b03a6 0xf141e189971442) (w 0x22e44e089f10dfe 0x289c2fa82ef009e 0xfa41cb41d38a32 0x38fc3e68947080a)) (q (w 0xbbc1fe86831d86 0xfa44cb8a2087d3 0x15dc37f896503a6 0x74e2938acf144e) (w 0x1f4c3c6877d0449 0x1d7c2028a210fa2 0xfa617783bb199e 0x275422881d31405))) (q (q (w 0x2b3c51383e91122 0x149c4ea8fff00e2 0x43c61e41d3839a 0x280c77e8a210bf6) (w 0x260449489d508a2 0x1c437f892903a6 0xc9a0e9c1cd1ffe 0x26041e080e919b6)) (q (w 0x112429386151c8a 0x30021f4c9d50a32 0x3df468e85c3049e 0x1854293810f1e12) (w 0x1dc41f48a208ee3 0x1c437f84511406 0x74e0e68fff03a6 0x1cbc3c982d31b4d)))) (q (q (q (w 0x31bc7d988090d8e 0xfa60cf83b31d4a 0x3c6453a831b016d 0x1e243e68f1d020e) (w 0x25941f48e9d0ec2 0x19ec344868d0c1a 0x260426184c50996 0x3bf413d8dcd144e)) (q (w 0x27c422485e31ec2 0x147c0cf88b91382 0x280c2b489d5009e 0x13cc7d985a2816f) (w 0xfa62fd8af1132e 0x26041e080e91e49 0x17ec2e4821107d2 0x147c0cf80b71442))) (q (q (w 0x280c22889d5009e 0x74c7ff86ff141e 0x7344948071039a 0x160c22f85ba816f) (w 0x1cbc3bc881d020e 0x142c40488051002 0xcd419b821101be 0x15a428f819f0766)) (q (w 0x29bc1ca43e98892 0xfa474e87cd14ea 0x3e242298a2112ca 0x11444ea83fd068e) (w 0xe565078a030ad2 0xe544c083c11235 0x2754507851f1406 0x3ffc0e681d3016e)))))))) (q (q (q (q (q (q (q (w 0x7bc38440b780e2 0x74e6a98904839b 0x90c2e785c7190d 0x46721cac1e1039e) (w 0x38c44ad40b7816e 0x39240c888ea88a7 0x256c2f7804f039a 0xcf2346c90d12ba)) (q (w 0xdac0ba8fc50502 0x15741d18b630df6 0x17bc02781cc9007 0x3fc2446c90d12ba) (w 0x322449088ff05c2 0x67c446496d8db2 0x3ec401896d0d1a 0x23d2346c2870766))) (q (q (w 0x3254401896d9fe2 0x1a3448b895305c2 0x1a3614383b301f6 0x25e4537c6d91295) (w 0x1a361e0868d1507 0x5d46e98a5b0679 0xdb447589612052 0x13c2f790ef1646)) (q (w 0x24344ae892d1df2 0x383a52dc0fb1296 0x24ec4fc8ac38742 0x34606888e895e7) (w 0x24fa401d0ef1005 0x2b0e36c8a071586 0x15a41d08489239d 0x1b6449089fb127e)))) (q (q (q (w 0x15a42444ac39586 0x200c4bb890f12ea 0x296e5618a5a961b 0x23d44e882ef1fe1) (w 0x7cc40183a11646 0x254c4e6896f126e 0x3ec3468a5b122e 0x23aa346c3c10766)) (q (w 0xe1c1c6894b1006 0x2b0e07d8ee714b7 0x28ca068c38901a1 0x2b0c5bf80d1161a) (w 0x23d2068c0fb14b6 0x254c4b783891006 0xf041d980fb01a2 0x32c78e40d18d1a))) (q (q (w 0x7cc432876b140e 0x34bc2068c170fa2 0x1a3680c82ef009e 0x297c60d91b108a5) (w 0x27ea229c94b068e 0x12c4dc89e1197a 0x42408181f903ce 0x3202432c0cb1fe2)) (q (w 0x23ec47688fd1d56 0x1f443b588649587 0x2196174840d001e 0xe8437ec6fd1279) (w 0x3aac19b817506da 0x1b644bc4b0d868e 0x3aac1f48a1c964b 0x21944be43e9868e))))) (q (q (q (q (w 0x24bc30d85190322 0xe84370897511da 0x154437286f7068e 0x2c345924b5d8a4e) (w 0x3ec3578ac310ca 0x282a432cd2f0ede 0xf044be89ff07d2 0x2d744328b251d6a)) (q (w 0xf0406884530786 0x200c59243e98766 0x34422980fb07d2 0x2b0a1f4c3b30782) (w 0x160a432c8e91646 0x18d42f385691c2a 0x25e44ba89770992 0x15744018a330df6))) (q (q (w 0xe245bf876f10ca 0xdd41ff840114b6 0xecc07d845307d2 0x114c42f80d10782) (w 0x34606883c10766 0xfa617481f91fe1 0x292a1ffc0cb1a79 0x265c8d844019a72)) (q (w 0x2f22432c4510dfe 0x2194519cacf09e2 0x10064a5840112b6 0x342400781e30efd) (w 0xe240658ff10d06 0x27e44db88fd1412 0x1c02432c2ef1a5e 0x375443281a50196)))) (q (q (q (w 0x2196177876f009e 0x1f4465e876b0205 0x374c007810103c6 0x23d41c480cb1fe2) (w 0x21944e289b11392 0xf0c1d982ef0fc6 0x1bfc7f38d2f0ede 0x32c51a81088203)) (q (w 0x282c02785690892 0x27444ff8a1d1206 0x1bfc4cb8fe70202 0x28cc697876f08a2) (w 0x100407d880321a6 0x4061d983c101a2 0x3af457886a512f5 0xf0406884010a4e))) (q (q (w 0xeec448810106a6 0xff403880fb016e 0x12245ec897c8787 0xd4c1e189770ad2) (w 0x404487896f12ea 0xf0407d83fd0802 0x2dc1dd889101a2 0x261c359410180e2)) (q (w 0x6442ed868305d2 0x18d44bd892f12fa 0x1dc484a8bc911da 0x15445bf8e491496) (w 0x2f2c41e43c38dfe 0x10062288615055e 0x77c352c7b3063d 0x32c2bf8a471052)))))) (q (q (q (q (q (w 0x43ac47685411fc6 0x15a42008b8d1792 0x14641e18977033e 0x114c757896f12ea) (w 0x2244068810108a2 0x1c41d983bb0782 0x326c12440d1816e 0x1f443e9878d0efa)) (q (w 0x40602782ef080a 0x4060808fa31219 0xf0e47a83e9126d 0x405c0808953139a) (w 0x46042e78e490c42 0x383c1ba83a10dc2 0x3be2080c5271496 0x40d2200c375111a))) (q (q (w 0xe8c69784010d1a 0x3db44ad445386ea 0xc6c346480392b2 0x1dac41281091006) (w 0x102c60987d10faa 0x13c17790191a5e 0x15a40cf8e528637 0x281a346c95912b6)) (q (w 0x1f440f98e831c0e 0x13c177840b1826 0x21940cf91ae90cb 0x157437d86350d1a) (w 0x114c81b90190636 0x124345431ba02e 0x67c5488ff11826 0x3fe417781f30ad2)))) (q (q (q (w 0x27344e489d11396 0x254c4e289b1112e 0x1dbc376831b122e 0xe24392431b8202) (w 0x273447a81f308a7 0x46e2432c91712a6 0x4632200c4011fd6 0x1c943c688ff15ea)) (q (w 0xe842038c950fa2 0x227244bc04f06ea 0x2c8c3298c9508a6 0x2e3444b86f50dee) (w 0x2e346978401206a 0x30ba080c1010636 0x404432431b8196 0x2d42764101971a))) (q (q (w 0x163c2c58bd7093e 0x1c1c08485630182 0x1f343e88ab30ed6 0x10062a885270816) (w 0x162c26d91671495 0x1f3455987070ac6 0x2402432c5510a4e 0x225e47d88ed1dfa)) (q (w 0x21dc52a90650809 0x6042c785630e0e 0x154429382ef0802 0x13c8108519202e) (w 0x31445034401a06e 0x1f44559878d1a6e 0x1a341778da10f9a 0x1cf24c3d021009e))))) (q (q (q (q (w 0x24444cbc4c90ad2 0x405c4c3891d123e 0x100608084010ede 0x21962a888652391) (w 0x23fa4c3d1d111d5 0x35dc73a49b78db2 0x261c4db86d9127e 0x1c1c43b8a551afa)) (q (w 0x6040c8858f0ac6 0x1abc293855110ca 0xde444648658802 0x25644ad9139130e) (w 0x27ec69b8a06911b 0x12ec3e68ab30db2 0x67c809488d911a 0x100443286af111a))) (q (q (w 0x223676a8d3690cb 0x24744888dad123e 0x2ad4080840110ca 0x2dc03881011122) (w 0x3d9c4af410181a2 0x1df44c586b30d06 0x10143e887d30f1a 0x1c92200c5f505de)) (q (w 0x364c4fb886583d6 0x165c376840112c2 0x219449b4a358c6a 0x28d44a9886591ea) (w 0x3bc484a8af11792 0x392429385511496 0x78c341844e946b 0x304c706801b018a)))) (q (q (q (w 0x13242c68c110e02 0x26d445189f9033e 0x113e17785f5009e 0x4542157c2af12ed) (w 0x89437e866b155a 0x1f443e9878d0efa 0x304c20581df03d6 0x102e17785f5009e)) (q (w 0x47122c6cd5520f5 0x1a342058d2f0aba 0x1a2a205ca350ede 0x465439e87250996) (w 0x276a345c19f070e 0x1bb434589430742 0x27a445889bd0b2e 0x250c79691508d17))) (q (q (w 0x67c2b4868b03d6 0x102c4b089ff1416 0x256a205ca350ede 0x23f2345c959154a) (w 0x1a2c06588fb154a 0x1f543b588250212 0x1a2e69784070fa2 0x2f245c683750a82)) (q (w 0x1dbc027840b1c22 0x2acc4c4440b946a 0x1f342fd85c30e03 0xbbc69f8a91139e) (w 0xdd44324989833e 0x27447088b8d212a 0x27244e585691312 0x114451a840b12a6))))))) (q (q (q (q (q (q (w 0x249468891968817 0x239c5788bc91246 0x392470785270aa2 0x170c380881c90cb) (w 0x24947f38e890bf6 0x15a448b84510dfe 0x28cc380c91d123e 0x1464432891f033e)) (q (w 0x102e2058917123a 0x273a432cd951495 0x19ac432875f0802 0x383c52583750c6a) (w 0x2822200c52715e2 0x1e343be8b8f044a 0x1f343e887d31566 0xddc6d0844f0ebe))) (q (q (w 0xddc44642258d1a 0x113e4b089ff1416 0x27244e591351b41 0x1dbc227822512a6) (w 0x58c1098c58844b 0x14f405e80cb0e3a 0x1c1c6b58f1d1e32 0x1f04559876b06c2)) (q (w 0x29d474d87cd0fa2 0x228c4ac89f9033e 0x2b3205ec04f136a 0x28220b1cd530fee) (w 0x1f0c6f287051a82 0x58c3e687d11566 0x2234027865d0c1a 0x2f67088375017a)))) (q (q (q (w 0x4c40b1d09f0de5 0x1a3632e860d0d5e 0x18346ce8bc71ee5 0x1f348a489c88e3b) (w 0xdd43468a75017a 0x10043b782251c22 0x67c38040bd88a2 0x247448b8519123e)) (q (w 0x34543358dae844b 0x2bc448889231496 0x102c49282250a4e 0x15045e44225817a) (w 0x247c0cf85691d92 0x247428c8225059a 0x102c44880bd122e 0x34405b80710202))) (q (q (w 0x6440658ae0817b 0x2bcc1f488fa8203 0x3a52112c9fb12b2 0x2502166c44919b2) (w 0xb344af890107d2 0x40447f42cd8a32 0x146407482cd12ba 0x3a40804225844a)) (q (w 0x27fc4b089030a32 0xf0c4e84225844a 0x2a0c1128953139a 0x383c1d086e10c12) (w 0x1b941a385771c92 0x2ac44bd42258a4e 0xb364be897512f2 0x401c38387490975))))) (q (q (q (q (w 0x29843dc87cd10e2 0xf0c61c90208787 0xf0c166896e8787 0x1b82166c5510a4e) (w 0x56c11244018c12 0x56c16642258a4e 0xd1c20082251122 0x2dc03885270dca)) (q (w 0x46c2112c0bd01a2 0xa7614e90110db2 0x1dbc4e4891b1395 0x2acc3988d1e859b) (w 0x67c2b48e89103a 0x102e75590212026 0x25f2166c2cd12dd 0x27fc346ca0b1236))) (q (q (w 0xa7475582cd0816 0x2c8c496429d8ede 0x23ac0c2838d06ea 0x246c08088fc8817) (w 0x1c06541902101d2 0xa7475a8b8d0816 0x2bac401429d8ede 0x254c4ad819f20b2)) (q (w 0x3c4c504440b8ede 0x272c4fc8a071562 0x19ec7b2474988a2 0x358469b870513fa) (w 0x1d2453a87cd1566 0x297c227840b06ee 0x410a3a4c451068e 0x46bc0cf8a750f06)))) (q (q (q (w 0x102c1bb87010272 0x1e0e3b7823d089e 0x25644ad8dd11295 0x2ea410f8bd28fef) (w 0x3c6429e8c590d1e 0xd8468f8d6b0e0e 0x2acc215876b1b66 0x1f343e88a610f82)) (q (w 0x4e48d7819f14ea 0xb343fb83770e02 0x1d243c186af0ede 0x1c4112829d1122) (w 0x2f411e80d1016e 0xa7630a8e3a844b 0x256a215c0bd044a 0x13f48a8453da362))) (q (q (w 0x1a0c706468f8b4e 0x3ccc0cf84c90bb6 0x27244fc89ff13fa 0x3b0c504470187fa) (w 0x2edc74489ce8e93 0x20943a4819f0ad2 0x27bc3e687d51566 0x1fde7ab87cc8f07)) (q (w 0x282c50e8a750892 0xe1c380878313a2 0x297c29e868f0dfa 0x11441a38f891c8a) (w 0x200a29ec76f0c2a 0x252c0cf8731103a 0x1dbc4ac896112b6 0x291c83d468f859a)))))) (q (q (q (q (q (w 0x200e2d382030882 0x3ccc7be82111591 0x25d4401893b0e02 0x1c0622883fd13fe) (w 0x80c8a88a471139 0x246c074893d0202 0x1c043b782af0f06 0x2f2c67c883c855f)) (q (w 0x1a3430a8451055e 0x14f43b7868f0e02 0x188c1108d0e855f 0x41ec2bf858518b2) (w 0x26d44fc897513fa 0x282457c89768d1b 0xc4412868d154a 0x101c34587cd0faa))) (q (q (w 0x1564697876f059a 0x2f245c683750a82 0x14f41578e110e3a 0x21ac6b042af88a2) (w 0x14f64fc89fd14ea 0x12ec89c87490f99 0x358c1d58d2f1586 0x1e0c37e85a709fa)) (q (w 0xc847c48e450a7a 0xddc3b7861508a2 0x31641088f7c8977 0x27e44ba853d033e) (w 0x39dc504453d86ee 0x21c44f78d61127a 0x30e453087b90f9a 0x132439e45a792ee)))) (q (q (q (w 0x14f44cb85a68d17 0x102c1bb84bb059a 0xabc3b78451089e 0x30ec0258466859b) (w 0x3c6434485b51a1e 0x1f0c5d487050e0e 0x298455982a10ed6 0x1f343e8821f0442)) (q (w 0x27f40cf8a7518b2 0x26d445189f912ea 0x157447e42a193b2 0x25dc0748bc90202) (w 0x4067088375111a 0x61408082a11391 0x384438e8eb506ea 0x1dbc1578891059a))) (q (q (w 0x1c422882250856 0x2f605e80d1016e 0x2a5437d40d1a08e 0x1d0a0c2c5510203) (w 0x1dfc02584cd00da 0x103400781e70faa 0x64428c82e91fe2 0x42c51242258196)) (q (w 0x35647c48a1f044a 0x28044e989ed137e 0x25141ba80d108a2 0x241406581910742) (w 0x258c03880b70746 0x42e05e83c112fe 0x28947c487e1143d 0x2acc3988b5312fe))))) (q (q (q (q (w 0x101c39287cd03be 0x114450080b71ab2 0x1c4065819101a2 0x241408580bd12c6) (w 0x2dc1ba83a10746 0x2dc0688185017a 0x397c3d4410b817a 0x29441141858ad2)) (q (w 0xb9c265806d032e 0x1dfa036c19f0096 0x61418f81f703ce 0x1b422480cb033e) (w 0x3602036c5190ad2 0x287c224806d0fee 0x32c4bf8d591f12 0x258c4a289051a0e))) (q (q (w 0x2dc1ba83a10746 0x146422889ed137e 0x67c06889d31402 0x2f40858a0d00e2) (w 0x50c065896280db 0xdb44a28127071a 0x20a43ba83b31946 0x1c40cf85690afe)) (q (w 0x2946c08962814b 0x277c2bf882914aa 0x1b437b854120e6 0x42c506819f0ad2) (w 0x280428c80b70dda 0x1b605e89d300e2 0x41348cad044d 0x30e41af824b0486)))) (q (q (q (w 0x29843e0878d072a 0x1f4406280cd0cf6 0x7ac8cf8e3f0f9a 0x249c0278d7d05c2) (w 0x274c45a89bf00e2 0xddc1dd84511402 0x1b444880bd12c6 0x1cc47c4897e8003)) (q (w 0xba468a87cd143e 0x1144500807113de 0x258c1bb83bb01a2 0x40368891017a) (w 0x2f405b82230003 0xa1c1d6855701a2 0x29603680b707fa 0xad40e8804b1979))) (q (q (w 0x1c1478c81090206 0x1f04559876b06be 0x1c9460587cd0fa2 0x6441bb83bb0a32) (w 0x25141d589050196 0x27b44df8071014a 0x224405b8a0113a6 0x29605e896300da)) (q (w 0x358a085c3bb1119 0x289400089450aa2 0x42c50680a519a2 0x1b4448896306ee) (w 0x2dc0388a0101a2 0x4a47804001817a 0x29661c89fa80db 0x257a05bc6d5127d))))))))) (q (q (q (q (q (q (q (q (w 0xdcc1d98e471a26 0x52c5898b0703b2 0x184c1ba8c4b01b6 0x77c60f40bd8876) (w 0x1ae431a86450b5a 0x1e3434185dd0d66 0x3463e9877d0fa2 0x10ec5e6829f0b45)) (q (w 0x401c1e280d08287 0x1f34559814312be 0xff447583b11ba6 0x2594444837500e2) (w 0x40a448680010876 0xa7c58340d18d5e 0x34405e8e73075e 0x184c2bb83fd121a))) (q (q (w 0x1fa205ec0012266 0x1dc410280d183fa 0x1efc6774185979a 0xf040c2900710ee) (w 0x1abc05e8aa11296 0x44cc00080710dfe 0x138470091a8817b 0x44cc05e896103a3)) (q (w 0x345205ec0010a62 0x1e12111c75f1b5e 0x3be44758cc31c06 0x3f2c44883a10746) (w 0x422b8071121a 0x3be2112c6af06ea 0x1cc444888411986 0x25644a583c10786)))) (q (q (q (w 0x1a0c2e882251542 0x154429880710d5e 0x391c4af8d5f12ba 0x258205ec001017a) (w 0x2f600080bd189e 0x1b5c05e4225a05e 0x240ec8b06844f 0x312c06d814b06e6)) (q (w 0x16b20a5c43b0c26 0x1a0c2ee877d21f2 0x3fc451087d303be 0xec448381431ba6) (w 0x10ec1ba807107fa 0x52a0a1c2ef0002 0xe7c4a3919f0766 0x10ec62580c11176))) (q (q (w 0x52c14f83ae8297 0x24a40a18e73160e 0x184c05e83fd044e 0x2c6c81e8001044a) (w 0x1c405e800101f6 0x52e1018b068287 0x18745e586770011 0x64468884068487)) (q (w 0xdd40388243120e 0x288455089810782 0x50c11288bb030a 0x61611386ff0002) (w 0x90e30e814b075d 0x90c0c281d1144d 0xff40a18225044e 0x26da0a1c0010a62))))) (q (q (q (q (w 0x424c0c2c2ef1fe2 0xdd41d083a31f46 0x89636c8a1283a3 0x3fc47e142238446) (w 0x1abc177904f03e6 0x224411183ab206a 0x1c405e837503a2 0x42988143184a)) (q (w 0x74630e86e08287 0x357c00085310286 0x2c6c80a41438002 0x405e807101f6) (w 0x429881d10286 0x3ffa05ec0011abe 0x24920a1c00122f6 0x2f480941d185d2))) (q (q (w 0x2edc6ad8ea4817b 0x18646e582e312c2 0x22244aa84570b9e 0xb840f7856912a2) (w 0x209451c84950dc2 0x1f54559878d0efa 0x10343e687d10fa6 0xe8c77c88eb05c2)) (q (w 0x42c28a85691122 0xdd4486895912ba 0x2f4038819f0286 0x240a111c0010a56) (w 0x424c0c2894307fe 0x40820c2c3a10746 0xdd40c288910216 0x186481a8071033e)))) (q (q (q (w 0x88c00080bd0286 0x3014000852b0dc2 0x472780010a56 0x19400f8b06817b) (w 0x10ec23e84770162 0x50c05e8e0e803f 0x14ac309801e80cb 0x24743ca890e803f)) (q (w 0x2c641474185923e 0x5d43fd42239dbe 0xecc1dd889106da 0x27f2113c07101f6) (w 0x1f345598b8f0fc2 0x405c03882ef1522 0x89c81b8243a026 0x2f407d8455003e))) (q (q (w 0x1940008e2900e2 0x1412113c0011c8e 0x19a483b429f9012 0xf045378fbe8543) (w 0x115400f82430dfe 0xd4c7858065030a 0xff403880fb044e 0xd4c68580010a56)) (q (w 0x1c407d83fd044e 0x2032c0010a56 0x16a20c2c06520d2 0x14ac30e86e704ae) (w 0x1947ff8ea30876 0x89e000852b08aa 0x256c05e8e0f235d 0x90e05e82271c1e)))))) (q (q (q (q (q (w 0x40820c2c1851505 0x90c03882579b9e 0x39ca121c1850782 0x3a8c23b80611e6e) (w 0x383c121843b1c22 0x2f422a852b044e 0x18600080650c3a 0x6141e082572025)) (q (w 0x50c05e8e0f00e2 0x2f341278ea0817b 0x1940308b6f017a 0x8ac58b40618002) (w 0x2f2c5448ad680cb 0x467205ec8b70c2e 0x2bec493414380c2 0x89e0748a00830b))) (q (q (w 0x41ca121c061208d 0x2802127c6f71f2e 0x2a9212bc8910216 0x125426942af8a2a) (w 0x1ff428a85690b06 0xd6c0498b16856b 0x2a542d58afb0052 0x10ec2a885250a02)) (q (w 0xb3637b81428127 0x4242c1845508f5 0x77c3b58825179a 0x42a47f887d10faa) (w 0xe1c0cf843b05d2 0x209415a42e38196 0xb5c3d883c50e7e 0x3fc418f872505ce)))) (q (q (q (w 0x289432e85ad03be 0x32c6ac861705c6 0x42c44883a3120a 0x115c50085150ad2) (w 0x67c21d89ed116a 0x90c0498287141a 0xff407d80010286 0x1844b1838700e2)) (q (w 0x32c57e8d588217 0x42c16689df152a 0x67c376828712c6 0x50c1218093141a) (w 0xff403880fb0002 0xe8412b410b80c2 0xff407d8093141a 0x25144b18df100e2))) (q (q (w 0x90c0a180010216 0x42c4a28b1100c2 0x24e0a180610486 0x1c2085c0612089) (w 0x24c4bf83c11b9e 0x467c0c2424380c2 0x14040608963152a 0x28041218a0d0a4a)) (q (w 0x24c4bf83c10286 0x1840858a170876 0x1e344b941858002 0x17f43e88a25143e) (w 0x77c49384070c1e 0x2bf4697838d1606 0x15744ef8a9521d2 0x1bb40c290730aa2))))) (q (q (q (q (w 0x25fc1e080710286 0x42c50b843b0126 0x74a0c2c00100c2 0x298408087cd0756) (w 0x454450088911872 0x6144a283c100e2 0x25fc0a1810b142e 0x1c920c2c0610126)) (q (w 0x41cc4ef90e903be 0x10ec4b18df1030a 0x25fc1e0810b142e 0x1840a186ed0126) (w 0x211a000c0710002 0xe244b240618006 0x24e0fb831e80e3 0x2912038c39100e1))) (q (q (w 0x42e0ab815300ee 0x42ba0a1c26b06bd 0x616388870f0ae2 0x2e9c0e9c1790ae5) (w 0x78410a81d483ef 0x17a40f7824483c3 0x95e6f4857e8487 0xad631882cb0d4d)) (q (w 0x1bd4165c62d20f5 0xd6e38782cd9fd6 0x1bca1b9c62d1a69 0x15ba1cac6630abe) (w 0x19ec59a43af9036 0x16121d8c6b90b06 0xed44bb43c3899e 0xac5fb43c5931a)))) (q (q (q (w 0x25c79182fb09be 0xdb4099836b04e6 0x3a2402583ae87ff 0x129433485a2875f) (w 0x10ae33786f28817 0x2974202444f8aaa 0x11f617785f308f7 0x119224ac3ed0669)) (q (w 0x1f3420144bb99ea 0x1b9430e835289a7 0x1a2a26fc5310dc2 0x194c50a453d8ac6) (w 0x13b22abcd9514ae 0x19ec72a455f8946 0x9a43a745a78d6e 0xe561ca91668c8b))) (q (q (w 0x431c86846898de6 0xd6e1f6835a8d17 0x29a4521468d8746 0x1bf63318d648d1f) (w 0x101a0c2cbbb0309 0x86465e4701958e 0x254a39ec1cf0492 0x380c20247439dfa)) (q (w 0x61666081848e93 0x16602c82010059 0x128c253887f028e 0x1e404b8305055a) (w 0x9cc13c8d350266 0x222c1b5836d1626 0x3a457042ad80f6 0x33f432989428e9f))))))) (q (q (q (q (q (q (w 0x2a40a9475f9b36 0x10b402c477182ae 0x1e0e77585aa8eff 0x1e161c6838711d5) (w 0x1e563c291611259 0x1c42156c2ad1219 0x1fa61f687b995ce 0xa161428077012d)) (q (w 0x25843fbc52702b5 0x186c81e47fb92b6 0x1ff471d82ec8ffb 0x1fdc4be42ed8ff6) (w 0x41bc4ac47f792ee 0x1ff6400895312be 0x3ddc359481b8f9a 0x29241ec2e91986))) (q (q (w 0x19ec74f40a58db2 0x3e8438788658ac6 0x3a4569886b8766 0x223649b89411276) (w 0x1c3c1d980a52265 0x29843be883d0cf6 0xba420687cd0fa6 0x173c3048615111a)) (q (w 0xff407d8e3b09be 0x38c2052cff516c2 0x3ada41ec91f06a6 0x18547fd488d8f46) (w 0x2b444f7489d9c76 0x38ec30a8f309223 0x25924c4cff31237 0x20f44c48a0f113a)))) (q (q (q (w 0x20f61fe80fb233a 0x15244ec6d712b1 0x160c173800d08b2 0x3b7c08181071aea) (w 0x295439788250a16 0x218443488671002 0x32d2006c515033e 0x1df428385630af2)) (q (w 0x338c00645799002 0x3607483bf077a 0x2074083845f0b05 0x20244008e9f0e5e) (w 0x19ec34c850712be 0x3e8438789530ac6 0x3a41d9819f1c52 0x15e4377445f8a2a))) (q (q (w 0x191c17487cd0fa6 0x3422f89612152 0x227407485150dae 0x1b5c677400d8766) (w 0x67c20387cd14c2 0x1124510400d801a 0x27542b186990a16 0xecc7148fa10e1e)) (q (w 0x21867d98a268af3 0x2f2c42486771576 0xed44488ffb0c2a 0x67c56a8a028cef) (w 0x24a44b2867716c2 0x20f48ce8b61001a 0x343eb8946801b 0x2a5450b400d9faa))))) (q (q (q (q (w 0x40233bc9630db2 0x4061da88910746 0x2f2451282271221 0x4e437689df0202) (w 0x25fc4b186d9142e 0x39fa080c00d128a 0x112466d42278c6a 0x257c0748c390a32)) (q (w 0x137c200895312b2 0x258241ec0fb0a4e 0x256462182e9072a 0x243441e895b033e) (w 0x15741da86f307fa 0x284c28c8eb6872b 0x149c26f8401139a 0x1ef43d186d9140e))) (q (q (w 0x3ec80f80e91872 0x1574344483d87fa 0x310c17490148d13 0x20f40cf86892042) (w 0x45e41ca9035076a 0x4042ae8b8d1122 0x1df42d34395801a 0x25bc0cf87d30992)) (q (w 0x143c29589771dbe 0x25f43708e3b05d2 0x1bcc31a8bc90c2a 0x27cc4a58b250b4f) (w 0x4e47658395121e 0xe5600681010dda 0x24ec344c19f15a9 0x20f630a8e3b127a)))) (q (q (q (w 0x20f4433c6d9127d 0x2e345b88891076a 0xe54497890b125a 0x1aea006c00d0202) (w 0x14e2080c4c90bb6 0x1a1450f40bd817a 0x12c7c486b7197a 0x27b44e984510992)) (q (w 0x2c241caca01137e 0x79c18e81030212 0xc76500851503be 0x2c5c11581fd03b9) (w 0x99c0608501088a 0x3c18e8223172a 0x3ec5008515017a 0x1dac0cf82e90aba))) (q (q (w 0x42a43e9877d0fa2 0x2f65068963070e 0x14ec39088110a99 0x67c28f8e89181a) (w 0x88c57e89d28447 0x2f431a863b0c92 0x283485487d5104a 0x4e45e48a252182)) (q (w 0x157437689bf13da 0x258c7f68963070e 0x344938945233a 0x42a42ed8e04817b) (w 0x25844af84c905d2 0x404510422392a6 0x1f4c3be86d713aa 0x88c81e82e92152)))))) (q (q (q (q (q (w 0x3e2456c884f0203 0x18545e5905f16c2 0x297c7188b6f01f6 0x38c480e431d868e) (w 0x3405e831d068e 0x42a47018a98863b 0x254c4b0895d0a73 0x114478981008a77)) (q (w 0x297c5b7831d16c2 0x40600680bd068e 0x192c51386431431 0xd1c0808eaf14be) (w 0x40680080bd001a 0x18545e58ad91615 0x2f448580b7068e 0x4044a380fb001a))) (q (q (w 0x1aec264885e816f 0x42a411187d30efa 0x18d480b82e92026 0x39642ae8e310de6) (w 0x406371861d0b9e 0x1c3c38683b30a79 0x1124721867b0447 0x24f449d86350992)) (q (w 0x24dc2ae8e310de6 0x187408089431282 0x1b94371850f0b9e 0xd1c7578eb51cb2) (w 0x1bca080c68d227e 0x157481a82a18542 0x2f405b8101121a 0x2194388400d801a)))) (q (q (q (w 0x32c7c840b78e1e 0x12f44ff87fb01d2 0x186c30e860913a2 0x1b5c47540bd8fee) (w 0x101a18ec00d0203 0x227436b845f1036 0x143c71484511dc6 0x40c41c8819f159e)) (q (w 0xbb418e8fc91e62 0x34a42bc431da33a 0x280c3a780e91f2a 0x56c4b2850f0196) (w 0xc744c08907144e 0x467400682ed033e 0xc764db88ea85db 0x117e47e8e3b0c2a))) (q (q (w 0x252a052c1910149 0x38ec30a897907d2 0x117c052892f12ee 0x4060808906814b) (w 0x191c8548a730ddd 0x12f61c8854b0fae 0x25940658f951405 0xe3485487d10ed6)) (q (w 0x40425e89471302 0x348ce82ed014a 0x28948d58a0c814b 0xbb63088fec8203) (w 0x285c0ef8b5513a5 0x287c36c831f1f22 0xecc3b18b470f4e 0x3a428a874f1f2a))))) (q (q (q (q (w 0x258c06582ed1402 0xe344bf8a250202 0x972080c9050322 0x43047f6425d83fa) (w 0x1a043a642ed92c6 0x1c7c3ec821d04da 0x15bc1de88151026 0x35bc1d7804501c2)) (q (w 0x3a2417481090206 0x303451d85450a3e 0x20943e981910a3e 0x1f443b58f950faa) (w 0x280210ec38d2152 0x1dac4b180cb1f2a 0xbb450690a90fa2 0x25fc482838d0202))) (q (q (w 0x406052800d128a 0x9b632e909f1791 0x186c0ad88eb136e 0x158c55342ed9206) (w 0x1d3c0818fa10ec2 0x32c074850f075f 0x3a47c88a08897b 0x282c4fc89cb08d6)) (q (w 0x18543708e3b0a56 0x2f471d91ae88d7 0x6443fd80cb08d6 0x11ae13689fe817b) (w 0x32c0748191075d 0x11ac13689610a7b 0x11ae30a86e10a1e 0x25844ff876f0a79)))) (q (q (q (w 0x15be2bb861b0c3a 0x2d1c2b18ed112bd 0x171a2bcc3b31f42 0x15e43fe832b0d32) (w 0x3a42288a611002 0x87c70d432b92a6 0x1d042b1895f0e36 0xef41df8fa1168e)) (q (w 0x25444aa88890766 0x18a409e82908af3 0x2024348816b0c7a 0x1c8c2b5850b1d3e) (w 0x1c9c38f81df107e 0x3b3c108821f04be 0x32407485d50892 0x3f6469a416b8186))) (q (q (w 0x5ac4af8699178e 0x15e420182d305ae 0x32406180410096 0x1e643e68f95020e) (w 0x254c4ae832b0ec2 0x14f4444895512a2 0x64437f902101d2 0x14ac228850f08d6)) (q (w 0x5ae1c6856f0dc2 0x5ac4b0853d13fd 0x2f42b786e10a1e 0x56c1368b2482d7) (w 0x5ac4be894b0c36 0x143c29e893a82d7 0x24b4497894302b6 0x40400682ed02d6)))))))) (q (q (q (q (w 0x27402a416b814a 0x3e8441285631d12 0x3c3ea83bd077e 0x23ac8548c4d15a6) (w 0x23ec07485150f2a 0x23b422f82e9033e 0x40400688f711d2 0x3a41d7409d82d6)) (q (w 0x27e414e901e84bf 0x27248bd89fa84db 0x32c136821d07d2 0x256445189d9136a) (w 0x21ac3fe84d2843b 0x9b64a9895f0a32 0x32c12f851910bd 0x10042e7861504da))) (q (q (w 0x9b617481910dc2 0x149c4ad80cb04bd 0x9b2148c1910a1e 0x89a136c6e10c3a) (w 0x158c33d86f31f42 0x30347448e550a82 0x1f544a988250992 0x14ac14890a90a7a)) (q (w 0xba410e826d0a1e 0x24da10ec1910dfe 0x143c28c86e10c3a 0x24ec49680cb04be) (w 0x169a10ec191043a 0x77c4bc8a471fc6 0x252c1748ff107d2 0x2743ca821d125e)))) (q (q (w 0x34052810102d6 0x147c64b8e54813b 0x12f437240a58992 0x64448e8353121a) (w 0x274493890f11ce 0x27600683fd01f6 0x2e9a080cf730a19 0x1e7414782670fd2)) (q (w 0xba40fc831f0f5e 0x2d6454a8a25142e 0x292c37b8635075a 0x25141c683fd0aa2) (w 0x46920b5c963120a 0x2944387869720e6 0x21d99a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(6,77075367387525082530512921),(7,217897094172643672122158424069),(9,139653010686105),(15,9187509983536232071320),(16,138550008258604),(19,623994323982972075288208711813),(21,4219248810406530747288944932692101),(40,9740061028098951421956),(41,9740205143287027277828),(42,193140408490553001469529890820),(44,59243748495756043683463301),(48,89070643503128),(50,9150409312211687211128),(51,900812295256481924),(52,900812294652502148),(54,11584834533905108557853),(55,742798178566701107933872422941),(56,138542827675677),(61,102815948365981),(63,1121522215793533081),(65,300845505733192607123278528083850012336273),(66,75264118804708954087825541),(73,11363464594522804224005),(74,13614192579538177155113),(75,95668115996806),(78,77075736389960551132102681),(79,111225344864159679268397065),(82,61149660100360945858336302617518669849),(91,631406847849362321011213000729),(94,2843689419943891626084205348563565796533706777),(95,1950072933779144723),(104,1031433727417557124),(106,55617007930405251917725829),(119,10256632915856673923090),(120,227060358823991),(121,10256777044239291965458),(123,855785096552366232),(124,12215107735),(128,1085496168627871949),(133,544750443698950701151732007046),(134,123151275597849),(135,136905372786913),(137,455615133428830169469295992983),(140,136897721016344),(152,9187509996181823291488),(155,57733144700127760042066060),(157,11806353092076256993309),(159,106389051190798418794749973),(160,7010591510957521100953),(161,11584834534455804010531),(164,1080978822957408400),(165,1044961021121634473),(168,2064632),(173,136905372663977),(176,210015244001311),(177,1139540463667945689),(178,84628054283725385901481992),(181,42374274429360185636611083825618362388),(183,7969822189595405746312),(186,10403119255),(187,72542928694232192385818678),(189,101167352037535),(194,631422266118201465453187170438),(197,84628386437721347741392904),(198,123616244075262640916799494),(202,11806425149670160572433),(203,106389051217824415410790417),(206,84628386437713650757320721),(210,72544035579957352780800028),(228,37222765357876624705280241754222755976),(230,257522055946651336867326459912),(231,10920940892388331905032),(232,8855193795855399624744),(233,15034212507),(234,15237276342003666550819),(240,15237474508084322050083),(250,89464348029139843910148101),(251,9408848406516499669162),(261,125355869667493),(263,869298094726373530),(270,631425893744305094180845355128),(273,5172603742545609267937878645112857),(274,126459138850869),(276,1040457421158686884),(278,1121523314097201315),(283,819750800968704162),(284,1035923583082487970),(285,1035927981531652258),(287,11275313192),(288,9334917254004850884672),(289,89464680070533170950643750),(295,1139547057784463480),(299,10367507070271844188192),(300,1630311),(302,70126146975193350909771939),(303,77072268019232989067288596),(314,16644964464),(315,1058441031329284259),(317,2109610787560398836092710112460808),(320,128654404575399),(322,39216972425023949057494210953050562694),(328,5172631008658507958288139203878937),(330,217897094246408121622296969224),(335,1945606721976852550),(336,1139536614571442216),(340,8892177417026584002700),(342,57430913249734849200554024),(343,106390158035981836828803097),(345,1612345848115896367),(346,131957436235947),(347,13208364209916567085103),(350,130870278536229392593797158),(357,16040960204),(358,16980500668),(359,17114194087),(366,13577312601638340780073),(369,2587198175076797410620680341278113068088533017),(378,2271823009066154195719340926566406),(380,869292046472691846),(381,1085464828586475654),(383,1085464828318040198),(388,13208332683068834390054),(389,71636418769958504596865160),(395,4868352767089857845237123508388004),(396,594269254196203549972615200912),(397,217895582757038166813796671496),(398,15302098972),(407,138548934516764),(413,69822587350213336656715910),(429,1148557005818388663),(434,6369142134200515191263295030386714),(440,15827770339337037340745),(441,131407545991220),(445,102258943959069),(458,18481307915931341915468633668500176697580092549398042987536388),(459,1135012669683114037),(472,500954135311920854818591356039379395412000),(481,106389641527147773028466705),(482,8264979114614571147327),(490,2555863408085367002833756348465158),(492,869299743993495686),(493,614073876456585538401729577080),(500,34155880939179279372230681),(511,40047151737463380605491981533901267068),(512,136904701575337),(517,139103792046285),(526,58337570702943275355152518),(533,139102986543277),(537,1459208065542299652),(538,1459221259950268420),(540,132506722279625),(549,487302628425351562695454515688255405555718),(550,3763460089245669244944),(551,139103322087597),(552,1638599),(553,2398355981898612973593),(554,1884359),(557,794791661212995920788770365481),(566,130855911088294),(573,36573843362462369619345456),(574,36574175403855696391274537),(578,1139541013222129728),(579,14942340130748496445506),(580,279803768797938281252567457817),(582,100067035119783),(583,140203639013566),(584,72846488535441619977429126),(586,1148520721666203814),(594,16980222149),(596,106390158108042179981795401),(598,900812292034994279),(599,8707800064226497896588),(600,309519165776071229247465103401),(605,2109588498292167009418566680363016),(607,1139547057784029212),(608,1860047126223708198),(616,12396644407632368042000),(619,9335137999664684048585),(623,9187491969137320050840),(628,1080987069898653896),(629,1008921229187940496),(630,1080978823225868432),(631,1080987069898653840),(657,109961364316249),(665,7969822190145161535621),(668,279804977834438360324469268505),(669,4868342865984184977001417315557401),(670,631376019613601695081764724761),(671,1932095923363209242),(683,139104126632036),(687,1080994216724201616),(695,42374193262566642270117896510243053593),(697,15034212510),(698,17047478430),(701,108203546837467422882455593),(710,1139536614571737276),(720,990910678767444101),(741,9187550532425552830630),(745,1080990369707925609),(754,83571004678233),(757,1582208708279871308746537518120969),(770,72846303856306410151551112),(789,15495773987504701005869),(802,1022571720197425513278413840422),(825,1135039063399366828),(827,139104865853560),(828,31435650307131915578294289),(836,29319661151891647615131673),(837,139104127590625),(839,15237506058024617697321),(841,15053110678730052517934),(848,140203504681135),(850,1950091627557322772),(851,1080995317913796782),(852,1144046262788374702),(853,15237474527328661594185),(854,1144045712696983726),(885,1121528812863422633),(894,139104395993293),(896,240188780772721979184090939424),(900,257511175429739808273889230856),(907,22972247214591635689095172),(908,14352044320389790793794),(909,14499438098204019703812),(910,9335174030110903541958),(911,14647012050793696116740),(913,14610172612439680614406),(914,19647332235247981189898265),(916,3088713),(917,13023824702788266934294),(918,3481897),(919,3547417),(920,1860034479021023257),(923,3252489),(924,3285257),(925,2760969),(926,27038940069582819687243708848268124998504821096452),(927,14351918195407746891782),(928,14462598659850004201478),(929,60450091401854050543935513),(930,14794640053176776130566),(931,1860000941231734803),(932,1661864000788856880),(933,126940679326662691903455254),(935,26599578044244082919940116),(936,1878052727834763290),(937,797232802361991302),(938,3219733),(939,75264155698216344906809512),(941,3252503),(943,139104126631980),(946,84931208228988104170799129),(948,3514649),(949,3449113),(950,864793393506000949),(951,123158724812825),(952,8117414155484147122321),(953,3416349),(954,3547421),(955,3481929),(956,3481959),(958,3481969),(959,52292277364442094474666053),(960,12101532535098593320967),(961,125907236135076),(962,85766269542445),(963,196819561537543),(966,3449129),(967,2531625),(969,3547433),(970,94568469504061),(973,3416365),(974,3481901),(975,3547437),(976,3514697),(977,3514711),(978,3416379),(979,3416373),(981,1265544484197007380),(982,3449141),(985,3547445),(986,227052842434582),(988,140200484503707),(991,3547447),(992,3383611),(993,3449161),(995,3547451),(996,8301940162809621061767),(997,401132468977764085492573405188),(1003,11543748652),(1004,14499618272979467206722),(1006,3252549),(1007,11990680904179520684036),(1008,1720444884228038718),(1009,1035937876733206633),(1013,631417430230437543553942159494),(1014,1148547663124029610),(1016,9408708775686396371078),(1017,15705145479),(1018,14610298737421724516418),(1020,15637995689),(1021,1121489223464779828),(1023,1139536613564973213),(1024,3383639),(1025,1139547610291740841),(1027,109962035494984),(1029,92369849450536),(1030,139648849444990),(1036,125355198283876),(1042,3514721),(1043,89070911914012),(1045,3416421),(1046,51509167028039284333773623038140612612),(1047,3449191),(1048,126454709911654),(1051,10872717398),(1053,2515288693821595319438654726225964),(1059,89070643478552),(1060,138549337817212),(1063,123156175028320),(1065,3088753),(1066,131952268050544),(1070,4464621025928092917792),(1071,125357747929141),(1072,1135037413594202224),(1073,309517654397539374763851620377),(1075,125355868725292),(1078,55617303037778584380014728),(1087,62870636635070970534658181),(1088,415961757322706005379592093700),(1094,15827770334388765138966),(1096,1523770),(1099,69519949945285684618297369),(1104,1148521271623344298),(1107,56826413392396192471875724),(1118,1031445275443667077),(1130,1135035763789889564),(1143,1135012671696379957),(1148,128656551936028),(1162,2576128492272046993798200480104454),(1165,136904298537085),(1176,16980074669),(1180,869299193969451174),(1195,1139516821349032090),(1204,837769594772398143),(1206,495223166477740990227697401881),(1209,89464680079549716725309476),(1218,1148547113099509926),(1219,1139472281865912348),(1221,89464679944441726964629529),(1226,2892105),(1231,128657692524572),(1243,125354794983452),(1249,1139531665762648237),(1251,1134996177076527228),(1262,8117414157133615825029),(1263,1117014211945234460),(1265,106389641527147773028442129),(1267,11806425167262682415121),(1269,1121522216062230676),(1271,11806425149670294986797),(1273,995395581528948764),(1275,1067479014090604588),(1304,812122821726079750340384202820),(1305,139104932995301),(1307,41210449367518525230849456903348486244),(1308,106389051204313617468227613),(1309,106389641527145573267013661),(1310,12618009843965538787359),(1311,13208377720715449131055),(1312,12618009843414642122777),(1313,13208364209916567019561),(1315,9335174026812233949348),(1316,628911623518638018466926559257),(1317,16980476129),(1318,2150158270771006118228631549427716),(1319,864796144299327633),(1320,9408699769036830245020),(1321,1148550411030429768),(1322,3547457),(1324,1582191373794258791636246970105860),(1328,3383607),(1329,36574175444402937182822429),(1330,1144053404110143532),(1331,255035295425023585710525194272),(1332,3383655),(1333,16711614617),(1334,16711606425),(1336,3416445),(1339,15237406969484752117785),(1340,1121528813735747748),(1341,136905372475561),(1342,9187564026181668372520),(1343,1013416030708703366),(1344,631407757495534894384887865478),(1346,136904768495769),(1347,1013405584475758726),(1349,11400484168065083408392),(1350,10367534091869339967561),(1351,1139540462862295213),(1352,11806353092076257017881),(1353,16979435581),(1354,1139547061073256568),(1355,3449175),(1357,572008833682432038),(1358,139104060145821),(1359,1139536612423999645),(1361,11806208974138462412825),(1364,9335110950025614958756),(1365,1071983720276500646),(1366,129757741818020),(1367,3449209),(1369,3383679),(1371,13422764104),(1372,129757741351045),(1374,1144051209113960601),(1375,38387564223370525569056809),(1376,129757741351061),(1378,2892097),(1379,11843246596168608317472),(1381,136904701681848),(1383,136905372770520),(1385,2398355985748178763798),(1387,127558718529700),(1389,2150158270771006118235229424582662),(1390,500914421643819640010762882085025894088710),(1391,2547993),(1393,1720444882952609847),(1394,8560118009301034098824),(1395,14966554779),(1396,2548009),(1397,3137889),(1398,38387453493361539474456656),(1399,1121522215793655977),(1400,136904701681880),(1403,72846340790327503503016072),(1407,837758599991664701),(1408,105563988983872),(1409,129757943210185),(1410,1121523864054464665),(1411,127558718398628),(1412,125907571646628),(1415,1121522214787023001),(1416,139103590383789),(1417,10872717364),(1418,7416419867933875028104),(1419,136350314561656),(1422,139104395731117),(1423,36574175403855696391118880),(1424,139103590424749),(1426,125356539822133),(1427,1148524020469555354),(1428,76473745438469347396001926),(1429,1860056472475148375),(1430,101167351906343),(1431,8560158545546373832840),(1432,869295345141883030),(1433,828762948092846230),(1434,140203706007647),(1435,7010591510957722460310),(1436,140203706032311),(1437,9187491964736656031880),(1438,55617340003330373889319048),(1439,136904768561336),(1440,1148524020201087126),(1441,36573843362462369485029408),(1442,36574175336292354722398233),(1443,140203907670206),(1444,136904768299161),(1445,8523427186985137283208),(1446,9335137996364538290345),(1447,16980475997),(1448,16979435613),(1451,1139537714687090857),(1453,139102986444973),(1455,1085473624947933318),(1456,138550008356925),(1458,9187307297360724541576),(1459,9298023787845046935576),(1460,7010586999660439797894),(1461,136902688121001),(1462,1148524020670529670),(1463,136902688047273),(1465,66526963769396),(1466,864757655418904640),(1467,139102986444957),(1468,16980123805),(1469,8302025743848334500000),(1470,1031445275444060308),(1471,1139534405145436213),(1472,136905372664009),(1473,7969714102104837243016),(1474,136902687924377),(1475,1148521271623278762),(1476,1148520721666203798),(1477,139102986395805),(1478,16980074653),(1479,1720444883154165822),(1480,76473450493251442659688617),(1481,1148522920890466438),(1482,19647258416743740181053460),(1483,16980484269),(1484,7140004939524117465482027539824672),(1485,16980344941),(1487,139102986403949),(1488,111225861386506744732852297),(1489,136903694753945),(1490,846779546565075101),(1491,1148520721598988442),(1492,1396185707433091094),(1493,19647000139802112772251668),(1497,1744450650320982405170890815881220),(1498,51509674140279809521464314399241142276),(1500,140203236270255),(1501,1148522920622030982),(1502,1085496718383685828),(1503,1062976521021759651),(1504,1085496718383702182),(1505,11806488200064943972400),(1506,8523265057397478129798),(1507,1085496718383702214),(1508,139104396026076),(1509,127558718136453),(1510,127008962584740),(1511,139103724937417),(1512,70126146975189502417502341),(1514,869299193029795985),(1515,1139547610023493780),(1516,136905372770488),(1517,89464311009554755215458312),(1518,855786744947376279),(1519,31133566376633007266406436),(1521,8523427187535362990246),(1522,1396172513494884393),(1523,1693419987324706841),(1524,812122821504678280811744927752),(1525,1693419986854944809),(1526,9335110950025413558412),(1527,2629913),(1528,1044961021121560709),(1529,36573843362444225194147860),(1530,1396148323769245737),(1531,71334187369106840803901597),(1532,125907840114851),(1534,66498484090646673965162644),(1535,1062976521021759652),(1537,84628386370159656615223316),(1538,136904567357641),(1539,2048741269480400219812491260272662),(1540,2292130184724847454198364400459796),(1541,11806208975238712238105),(1542,106389641527147773028802592),(1543,2695489),(1546,1085497268072390820),(1547,257511175429753319072771342344),(1548,299612925157436709688140177437),(1549,1040435979876753577),(1550,1053944579265757355),(1552,136902688047257),(1553,71334187369105191335133341),(1554,136904701575369),(1555,1445712109395959849),(1556,16711491737),(1557,16711688345),(1558,13208364209916567281737),(1559,217895582757038166813528195080),(1560,2048741265551575773503484044935176),(1561,299615645498785259636723654688),(1562,106389641527147772021833753),(1563,106389051208817216625811481),(1564,1396163717401862169),(1565,1582191373794443236556237485244420),(1567,1080952981279645808),(1568,1445703313302937625),(1570,13208440776058034790470),(1571,17046683769),(1572,812120101421584147896101642248),(1574,217897094172621145327458762760),(1577,139654889193525),(1578,17046683773),(1579,17047715966),(1580,2398355985748178812960),(1581,10957861432924001845286),(1582,217903743338447527280149446664),(1583,1143983581094944841),(1584,92369782481033),(1585,139104395952333),(1586,2292167330180429690707703436443670),(1587,1481735960357691462),(1588,1148550411701772486),(1589,1540314091594899526),(1590,66497856833785376866992273),(1591,12618009845614873600070),(1593,1062977070777573509),(1594,131403183644834),(1595,837765198806908986),(1596,139104396026057),(1597,111225344855152483302449200),(1598,20771479616322655426023469252228661254),(1599,62870636635070971071570060),(1601,869299743725060230),(1602,869292046204256390),(1603,1117019164847710249),(1604,1026913077574344741),(1605,616552477171720317420596076678),(1606,855785096551391255),(1607,1062977070777532485),(1608,9408924974308643963053),(1609,9408708775136103604384),(1612,140203505017022),(1614,140203639267518),(1615,8412471985915394564120),(1616,140203907702974),(1617,1058450378654703789),(1618,1058450378587480221),(1620,210564597743704),(1621,89464348038150891455676424),(1623,6789181034780523896965),(1624,837701420219310103),(1625,1396163716931960857),(1627,12617996333166656675865),(1628,136904567169193),(1629,9408708773487305949344),(1630,1764762774112797123438590556241924),(1631,1121523864054538393),(1633,111225344864159682825560109),(1634,1148547113166889158),(1635,1396149973036687401),(1636,89464237222574612355031048),(1637,8855234388183685071007),(1638,136905372786904),(1639,138542827675707),(1640,1139547061341356152),(1641,13614165527149926465544),(1642,2292179711696774707165239630397465),(1643,111225344855152482161369129),(1644,1616840650576674838),(1646,314463368523481624088825462792),(1647,106179065807071620372715647736749119029252),(1648,17114316895),(1650,99136086609449551411879961),(1651,257522660298858163390787141668),(1652,31133566376633007266439209),(1653,13577871053491303743536),(1654,136905372786872),(1656,2150098839976533167854894152990724),(1657,2292174757820739162940200003551238),(1659,97020134343202075430125576),(1661,2695465),(1662,1139541013557018668),(1663,742796666782169733297973993489),(1664,89464679944432381115793433),(1665,2150175607069896720337866078683142),(1666,1139543211641413805),(1670,99139259480963673854910532),(1675,3800358072197025439769),(1676,1080995317913796785),(1677,16644866100),(1678,9372026982013452738758),(1680,139104060407869),(1681,1121526065091354788),(1683,3023201),(1685,1265563178243907606),(1686,128656552149046),(1687,1008892082800304153),(1688,101167352037528),(1689,1080995318115123374),(1690,15705145396),(1691,14093884482798926438459),(1692,139104127590452),(1694,2398315445104255696916),(1697,15302066200),(1698,11400556238304780255240),(1699,128656552230976),(1700,136904768495799),(1701,89464347903039054343880729),(1702,869290396399935622),(1703,224496517633718386492145986908729745885438107503951876),(1704,17114316911),(1705,11806488200064876650521),(1706,1139539913710731452),(1707,38387564232380474274070576),(1710,1720444884228038750),(1711,136904567431369),(1712,14093884491596093202491),(1713,1139536614571606189),(1715,128656552034344),(1720,628950013407439410043406385326),(1721,1720480069539733607),(1722,1585320401054588960),(1723,1139541005369638956),(1724,7121204404911619604625),(1727,10920940892388331929605),(1728,11806353092076257058845),(1729,131956697178224),(1730,1121522215793066036),(1731,9335119980316492922924),(1732,864785694038827049),(1733,108210298985310097554989097),(1734,1139541011544252468),(1735,139104127131700),(1736,104465954168855),(1739,1139541005369638964),(1740,131957100478576),(1741,139104127131760),(1742,1139543212379906244),(1743,89464347776934416151093256),(1745,138554170245244),(1746,1396148323769114649),(1748,89464347821974261319671843),(1749,1860035030454681622),(1755,130857387237542),(1758,1071984270166646947),(1759,132507057823948),(1760,71946574860353840919886549875855400968),(1761,140203907703006),(1762,10920972448372451778596),(1763,119686534117683002794442758),(1764,4058752127205418278919),(1767,4685909891718998056985),(1768,4685909891718796730393),(1769,96718234826097956214775833),(1771,869298635421351964),(1772,31133086873886977576714262),(1773,1860109247556804678),(1775,8560329690579020873893),(1776,8560329690579020873890),(1777,1720444884026662999),(1779,102262970523709),(1780,2892057),(1781,38387564232380474274332752),(1782,17114579055),(1783,31133308239327159508197417),(1785,2576145827663652890332513010057222),(1787,84628054184646193965113349),(1788,11474370266987869290534),(1789,33249297426078882578489385),(1791,136903694753975),(1793,3023169),(1794,11843318661460032880688),(1796,11806353092076257116191),(1797,11806353092076122857503),(1798,279807698175818435469571915808),(1799,16980385980),(1800,139104396026044),(1801,299612925157369155694736310301),(1803,2089268948069116113408595908100121),(1804,1860043827621445670),(1805,255046177048825342514161827862),(1806,125905692565638),(1807,31132238211059700178690080),(1808,1860056471602651198),(1809,84628386437707053687554068),(1810,1265559879641776150),(1812,16712081609),(1813,28413003779731519931858964),(1814,16712007833),(1815,15238159079970586419241),(1816,16711950520),(1817,17047478433),(1819,93393688858179925933588505),(1821,16712007905),(1822,26598397344520481106198536),(1824,77077876514076959710912703),(1825,34156213174255431560331334),(1827,16711999689),(1828,139103321940125),(1829,111225344864155832655675433),(1830,136904567234713),(1831,16711753897),(1832,17113669727),(1834,631421354700875721686137569312),(1835,34156213156240481751449648),(1836,136904701313193),(1837,140203706286303),(1838,17114710240),(1840,314467903397424396375348027424),(1841,77076142272404161911980166),(1842,84628386370166254490329113),(1843,129757943210201),(1844,1860047126223708230),(1846,65289263105101471140708485),(1847,14130750952647586144329),(1848,31435871654545605177712678),(1849,136905037226185),(1852,1481744757524586566),(1853,272378244514519280773090558020),(1854,1139514072368521268),(1856,89464347812967062064930824),(1857,69952732866675862573834055676009324552),(1859,1116981778298609784),(1860,106389641527148872540430368),(1861,631417430230437543553942134918),(1862,15975348768584749072392),(1864,26599578080260235085398024),(1865,1481732661755559958),(1867,812122821726039217393512292360),(1868,34155954825249611298766895),(1871,272378244514546306219145355289),(1872,1040457419346722981),(1873,8449581673792694198408),(1875,279804976543085203773632880678),(1876,65289410742128095838478472),(1877,136904701305001),(1878,136904567095465),(1879,136904567087273),(1880,1148519072331473055),(1882,136905372393641),(1884,1067482317055287450),(1885,29319919527920164951162950),(1887,1121523316177961144),(1888,136904566972569),(1890,1139529466135158937),(1891,38387564223371075928965168),(1894,1148554810352263366),(1895,3800421132487614578713),(1897,9187564039926101622977),(1899,15975276702193544249352),(1901,695756458033213471552994615304),(1902,869299194036617249),(1903,11806353092076122800153),(1904,12618036868861905264713),(1905,1148550411634647238),(1906,1459221259950268425),(1907,139100770697260),(1908,8707908133023556337716),(1909,15906676909),(1910,1139543212245229737),(1913,106390158035981287140491293),(1914,106389641527148872808988745),(1915,1040432130579177622),(1916,1139514622123343916),(1917,9408924972660920221830),(1918,3800421132487614603289),(1919,569512870708620196651905392677),(1920,11584834533905108541466),(1921,105015105847459),(1922,84628386370159656816549908),(1923,11806425149670295044137),(1925,1121528812863561912),(1926,108312969625734),(1928,139104396091580),(1930,2089306090804246212804507454439432),(1931,8560118005452542083217),(1932,84628054328772927114387461),(1933,990902432094724249),(1934,84628386370172851560062996),(1935,13208377724013984391206),(1936,76775681921134051944956078),(1939,16980517052),(1940,140203907358895),(1941,7121289991998519304368),(1943,15301845044),(1944,1867901),(1946,14093884482798926389303),(1948,70126146975193350909526149),(1949,1720444883556638767),(1950,66497856833787026402918545),(1951,9334921798841802350744),(1952,70124486732196270763475077),(1953,8560118007651766509701),(1954,1148519072331587753),(1955,9408681751338913300631),(1956,309519165960682791220285775897),(1958,7563903741933061734533),(1959,684603773108674584),(1960,31133566489232894494957609),(1961,140200484470935),(1962,140203705983159),(1964,812120101421584147895967424520),(1965,12885893184),(1966,106389051208817216156344337),(1968,4685981958111478079561),(1969,125357210992693),(1972,7379269648765816676404),(1973,139101174341684),(1975,129661463554730484153524256),(1976,89070979162164),(1977,15705350341),(1978,869297544769233062),(1980,139103993372860),(1981,50779570405772536815624232),(1982,1040457421292904614),(1983,1052318856164314291355876393040),(1984,139103926198324),(1985,1031417234474434612),(1986,1116981778567045240),(1987,74958086829595815662329929),(1988,1040457421293019305),(1989,1117018613012013176),(1990,136345952133193),(1991,139653681873022),(1992,31133049917325893372657684),(1993,812122821726079750339444654148),(1994,84628386433217747979804692),(1995,139103993036973),(1996,163418362088262686699541307398),(1997,17046683749),(1998,17047519358),(1999,1058449279075852442),(2000,17114579007),(2003,869299193969320086),(2004,89464680079549715785760804),(2005,126455314186407),(2006,65803276402610448316467349202323881990),(2007,136355146989688),(2008,9335119983066949713964),(2010,119988322805682997972582406),(2011,136904298733751),(2014,108202661339699891323461673),(2016,1139543212782174262),(2018,1067482317055295675),(2019,1121515061316747316),(2022,11806479210458210877469),(2023,139101979648157),(2024,210015244501039),(2025,12214804534),(2027,1085470876504399926),(2028,1085498367650930864),(2030,38387859353258007475183678),(2031,1148524020469555370),(2032,139103925928109),(2033,1139539363417735222),(2034,1396185707433091110),(2036,812120101421584147896101838865),(2037,16980222140),(2038,136354743648309),(2040,2398315446753187569689),(2044,1080989268317118505),(2047,2064612),(2048,16912810024),(2049,1080990369708310633),(2050,138549740216360),(2052,58493130969887786348735114278743572510),(2053,15436062822),(2054,16913301590),(2057,15302656096),(2058,131956697071669),(2059,16107995248),(2061,29319661151891647279341588),(2063,15301525557),(2064,1867862),(2066,8855446054062535483441),(2067,9371846778646742966353),(2068,1080956273908154417),(2069,138551350526005),(2070,16913006656),(2071,16913301557),(2072,16107151472),(2073,16913399920),(2074,125355600289832),(2076,49186790657690541945617043362045624329),(2077,9187451440589568508040),(2078,138554572144693),(2079,15435874405),(2080,15436906598),(2083,16644866168),(2084,15301812324),(2085,15301812276),(2086,1867897),(2088,8117414164280441512081),(2089,163281637924902),(2090,1035953265466220581),(2091,594271669280497854515320791065),(2093,136904701386921),(2094,138550947881021),(2095,136904768544952),(2097,31132127521590258159665193),(2098,16980344893),(2099,85772108734599),(2101,90673421260580225223573545),(2102,8560230603689764896913),(2104,1720480069539602519),(2105,1139547060871864440),(2108,11806208975238309716009),(2109,1917132),(2110,1121498023382646808),(2111,127558718169252),(2112,9335101965919057543316),(2113,139104060186811),(2115,96717644530287597777657881),(2116,11806353092076055748637),(2117,11363464594522804396052),(2118,887301495770448009),(2119,12987503176741796053024),(2120,106393699882904331947155488),(2121,1026915284315185189),(2122,139103590375597),(2123,16979959965),(2124,732894659137920337414279471129),(2125,16980459741),(2126,16980476138),(2127,1062977070777999577),(2128,1035937872303824921),(2129,9187487456735156240438),(2130,139104395681965),(2131,130307497238580),(2132,96718234970215894344900633),(2133,819750800968704165),(2134,9335119966570517168168),(2137,9335169524310440517752),(2138,36574175403855696256901152),(2139,1080973869852729385),(2140,990910678767476869),(2141,129757741613093),(2145,8892402629997261103249),(2146,1139547060871594104),(2147,139103590686925),(2148,16980418765),(2149,140203907735756),(2150,1026930674324283433),(2151,139104127631533),(2152,139104127590604),(2153,16980418785),(2154,123708817088672),(2155,1144053409278304382),(2156,128658431582372),(2157,57430765657765662059315344),(2158,139104127631589),(2159,16980484325),(2160,15436030054),(2161,139104127385773),(2162,139102986404013),(2163,1148520721598955670),(2164,1139539913710534820),(2166,55616971036922052972101768),(2168,16980082861),(2169,16913465397),(2170,1121523313090568345),(2171,111225344864155832655814697),(2174,1589806406616612896),(2175,136904701681889),(2176,1148518521636069520),(2178,1139536612960870563),(2179,1085498367919587473),(2180,824251651682672790),(2181,7969880750134926712968),(2182,139653278580789),(2183,16980459708),(2184,1121523316177813670),(2185,9335119977567713230892),(2186,139104060137645),(2187,9408902456312050704557),(2188,11806425149670160785455),(2189,1117025214645706872),(2190,869290396399902854),(2191,1062975419295572101),(2192,129757741424773),(2193,74961924067654159196782712),(2194,574474000815766656490729963654),(2195,99139628415845147576156228),(2197,9408708776785840775321),(2198,128657692794932),(2199,13208364209366676987945),(2200,132506990715081),(2201,16913301556),(2203,7464758664006427647793953608433680),(2205,9297888682611179692156),(2208,1134999469436674088),(2209,139104396091436),(2211,139104396091444),(2213,11806208974138261184544),(2214,2064505),(2215,89464975272481545563455496),(2217,1139536614571606068),(2218,27039018126277227942404603511050983243172121018374),(2219,11437553339481406758953),(2220,729669461565677620),(2221,16644571200),(2222,139654889193573),(2225,16175112393),(2226,136352327270453),(2227,139104396091596),(2228,96717644530283749486960669),(2230,991318),(2231,7379400247656378327068),(2232,9187509996179675807840),(2233,69520245237368733807599784),(2234,55617081717386495296479377),(2235,977366891315003420),(2236,16980418780),(2237,16711983305),(2238,55616823408919120069165201),(2239,138553766936697),(2240,16980517101),(2241,855784545856987286),(2243,3088737),(2244,136354475016245),(2245,55617340003333672759754888),(2247,8855337945131960246324),(2249,139654620758069),(2250,11806208970289970487328),(2253,12618144970096973111318),(2254,16913465464),(2255,2398355981899217051668),(2256,136903694672025),(2257,11363487112520941248532),(2259,8120967257),(2262,12618036870511575359561),(2263,125359358738485),(2265,9335101965918788624532),(2266,8449581673792694198425),(2267,17047683198),(2269,125354526547992),(2270,1139536614571606173),(2271,9371810785588483047585),(2272,16644866101),(2273,16913465396),(2277,1139514620110077996),(2282,1121522211497771032),(2285,15237582624166152822822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472778 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294430b8ce105c5 0x188c31d90c5072a 0x28e451d80e3149a 0x1df441281030212) (w 0x1f540f38a170ed6 0xfa400787d10fa6 0x289417490a91fe2 0x5ac5068515043a)) (q (w 0x27b445a89630196 0x6444a2838d137e 0x249c8ce8a01120a 0x3d220b5c09d001a) (w 0x3ad480b41e78c7e 0x14e447a421d9d5e 0x2732113c8ff11fa 0x1f4c1f4877d014a))) (q (q (w 0x89c80990a90a76 0x20d2113cd2f05d2 0x39ec2db85990d4a 0x32c111867b1c86) (w 0x24dc49684490992 0x24ec4a0893f127a 0x8743ca822711d2 0x2dbc371876f0b9e)) (q (w 0x3aac75a8eaf1c62 0x5ac04e800d068e 0x7da10ec23f02d7 0xeb438787110c62) (w 0x359c32b86f514a2 0xff415090c90aa2 0x874494890d206a 0x3604e800d02d6)))) (q (q (q (w 0x12ea04ec7dd0869 0x292a0b5c431008a 0x3eba0fbc44f2166 0x348ce90730856) (w 0x77c03582a6843b 0x103418f814505a6 0x20a452a87b30eea 0x18c437985410afe)) (q (w 0x280428a821d0cb6 0xecc38787110ac6 0x32c0c8824f06ea 0x7dc5069097120a) (w 0x1ae006919d12c6 0x19ac0fbcaad0de5 0x1c940ef86d9142e 0x258c482837500d6))) (q (q (w 0x348ce9097049e 0x8761da8ad280d7 0x79e4ae81e712a5 0x257a113c39f0559) (w 0x10042e78953016e 0x3ec71d852709be 0x31f417a423f9296 0x103451c809b077a)) (q (w 0x28f40a286ef1f9a 0x1dcc53887d11042 0x1d843b1876b1002 0x256c28a8f950a96) (w 0x23ac0c88391047e 0x25544a88959044e 0xa1c1fe894b1112 0x1a2204dc06b001a))))) (q (q (q (q (w 0x252c4ad8959076a 0x22446f381459236 0x256a04dc06b0136 0x252c4ac901b1236) (w 0x259404d83b300d6 0xda489687708137 0x2c4a127c39f04f2 0x1dc12782a30402)) (q (w 0xe7c1138b93060a 0x79a113c88b00f6 0x3ba20f3c61d0c2a 0x79c7a486350c7e) (w 0x15476b424f8722 0x218c37784cf10d2 0x52c4ae40558a96 0x93c4a980550c7e))) (q (q (w 0x340ad896103ce 0x644074895500d6 0xefc1de85150722 0x112453b881c80ab) (w 0x31a42b1895f0afe 0x93c4b0861b0e22 0x154295895308a2 0x14540c8806b001a)) (q (w 0x3f3202ac54b12b2 0x256c02a814b9882 0x252c03583fd047e 0x52c4ad405592b2) (w 0x32402a83b31236 0x25944ac822711d6 0x304035800d1296 0x41740a240558136)))) (q (q (q (w 0x1ac02a889112ca 0x185456b8aee80ab 0x259479883470406 0x156035800d00aa) (w 0x40bc101861520fd 0x9c13c82a28137 0x9e1cf8079005a 0x34035809b00a9)) (q (w 0x26e0748f9080ab 0x1b8412f861d0edd 0x32c697897713f2 0xa444fc40c991fa) (w 0x8720a2c52711fa 0x1f34605414b81d2 0x2b020f3cc3914c2 0x154800421d9dd6))) (q (q (w 0x128434b8d3480ab 0xc1c5a686f30d8a 0x1fec4b0856f0cca 0x154143894b130e) (w 0x2582113c00d00d6 0x89e03582271d6a 0x432a11fcd9b2229 0xc1c37986c50ab2)) (q (w 0x97a127c6650c36 0x2f40c880cb0a2a 0x93c4be890313fe 0x3ad480a40bda12e) (w 0x1ac11380bd1d5e 0x39f205ec055001a 0xed40f342278742 0x425c475894b12b2)))))) (q (q (q (q (q (w 0x20cc6818f6e83cf 0x190431b82df05e6 0x19ec7218e570b6e 0x256422482230992) (w 0x256c4a9876f0b9e 0x2dbc371895d12be 0xd1c7578eab1c62 0x23ac1bd819103ce)) (q (w 0x89c448888912a2 0x438c52541e7a12e 0x52c4764227889e 0x514064414b9a5e) (w 0x2e5c00640c992ee 0x80c523414580aa 0x145429e8b24849f 0x41ec127901f0296))) (q (q (w 0x3240a286f30ab2 0x24c4448876d044e 0x2f40f3909707fa 0x326006806b00aa) (w 0x436a0a2c3a106b5 0x34cc045809107e6 0x27347c8822301be 0x3abc1a386af1426)) (q (w 0x20720a5c6f30db2 0x88c606867b1cd2 0x1b6450989cd0892 0x26dc065814b0a82) (w 0x5143b6901f235e 0x1b8c697876f0b9e 0x3abc7558e3116de 0x2f40f380c9068e)))) (q (q (q (w 0x15400683fd212e 0x396c6e140bd80d6 0x292c2ac8d670d2e 0x1bd2064c6650de6) (w 0x24720a2cfeb215a 0x1f8c616414b8e9e 0x19ec34f8a691246 0x245c6068223103a)) (q (w 0x1bcc2a08d671ce6 0x324492866b2192 0x89c48f851506ea 0x425c4738191028a) (w 0x2474006806b00aa 0x2f44869035017a 0x1ae0af816480ab 0x16ea05ec1f30495))) (q (q (w 0x4a064c4490bbe 0xc9a0a2c1bf223a 0x189441d416582ce 0x26b20f3c6b90d76) (w 0xfb41eb8a2f0002 0x89e0eb83348447 0xa0a0e8c2e103a1 0xfcc19681dd0c5e)) (q (w 0x9b61da8be484bf 0x90a148c22b21d9 0x3d8c4a7424385ca 0xa867b089a0853b) (w 0x351a153c6d9129d 0x15a465b42ad8cae 0xfb45ee42e38a2a 0x38744d242eda1ce))))) (q (q (q (q (w 0x31d2153c893054e 0x2944176870f04fa 0x84410d896b075a 0x215c5ba86dc84fb) (w 0x17cc13e82450e5a 0x9fa176c1df1b12 0x32640ec83670592 0x354452142f38fda)) (q (w 0x29b46c5896a85eb 0x1e9c18f80cb119a 0x1e243c58a6114d2 0x26ac4a7827d048a) (w 0xbcc4d385dd05da 0x23c46a382a71b12 0x268c1ba855d0ab2 0x77c52586f50de6))) (q (q (w 0x1574478427d935e 0x121437942a78196 0xbce0278c2e85db 0x16aa195c43720f5) (w 0xd6e874907b0cd2 0xe460cc838d0819 0xf745b68073026d 0xe5633e85b6826f)) (q (w 0x231a145c28b0d71 0xc1c10643af8da6 0x142a183c26104c6 0x38cc2c543e98ad2) (w 0x10c614181dc8803 0x29222fc3af0001 0x11ae42280a5833e 0x12ee1b582b50e1d)))) (q (q (q (w 0x154425ed0810dc1 0xbce0f582f289a7 0x3c82286ca8b063d 0x2be057808b09ca) (w 0x20b2272c5e31a95 0x13cc57845399b4a 0x26a45198f628a77 0x15be30c8b3e8a7b)) (q (w 0x4a42858a970e95 0x32c7ca45798ad6 0x40ac29e894e8b33 0x1a647aa453d929e) (w 0x171e1d983268b4f 0xca412280ed07a9 0x16f441a87bf0f26 0xf5610d85dd1bf6))) (q (q (w 0x269a314c1eb0489 0x26bc4cd853d0542 0x1b842fd86131346 0xab413e81f68543) (w 0x14f415086ff2192 0x7de37086151226 0x7de0fb855105d9 0x13413ec2f10491)) (q (w 0x20d439187930543 0x3b407585bd1f6a 0xab610d85dd0892 0xbb634282190b79) (w 0x2812318cc6b0671 0x126c2cd463780aa 0x459a24dc64d0526 0x1906525863d8dfa))))))) (q (q (q (q (q (q (w 0x222a325c6d113f5 0x1c3c5dd864d8da6 0x4354271907b0c5a 0x1996292814d0b2a) (w 0xeb45288f531711 0x16fc23c46818cca 0x22c0568d330902 0x12945bd84d5038a)) (q (w 0x1c3c2b8862d20f6 0x292c2a885250e22 0x30cc28289fe838b 0x192e28d864a8d13) (w 0x100c3e688010d12 0x173c22387f903a2 0x158c2c4848108f2 0x162a2c4c1810a4a))) (q (q (w 0x1fac04b858909c6 0x13ec06e8003003a 0x7141d983f107de 0x154437b83750a4a) (w 0x25821f8ce4921a6 0xba423d45898da6 0x26142e9864b0b12 0xecc1fb82cf08da)) (q (w 0x214c35d42cf8c5a 0x1624236c2e90dba 0x32642e990210a36 0x15c483d8657059e) (w 0x16542c790d50986 0x1a041f883ad029a 0xdd452586350a4a 0xebc14385510dee)))) (q (q (q (w 0x14943728a4b0cee 0xb3e29286e522b6 0x24b21f8c44f21c5 0x1b9416789450da6) (w 0xb3e2928a4b07e2 0x19940e2ca510389 0x154437b86db06ae 0xd5e1678a4b07e2)) (q (w 0x24b44a28d5f10cd 0x15440e286f6889f 0x71626f8a4b07e2 0x99c36c81dd1031) (w 0x1e74122828f0422 0x424c18f87af0e5a 0x1c3c12f8f711016 0x36c86a907b0c5a))) (q (q (w 0x7440e28b8d029a 0x137c2e7861d0416 0xd5c22786e11abe 0xdd429283f1059e) (w 0x292c31a85510dee 0x292c1ab86770182 0x456c6af8f62829b 0x123a0a6c14d129e)) (q (w 0x71620c840f21aa 0x7140a641d19c62 0x7162a88a4b0dee 0x115212fcc9d1495) (w 0x7473184791772 0x106c0e180dd0006 0x14942528b7b09aa 0xb3e5bc85510dee))))) (q (q (q (q (w 0xf9420990670fd5 0x714167907b04be 0x1bdc292814d16f2 0x2db4387414d8aa2) (w 0x15442ca84e30f92 0x1c3a0e2c5250382 0x41ec31681c5081e 0x292c37b81c121aa)) (q (w 0x1b6444541c58aa2 0x2e4c167c8ad04bf 0xd5e2ca84e3193a 0x2e4c45686d1116d) (w 0x45c0df86e5193a 0x1c3a1abc65706ae 0xfc22a85bf1726 0x6fc08a84790902))) (q (q (w 0x41ec2528b7b09aa 0x35c0e283ad06ae 0x292c37b83f1029a 0x100208ac5510a4a) (w 0x15442928b7b09aa 0x41ec32b8f9c829b 0x4540a6ca4b029a 0x75c6db41158c82)) (q (w 0x10ec82641c58416 0xd5e29285510a02 0x3a2a200c6d91159 0x106652883f3059e) (w 0x106e40c86d91625 0x2a1a227cc2909bd 0x11c408e820b1e06 0x10ec37084df089e)))) (q (q (q (w 0x1c29285510a02 0x10f421d841b208e 0x47629285510a02 0xf9420988b70fd5) (w 0x106407c811d03a2 0x1c34387857106ae 0x292c37b83f10c5a 0x10ec21b907b029a)) (q (w 0x14942a881150a02 0x34208acfff01f3 0x2c2430b91b51796 0x4766af919c81a3) (w 0x224c445838b1175 0x3e408e8114829b 0x4761b887bc822b 0x4ac66f41d18ad2))) (q (q (w 0xd5e1b0835f0252 0x109c20f81bd07b1 0xfc629e89aa86e3 0x104e031860b04c1) (w 0x288a20cc1930635 0x287a21bc00100aa 0x157478d444f9d82 0x1e44ee44718876)) (q (w 0x8ac8ba910088f7 0xe242064481868a 0xf3c036448f8332 0x135686886f280db) (w 0x109c21083e11909 0x75610981d489bf 0x14960458091038d 0x28822dfc64719ad)))))) (q (q (q (q (q (w 0x284c51985d38dae 0x438450f895f0db2 0x147c027831a8c83 0x192e3698a1e8637) (w 0x157432e83a90df1 0x3340628a588ccb 0x62c0ce81050652 0x676115825c8317)) (q (w 0x352212ec05b1e71 0xd2c1b846818c1a 0x2a3c5f690ce8d13 0xa4011900b1442) (w 0x1a361d086f68047 0x40fc50981ff0439 0xdaa011c0231062 0xe7437b421d87ae))) (q (q (w 0x1a448b489a68d23 0x7ac18f87ad0fa2 0x1b5c5108c291246 0x24041c990e1143e) (w 0x2504060895f01ae 0x34f421b46a58046 0x1b6c34889a7033e 0x3044af864b12be)) (q (w 0x1a9446e80231282 0x288a011c95f0ba6 0x28ec0f346a59672 0x1b5c3be88251472) (w 0x123c69e87d30faa 0x30ac4d382ef0332 0x240422789230fc6 0x257c4f289bb01ae)))) (q (q (q (w 0x115c8708a1f0182 0x165c3208a1d0992 0x1ade5f78f1c83cf 0x28744d384371ba6) (w 0x195c72046ef8c82 0x288c37987110e1a 0x1be632085630ad2 0xf943f1834d0849)) (q (w 0x1a9c68c86b10a4a 0x1d3c4bd45258cf6 0x149438786a50766 0x288c37986350cae) (w 0x237426484570aee 0x1be474488230efa 0x248a292c641143a 0x2b8c601897b1d5e))) (q (q (w 0x20a4559872f0a4a 0x287437c8e89103a 0x23740c981390c82 0x287c4af86ef0ba6) (w 0x1adc76f452591ba 0x2ddc4d3843705de 0x1494480900b1442 0x264406081e711ba)) (q (w 0x190450e90e10046 0x1a961778ede83cf 0x1ade3208a1d086e 0x79e4af81e70449) (w 0x14ac4af8c050449 0x79c4e790e1143e 0x1bdc51041e793fa 0x79c4af83750706))))) (q (q (q (q (w 0x27f2011c0231322 0x79e01188dd0a2a 0x41540cc82ef1755 0x257c6158c05134e) (w 0x2e144918641143a 0x24044fe8511139e 0x287c06081e701ae 0x8e011850f21c2)) (q (w 0x123a0f3c3431915 0xe9c6b1438385de 0x46d237cc9410ddf 0x7f459e46fd8a5a) (w 0x61c6f987028e43 0x15a42a48583032e 0x1c962648ef30952 0x284a393c51113f9))) (q (q (w 0x273c011903f16fa 0x3032393c50f0e4e 0x30ac50f474ba1fa 0x402c510474da1c2) (w 0x1bcc1658e5c8ec7 0x402c51082cb894a 0x14bc280874d0026 0x438450f80230aee)) (q (w 0x26446e8897a8e9b 0x44d386911bfe 0x438450f874d11ba 0x1db41658a228edb) (w 0x8c2bb850113fa 0x41540f586f88047 0x257c5bc89010832 0x237402790650e4e)))) (q (q (q (w 0x8c29589cf0e9a 0x292165d0e1143e 0xbbc51187d30efa 0xb2c4d380010d6e) (w 0x23743208a1d0bea 0x14ac4e790650e9a 0xb2e8708a1f0046 0x419439385252081)) (q (w 0x1a444c889cf13fa 0x269c5bc89010196 0x8c29582cb086e 0x1d3446e90e1143e) (w 0x1574011c76312be 0x2502165d00b1442 0xb2c480839321e2 0xdd48058a2112be))) (q (q (w 0x77c52389228a4b 0x1ecc397831f1e0a 0x39cc4e78c351052 0x287c36c8a130cae) (w 0x14942a08641143a 0x24040c9895f0196 0x28842ac907b0596 0x257c36980232016)) (q (w 0x14961d38f968597 0x1ade61a8de91cc9 0x13fe27e84ff0249 0xb2c46e90e1089d) (w 0x1072227c95f044a 0x19ec72e441da23a 0x30ac46e46f9a1ee 0x1c9e8708a1f0596)))))))) (q (q (q (q (q (q (q (w 0x13247258e510b01 0x1b645098c05139e 0x1f4c3ea877d104a 0x157448083830332) (w 0x269c17780230a82 0x190450e844f1246 0x257c2bb87270026 0x287c16588dd0a5e)) (q (w 0x8e4af85d321c2 0xb2e2e78b050fc5 0x892227c3e30e21 0x1b941a6895f003e) (w 0x8c504852708aa 0x32c77f850c844b 0x2de437b8901074e 0x8944e790a1009e))) (q (q (w 0xd3449189fd01d2 0x149c46e895f0dca 0x15448328fb712f6 0x2502112c0231412) (w 0x257c0f590550cd6 0x6144c58a1c88ab 0x30bc3d781810e5a 0x28244af88af063e)) (q (w 0x61646e804f0046 0x129483d86530c41 0x6140608bd709a6 0x1bcc4e790a108aa) (w 0x3e4293855106a6 0x8f47188a231c76 0x269c21b800116fe 0x8c504895f044a)))) (q (q (q (w 0x257c2e986db11ba 0x89616886ac830b 0x6164af81850c95 0x10de011868b1411) (w 0x292c21b863d0c41 0x46148e3b01f2 0x8c5048185143e 0xdb2011c95f0da6)) (q (w 0x174a1b6c71115ce 0xf62011c95f0046 0xe741b88421061a 0x3d47d343718696) (w 0x614615864a87b3 0x8e4af8023134e 0x6162ce859f06b5 0x24944ff905712f9))) (q (q (w 0x1b5c8e1435b91be 0x2c043268000886f 0x1c001833d07ae 0xec01e90e7117e) (w 0x23c046808718ee 0xfe419e4455911e 0x134e36b888a867b 0xd0c19c450d9176)) (q (w 0x1fca19cc03d0076 0x2f64200459f8cae 0x22622e9c8b71116 0x1b6445686130df2) (w 0x222c78387d30efa 0xd74001800715fe 0xecc45b86e308aa 0x223c01d803d0666))))) (q (q (q (q (w 0x174e2e988b30aee 0x223c02a8a6d10f5 0x1c58085d3116e 0x38c445445d38006) (w 0x167a2e9c8b70ba6 0x292c36c88ad218e 0x2947018ede8c7b 0x22cc44c82ef0bea)) (q (w 0x1844418a3322f6 0x15643f94641800e 0x213c32084008c97 0x174c1a483470c7a) (w 0x223c45b888b15fe 0x2034580845506ba 0x193428680070006 0x100437f833c8803))) (q (q (w 0x23c046803d0076 0xcf622a835d111e 0xce619e8339111d 0x222c19c86d3116d) (w 0x227c027818a8673 0x32aa0c5c339112a 0x156c3f9433d809e 0xc3c30886cc8803)) (q (w 0x143632886c288ab 0x156e3268527116d 0x22dc2ad8acf059d 0xd3457b455b8c9a) (w 0x22dc30d803d0072 0x2f6418345d38c9a 0x2c0402a887b06a2 0xc11e861b0ba6)))) (q (q (q (w 0x22dc01e8039000e 0x3bf445243078c9a 0x18f619c800700c2 0x11247d08ded1bf5) (w 0xce404688a50ae6 0x3b3401188830ab6 0xfc32688b7060e 0x156c71488988ab7)) (q (w 0x17222adc64d116e 0x172445746418c02 0x173c01f803d0bc6 0x2c0400088be8ca3) (w 0x1c00185d3060e 0xe945fe43078c9a 0x64c06088270802 0xc08381050302))) (q (q (w 0x22da200c48b000e 0x1bca2e9c64d1856 0x1b5c45d468b8ab2 0xec2356c88b0d16) (w 0x1dac1d9877d1042 0x67c08382950ece 0x1c001880d0992 0xce4074864d0002)) (q (w 0xd3437242958a32 0x193445b85270763 0x30a402a80608df3 0x1c9e5808001101a) (w 0x1aa47b085cb115d 0x23c01f803d117e 0x172e459864d116e 0x22dc75686d51159)))))) (q (q (q (q (q (w 0x1a9c386474d8c9a 0xc756820c8ec7 0x98c1818261000e 0xe432688b7069a) (w 0x154406420d807a 0x1c001864d0002 0x19345a488b68607 0x14bc5b281c88edb)) (q (w 0x23404380390076 0x21e2e9864d116e 0x72632688b706a2 0x13241778e050705) (w 0x2c04009855b1166 0x209c44586510ba6 0x140481d80d71132 0x193445b80390a5e))) (q (q (w 0x128c25384ab0c6a 0x1c001884f0d5a 0x4e43d81c91106 0x220c31e8641115d) (w 0x3ec01f803d060e 0x72632688b70026 0x22dc01f803d2221 0x1854106455b8c9a)) (q (w 0x156c0118efd1106 0x174e32688b70672 0x3bf4441834d0e99 0x18f632688b70672) (w 0x1906326905b116d 0x13c2008f7f0ecd 0x18f445786411106 0x174c45686730bce)))) (q (q (q (w 0x147c31a803f007a 0xce435688a501d2 0x22cc45d84c90026 0x1c001884f0392) (w 0x13c32882948803 0xc580830305de 0x1da40c54295800e 0x1e243c8888b14c2)) (q (w 0x147c02782e51992 0x174c456833901d2 0x62e44388b3052a 0xd3472c87630b95) (w 0x1004337818b1106 0x15cc0e488b3052a 0x22dc047808d114a 0x213c356848b0c9a))) (q (q (w 0x4e00980070006 0x4c44c852b08f1 0x193445b803f0072 0x4e35684a3094e) (w 0xfc01c853108f1 0x128c253864d116e 0x22da047c0130d5a 0x62e009864d1c62)) (q (w 0x18407485191c55 0x1c28080c1022e 0x226435684a70956 0x62c19c8181011e) (w 0x16542c588a50ac6 0x4c35684a30956 0x4c32688b70a4e 0x18656580228027))))) (q (q (q (q (w 0x8a047c6010045 0x1814011418b8bf2 0xa562d7861e8393 0x8a200c6990045) (w 0x172401145c38b86 0x17162e280228b93 0x8ea2e5c5cd0045 0x16bc353423b8b5e)) (q (w 0x8e62d782388b9b 0x8a2e9c6030045 0x181c01145f98bfa 0x180630580228bfb) (w 0x8a301c6090045 0x17ec01145ff8bfe 0x18162d786208bf7 0x8a118c2310045))) (q (q (w 0x1a7c01146078d2a 0x182e35180228c13 0x8a2e0c5c10045 0x8cc011461f8d36) (w 0x8d611a80228467 0x8a310caf10045 0x2efc0114641979a 0x1a6663480228d2b)) (q (w 0x8a34dcccd0045 0x1fb4011469f998a 0x1a9e6de80228d47 0x8a356cd230045) (w 0x3784011474d978a 0x1dce77180228ec7 0x8a3bacecd0045 0x3aac01147999d7e)))) (q (q (q (w 0x1f2672c80228f5b 0x8a3f1cd9d0045 0x391c01147e9968e 0x1fb660a80228fd7) (w 0x8a3fbcbc10045 0x3bec01147fb9a3a 0x204675080228ffb 0x400a409cf7d0045)) (q (w 0x2f8c01148158b5e 0x20b62d78faa9037 0x8a418cbcf0045 0x3bdc011483b9b6e) (w 0x20fe8928022907b 0x8a431c9850045 0x32640114865a246 0x21ae88b802290d3))) (q (q (w 0x8a43dcc1b0045 0xcec01148839556 0x221e6ef80228677 0x45ca445cb4b0045) (w 0x16bc643488f8b5e 0x2162d780849127 0x8a0d2c5af0349 0x8a4011422d845a)) (q (w 0x22665ab80228453 0x8a44ecf890045 0x309401148a3a1ea 0x12462488022914b) (w 0x35c2087c10f0045 0x2f1c01148a98b5e 0x1c7638e8022915f 0x225a3abc7570045))))))) (q (q (q (q (q (q (w 0x16bc69948978b5e 0x104e20980229177 0x8a25dc5af0975 0x2ffc011453b8a76) (w 0x237687f8022917f 0x8a0e2c1c50045 0x169c011490199da 0xad62d782b48b4f)) (q (w 0xb2a057c5af015d 0x16bc11242cb8b5e 0x22b42ad8022844b 0xc1e18388b28047) (w 0x20622adc64d116d 0xc2ad8acf04be 0x218c3f945af800e 0x19ec15683d48fe7))) (q (q (w 0xecc1da83bd0e1e 0x203444a889f005e 0x193400080070006 0x292a156c3390892) (w 0x37e21eac0130b3e 0xab438783290cf6 0xf5442484b10766 0x8c224821b1626)) (q (w 0x16bc42a825f1032 0x440688370ca2 0x1c001864d1602 0x3e4424425f8672) (w 0x201c60288190daa 0x2c04000880b04be 0xc003855b0c9a 0x193437f811481f3)))) (q (q (q (w 0x1efc6598836822b 0x2cec423857b106a 0xc2ad803b0072 0x97e19c821b000e) (w 0x3e459d803f003d 0xab62ad803b0072 0xab440c825f0fd5 0x1c4058115101a)) (q (w 0x4562ad80f90006 0xb3c46e8efd106d 0x202c19c8115100e 0xe407c8b3b108e) (w 0x1c001855b0076 0xce477e810e822b 0xe459d88471016 0x215476988070076))) (q (q (w 0x3e401f855b022a 0xc41b80070006 0x1c9c37c80f9800e 0x1c00180f9047a) (w 0x156c293855b0c9a 0xff4376814c81f3 0x211c2978b82821f 0x6040cc819f104e)) (q (w 0x213c2ad80390076 0xe6003800301f2 0x151c7448d03106d 0x213c44a802f0e96) (w 0x2094003800301f2 0xe4087840d0faa 0xee2888836805f 0x86c16e82a1005e))))) (q (q (q (q (w 0x1aec312863f0046 0x1f4c3c6877d21ee 0x43c01c840d0fa2 0x202c328833905de) (w 0xc07c884f0992 0xec427402f800e 0xee003800301f2 0x4242087c67b0b95)) (q (w 0x38344258fa1104a 0x203472a867b21ee 0x193400082ef0072 0x132401d880b0ca2) (w 0x1c00180f9109e 0x211c77e87f28073 0xf401dc80d1856 0x156c0098339007e))) (q (q (w 0xe458088371016 0xdba08ac0070006 0x2e3432581350c5e 0x2244841839d0d22) (w 0x211c6e78dd10766 0xe458081151856 0x156c07c884f011a 0xce40038003106e)) (q (w 0x3d8436a80228073 0x213c01c8849106e 0xec003800301f2 0xe4424802f1602) (w 0x4c19c803f007a 0x1c40588370ab6 0x28cc20d40138006 0x4c42a84d31092)))) (q (q (q (w 0x4e00380030ab6 0x14ac60286d91031 0x156c5898013100e 0x211a009c003000e) (w 0x8e580876d0606 0xfc01e86030b91 0x8a017c0130ab6 0x4c11e80070006)) (q (w 0xe67b088368047 0x8e011820d0025 0x156c1a880f9010d 0x30c3e5403b8026) (w 0x1140c98f950af2 0x2de44488e97104e 0xecc1ee87610fca 0x88410f8a771092))) (q (q (w 0x112431e80b70cf2 0x203441b80e91d9e 0x132401785cf0672 0x1874403851f060e) (w 0xc0c58080f9109e 0x4c11e803b108e 0x8c2ad80070006 0x1874403802f0072)) (q (w 0x3e442783070046 0x4c2ad80070006 0x388a003c0090007 0x3f5c4be40098196) (w 0xcc5d9401391da 0xbe22184ae8047 0x16a2019c3932115 0xe141ab40398bf6)))))) (q (q (q (q (q (w 0xa04163841c8077 0xd0424a8fc51142 0x5d4873403d8006 0x83c4508fc50502) (w 0x29fc649403d807a 0x33f4513403f8006 0x3f1401e82872062 0xe6c3dc403d9352)) (q (w 0x439c1a08f52808b 0x1145d382811eea 0x11475c40878732 0xf64d4803d010e) (w 0x1164c9839d2065 0x32141ac40879352 0xa64139803e811b 0x2de7f58d98807f))) (q (q (w 0x19cc63a81d90071 0x3e401f81d281f3 0x3f7c25d8d99094e 0x1c3c05b8711164e) (w 0x2c9a01fc3dd193a 0x108a05bc9a903a6 0x161c046c421011a 0x2c9c0bc80b70a52)) (q (w 0x26a41ee803d007e 0x35c04640b78006 0x2dc2808ae7028e 0x5e46cc84ab094e) (w 0xf401f8b27193a 0x1c4400189a907ba 0x25a01ec9a907ba 0xc540403f8006)))) (q (q (q (w 0x25e0018b5e811b 0x2da205bc00305f5 0xc5b640f98006 0x4d60018b92822b) (w 0x320a0a3c0031775 0xc17c414d8006 0x74e00182fe82eb 0x3872106c0030e99)) (q (w 0xc6a6425f8006 0xa6600187fc8503 0x1d4a156c0031651 0xc64242c78006) (w 0xbe6001883e859f 0xcea17dc0032239 0xc3f842ff8006 0xc1e00184908607))) (q (q (w 0xa12085c0030215 0xc1ff42858006 0x4de00181368673 0x51219dc0031e19) (w 0xc34441458006 0x79e00181e686af 0x137a1acc00306e1 0x21c01e40038006)) (q (w 0x15646cc403d9326 0x30ac46f40878d22 0x383c5054371944a 0x25f46e789fe8733) (w 0xdc210ec399043a 0x40cc2ab821d0da2 0x28a43178fc50766 0xf44c989a9010e))))) (q (q (q (q (w 0x35244be403da066 0x3122043c9ff01d2 0x185480b421d8096 0xec429788df010e) (w 0x402a8a28810f 0xd341a889a911be 0x33921b8c23d0db6 0x282a1cccc35132a)) (q (w 0x444c88a43d59c52 0xffe143868d0ab2 0x14bc20dcc05235d 0x77c556441d92b6) (w 0x1eec379872d1f52 0x181410d8be50cd6 0x18848d744918d5e 0x30a448f8491095f))) (q (q (w 0xf144bb852f0dc2 0x29b461589a307fe 0x4c48d743c5883a 0xf1629783c50263) (w 0x86c5f28ae91f51 0x10760f584af07ff 0x3ea4248c68f0f11 0x1b6450385fb0436)) (q (w 0x10741d9870f0cf6 0x4c40f586e10b9e 0x247c4bb83c5127a 0x14bc6148a6d1346) (w 0x2f2098ca111856 0x13c2f787af0e5a 0x272c50382e10066 0x8fc1ea8a33127a)))) (q (q (q (w 0x2e3447e80cb1416 0x4c446c86db00aa 0x14ac20d423f9422 0x1cb44c589cb078b) (w 0x32c0f580330f5e 0x268c11f800d07ab 0x23f409888d90db6 0x2844498893d171a)) (q (w 0xf741ce836c847f 0x8fe5088b8d047e 0xb940198e371395 0x32e448f917b03d6) (w 0x23f40658a331416 0xdb68d788d916f2 0xf5447e855d09a9 0x281c51990c91416))) (q (q (w 0xdb44d1800d0db2 0x4c446c86db127a 0x30c2006ca11141e 0xdb64e5804f021a) (w 0x27e43b78a8d0211 0xf564e5804f1396 0xf542fd84510d3d 0x281c33586f32136)) (q (w 0xe040658d2f06da 0xf562b1909711fa 0x106e1d38525221d 0x1f443b5810d0211) (w 0xecc51990250806 0x13c1b68711140e 0x15469783d5047a 0xf144e5841b1346))))))))) (q (q (q (q (q (q (q (q (w 0x425c47e80cb0702 0x236411f8891001a 0x283c36d8a110262 0x428c1729170801b) (w 0x1ebc3968bdb0496 0x7ac019804f0bc6 0x32c4d18cb9123e 0x43636d8001235e)) (q (w 0x1fda098c34d0f91 0xb941088a0b011e 0x1cb42f780bd048e 0x2f60fc831f0f5e) (w 0x195c31085fb213d 0x247c02780bd140e 0x2364065810d0262 0x2de447e83931856))) (q (q (w 0x44d18525127a 0x39ca05ec9cb0db6 0x7e68d7810d8cae 0x2f43798657235d) (w 0x3a45d440bd83f2 0x17d46a2803283f3 0x23f450580cb05ca 0x13c0f58b791792)) (q (w 0x32e448f917b1396 0x24f48d78c2b11b2 0x268c05e909b16b6 0x1b6c507800d0002) (w 0x2f629b88a4801b 0x8fe06a80f5007d 0xdb61a282310825 0x18a21e2c34510f5)))) (q (q (q (w 0x195c37943d585ca 0x10761f1912a8827 0x532257c14d0849 0xd5a258c87b00be) (w 0xafc16344d3873a 0xdac10780031e56 0x4622107c39d07ae 0x14b4068400d801a)) (q (w 0x6f41ef80f881a3 0x53407c42bf85f6 0xafc09282c780be 0xafe1a584f109f2) (w 0x206a01dc1430075 0x181c31941438462 0x137e21d87e287bf 0x2c0a107c33f041d))) (q (q (w 0xe34619455b8bf2 0x167e32e87ec8b0f 0x1522d7c5f717cd 0x344ad45f9847a) (w 0x221c34f90d8801b 0xb9476346298bf6 0x3231ec5dd0c8e 0x96437e400d8dae)) (q (w 0x180403182f88c8f 0x192e3c7831e8c03 0x832006c00d12b5 0xb04855464d837a) (w 0x194630b8bf08583 0xaae13c86590555 0x12ea339c05f2201 0x1bb421b44bb87da))))) (q (q (q (q (w 0x72625881c8886f 0xbec11781131661 0x12c618291008227 0x1a2618282f7007d) (w 0x1d5a346c5191d2d 0x3524443468f88a2 0x14ec01c469f8bf6 0x1be60fb8f628a77)) (q (w 0x1dac75785991305 0x34f43e8892b0c6e 0x67c0008a2d2152 0x7ac38446378196) (w 0x13142a385848dff 0x43486e8e728e13 0x1fec31685a28e4f 0x1fac228474d8b86))) (q (q (w 0x1db632d886a8ea7 0x25144a18acf127d 0x1ee628289d88f1f 0x18d423884ad1c85) (w 0x1bcc4698ec113d2 0x2de44ce819f1792 0x1b4c4f684b9096a 0x12cc2be85411aea)) (q (w 0x30ac46944b9896e 0x23dc0cc8193133a 0x27b436c89e10972 0x12e64f88d750da6) (w 0x200425b84b50f71 0x278225cc4b9103a 0x1f2e86987b98db2 0x12e64f884b9001a)))) (q (q (q (w 0x1b4c4f686130f71 0x143c36989ed0dc2 0x14444ec47f18972 0x1fc44e284b9001a) (w 0x12e43e589f08973 0x1f2e28c89d88973 0x3225cc6d70971 0x1544fa47f19f6e)) (q (w 0x1b6c1a6899d0002 0x1b8c1a888d3047a 0x1ee23f9c4b90c06 0x1ee625c852f0c42) (w 0x27643b78c6719c9 0x27a44e28e31001a 0x12dc25a808f0bfa 0x246425c87b911a6))) (q (q (w 0x14c4006476f8fe6 0x1dbe3b786e28a63 0x10d23fbc4b90fd5 0x33410985ef0fbe) (w 0xca42318467018a 0x1cbc3df8777020a 0x3a42858809100a 0x12dc25a84b30a32)) (q (w 0x25c44d984831136 0x24643fb89c5009e 0x27643dc88d30fe6 0x2782231c76f0686) (w 0x120e2fd89e92132 0x12d425987cb08cd 0x1d4c34c89e88967 0x1fac4e285cf0bea)))))) (q (q (q (q (q (w 0x3424489e8896b 0x12dc3a98e3b0d32 0x44fa87f31232 0x26743f589c50db6) (w 0x12e43dc88d308c6 0x12dc0478482896f 0x12d425987ef0f26 0x27d43f589c5009e)) (q (w 0x234c231899d0002 0x1b6c3f989190f72 0x11443b944638972 0x118c36989ec8907) (w 0xe74187835688c7 0x6ee0dd800c86af 0x32259c5270019 0x154400644b58a6a))) (q (q (w 0x12e6294800c896f 0x320dcc1b90019 0x154c00641b5836a 0x14a62aa800c8a4f) (w 0x3229ac54f0019 0x15c400644db89b6 0x1386270800c8a9f 0x32271c4e30019)) (q (w 0x137400644e789ce 0x7060e0800c89bb 0x320d7c1af0019 0x6a400641ad835a) (w 0x70e0e1800c8353 0x320dfc1bf0019 0x162c00645518b2a 0x15562c7800c8aa7)))) (q (q (q (w 0x322b8c5910019 0x15dc2b9400d8b26 0x13a62bb84e88ae7 0x13aa277c57709dd) (w 0x15dc2b044eb8aee 0x72e2bb81ca8ac3 0x16820e3c577038d 0x22c0a245778a5a)) (q (w 0xe19f8002828b 0x421a2c5c3431975 0x17d4150438f871e 0xbb62ee82ec8543) (w 0x72210ec51f0439 0xd2c08941c98696 0x7560f481d48227 0x116a0f4c5e30679))) (q (q (w 0x61c2bc433d8bce 0xee1c2803a88b7 0x25522bcc4b70ded 0x23c14c446388c6) (w 0x163e25a86e48533 0x154a2c8cac52111 0x41ea2c9c555016a 0x14d42a845958c0e)) (q (w 0x1dbe8c3857e8b43 0x1dce34282d90d71 0x108421383e102e9 0x7ac71b80328f73) (w 0x38dc18f47cb85ca 0x4e406e47df85ca 0x1fce0488cca81bb 0x3f941948cb11195))))) (q (q (q (q (w 0x1ff61728b448fef 0x201e1e5821b19cd 0x220a405c5f1122d 0x75c11c480d8462) (w 0x20662318bb48473 0x1c8a40dc4631875 0x118c3fa472388c6 0x1cfe231873e8feb)) (q (w 0x1d123a0c4630e81 0x118c3ec474588c6 0x1c6623187188fb3 0x353a243c463090d) (w 0x118c56d482788c6 0x211e2318dc6907f 0x32f2225c4630895 0x118c7d6484f88c6))) (q (q (w 0x636231818c90ab 0x29322f5c4630bd5 0x118c39e486b88c6 0x14e623185388e7b) (w 0x58a01dc4630075 0x170a0b1c1f70dbe 0x12140b144638cf6 0xba402a894882c7)) (q (w 0x1b82242c00105de 0x295476f887b8966 0x18541c386bb109a 0x402a892b1292) (w 0x1352441c6db090a 0x225686484d5896e 0x1aea44dc5311809 0x12f244fc6db090a)))) (q (q (q (w 0xc7c25b84b30182 0x12f61c381eb1dbe 0x24dc027868d1275 0x1ecc3e1917b097a) (w 0x227c426884514aa 0x1b6c0b184851106 0x24dc26484d4897b 0x46ca26ad17b2192)) (q (w 0x34f47f888f50182 0x1b8444a819f0992 0x31ba441d17b03d6 0x209c1ea86b30b6a) (w 0x1e6c3c6877d1122 0x1f4c2ae8b8b1002 0x23d43e687cf0fa2 0x27240078ff11362))) (q (q (w 0x132476f84c7099e 0x220c28784b3033e 0x3e0f5838722f6 0x16d633486571f1d) (w 0x1352413c4b70de6 0x3e36d8485001e 0x1b84259852b204d 0x3c02a892b0c2a)) (q (w 0x58c25e86db0002 0x12f610c8d02801f 0x12dc0f584c912d9 0x1bcc8bd84d50aba) (w 0x135636d848500aa 0x157425b86371211 0x18de4a483870de6 0x18d436d800109aa))))))) (q (q (q (q (q (q (w 0x1b6c000863689ab 0x20942c046378c6a 0x1c443ea88838ac6 0xdd4528819f1dbe) (w 0xd4c2a0855d096e 0x18dc2fc86f30dea 0x18d436d848501f6 0x3e0b1800f09aa)) (q (w 0x1432242c7dd0fe9 0x33ec67244d58c0e 0x32c3e5450d9a02 0x7ac172850c8c6f) (w 0x227e29884508f97 0x42320f3c3a503cd 0x138423b847f015e 0x11de04584ea815f))) (q (q (w 0x11fe2a68719101d 0xfa270c76f0db9 0x3c1a0e1c1af0386 0xdf61be83b5184e) (w 0x15361fa854f0e21 0x170a3b7c3b91c11 0x4b4435480f88a2 0x5e42b948a18256)) (q (w 0xecc097836082f3 0x1f6c38787190e7e 0x9a438b84330cf6 0x166c661826b04de) (w 0x20ac3be828f0936 0x12402187c10f36 0x1f343e787d3067a 0x190c0cf8edf039a)))) (q (q (q (w 0x17a40f7837905d2 0x7366818ee0825f 0xfa135c5290de5 0x12dc37943798372) (w 0x1c5e8c086f28867 0x6418f47db896e 0x51401f40198036 0x22b64088640828b)) (q (w 0x74c3448811062d 0x17fc0a1817b058a 0x1bda0a1c231101a 0x2f2488642c5a1ae) (w 0x1a6a18bc55d12ce 0x12413e480d8966 0x20462fd85c484fb 0xb164d785250589))) (q (q (w 0x3e72459c34f1841 0x1d5406948b7a2f6 0x34e05d80f30eb2 0x12dc2a88e330aa5) (w 0x15d42c940f38966 0x1bcc25184ed0112 0x115c25984b701e6 0x140c0694553945e)) (q (w 0x160c0358dc1027e 0x3c7408381f519ca 0x1f0c4128a91081a 0x212c52a872f0f26) (w 0x13242f3884d108a 0x7d628f804f05de 0x1bca2bac2df1d31 0x3cc2a986e10d82))))) (q (q (q (q (w 0x3ce2598a2f096e 0x15f22a9c1c10849 0x173c2e440a38146 0x1e8c28284470b66) (w 0x84436e856910ea 0x2e3c43b87bf064a 0x16ce71088510a26 0x24344a986fd12b9)) (q (w 0x3d844b046c1918e 0x231c4a786c106ae 0x1b4c448890d04b2 0x3c4484143578da2) (w 0xd5a3aac39d11be 0xd5e2d983cb0782 0x41341ce8e1112c1 0x1b4444882410da6))) (q (q (w 0x214440091db235a 0xd5c10d85e10dba 0xf2c1e085690a26 0x16c46f142418b66) (w 0x214443883290dba 0x20244008a970f7e 0x3a42b485130a0e 0x28c2bf42418482)) (q (w 0xd5e10286508147 0x25742e78d391605 0x19465bc88e68b63 0xe743accd970de9) (w 0x12ac83d48d3929e 0x28c77a844c91b3 0x216440088250a0a 0x254a051c56910a2)))) (q (q (q (w 0x28c36e85b10be2 0x1b4446983d107a6 0x22441e085130482 0x28e36985b30796) (w 0xe74051854122a5 0xf2c44883c1129e 0x28e82686d30b66 0x4532120c2fd05f5)) (q (w 0x4cc04b40a38146 0xf46075850685fb 0x54a1e9cfb50e45 0x1d7c379415385fa) (w 0x2c418c42fd896e 0x19b40178c2317ee 0x1e401682ab20f6 0x1c8a017c39f088a))) (q (q (w 0x154216bc2e705ae 0x8c441d42e789c6 0xe7e14383ac8633 0x222a226c5570de5) (w 0x16c603186fd04b2 0x50c11584490c61 0x6b401f4143868a 0x125c23045b3837e)) (q (w 0x7f458446318932 0x20ee67085068dfb 0x12ba469c4b70df5 0xd1412d811300be) (w 0x122c27484b891bb 0x21fc09283190d52 0x18040038029004a 0x6f404582ff0392)))))) (q (q (q (q (q (w 0xd141e283e3041a 0xafe15f86f2804b 0x180c445904d2339 0x413451542f985f2) (w 0x18b415f82f88633 0x940fd81c50d52 0xbfc0e483c507c6 0x96106808b1116)) (q (w 0x940e2c05f0419 0x940e2825a804b 0x961a2823105fe 0x71611580d9106d) (w 0x145c2248cd90191 0x96c1988b148393 0xd140de830d17aa 0x28b47b089d300c6))) (q (q (w 0x44a15fc025083a 0x104407c41138482 0x3e60898003061a 0x36417cc6d31625) (w 0x53419882bf1af2 0x3e446e84250456 0x3e66158113068a 0x2c5a15fd04d1d0d)) (q (w 0x2f5401f42ffa09a 0x46c1e2c0f50662 0x8ac15f82ff00b6 0x29b40898345045e) (w 0xb3c2088140857f 0x44c001834511ba 0x94461f811a8007 0x184461f42ff861e)))) (q (q (q (w 0x53402f8d7904ca 0x44c1a282ff084a 0xf1217fc0030456 0xafa1e2c003045e) (w 0x3e41e2800305fe 0x18e0318b1481f3 0xd1402f8251095d 0x2572128c0030226)) (q (w 0x12e215fc9610c22 0xd14128812301f2 0xa07cc113078a 0x44c128811b038a) (w 0xe07c8345078a 0x3fb207cc1a51211 0xc089c9631f16 0x2cc417d811a834b))) (q (q (w 0x29b40d241c5868a 0x9464a986d3034b 0xbfe0e084b90249 0x69400182052099) (w 0x1b4436982be878b 0x12be0d280251ec2 0x53427380830aa1 0x7ec0fe82950aa6)) (q (w 0x69436d8025068a 0xbe40e0800304aa 0x12bc25c82ff01ae 0x6948b681a5068a) (w 0x311a012c3c504a2 0x9601281a5083a 0x69401286172099 0x20e1f08140804b))))) (q (q (q (q (w 0xd140eb8ae5059e 0xcc45ea41418006 0x3d4167803f04c6 0xd140038029038a) (w 0x940a08b2f0006 0x9627382948007 0xa0a0c4ef08f1 0x5ec0e94003858e)) (q (w 0x6761a2822b033a 0x3d020e2c5df156d 0x12e409141d780b6 0x956055910084a3) (w 0x16ac27d84f30249 0xbdc8c542638c5e 0xbde3858a52858f 0x25643698ec11401))) (q (q (w 0x8fe1a2823e85f3 0x98e14180b304c5 0x408217fc4b52341 0x45648be42f985f2) (w 0x6fc091433191d6 0x18c55b412380be 0xfe469b81711cde 0x15a40018345129a)) (q (w 0x46a031c2f912ce 0x16c06c83eb028a 0x8bc1a28b1300c6 0x488482310456) (w 0x20bc064406392ce 0x5143e28360828b 0x1e843bf846482e3 0xb5c4198051125a)))) (q (q (q (w 0x1d743ad80c90e72 0x5c4094812b01de 0x7240a287d10812 0x254c4b18449038a) (w 0x2a4287852d0a5e 0x2c06c811b0242 0x3ec190823d1626 0x8441d9888905f2)) (q (w 0x2645c4894d0462 0x51c198819900be 0xd14884822b00c6 0x4b4094883e8193) (w 0x23ac06a8b1281df 0x2e2403140d5868a 0x8ac06480d506f6 0x18e1a29109045e))) (q (q (w 0x32622282050059 0x29aa031c0632305 0xa4458940d5868a 0x3d41a2805f195e) (w 0x51606a8d1a8253 0x74c0ce825d1625 0x3c5c8804171868a 0x2f420e2c34503fa)) (q (w 0x259c0e28b1300b6 0x22741a28171231e 0x95412d41c588a2 0x16c06c82050192) (w 0x4a413141d3868a 0x125424081dd00be 0x2c4c0fe8f452202 0x18448c7896703a6)))))))) (q (q (q (q (q (q (w 0x22740e48211038a 0x5142d8845112a6 0x37c07a80d512c6 0x18e17c834500c6) (w 0x18bc25c910b0b55 0x6fc094828301ab 0x440424a81dd00be 0x2c4c59981fd1e8a)) (q (w 0x4a6031834512ce 0x4a6094822b1625 0x258415f819d1625 0x35cc59b41458b2e) (w 0x31144178b1310e2 0x9640a286c10892 0xd1407d823d107a 0x516094859705f2))) (q (q (w 0x145c2248cd91889 0x16c42288953113a 0x37c094800105f2 0xafc0b84129828a) (w 0x51407a812912c2 0x196404041298b2e 0x14d429381bf20f6 0x22f409280c9155a)) (q (w 0x16c10284b901b2 0x412c03183450252 0x4a617f89628103 0x4a2012c4e30049) (w 0x2e2031c0630102 0xc147a18075004a 0x22414882ff000e 0x32bc0034025868a)))) (q (q (q (w 0x22414880250462 0x72455b4025868a 0x185c30a8e8705f2 0x222c12d82650422) (w 0x49406f80250406 0x22414883050246 0x10b48934025868a 0x2c5c03a80590172)) (q (w 0x22414883050222 0x9202cc50f068a 0x1b4c03140258972 0x80417f8b168103) (w 0x3d401f8291058e 0x940408251068a 0x8040034025868a 0x6b401f8291058e))) (q (q (w 0x961a28025037e 0x4402040c4510b95 0x14ca07ac22b07b6 0x1d47a18c7f08e6) (w 0x28b48808345060a 0x4460d289ab0002 0x46c06f8e9300b1 0x173c02d85331d0e)) (q (w 0xbe422483451e86 0x440402d80251f1a 0x6944d58001145a 0x44041ed823113a6) (w 0x26ac0008a2d068a 0x44458b805b034a 0x19cc07a4025962e 0x26ac0008a2d068a))))) (q (q (q (q (w 0x960128059834a 0xb42218c9120f5 0xa5488080b500ea 0x80412d81d70462) (w 0x3a1c258834500b6 0x6944d58001145a 0x962cb802500b2 0x3a1c06480752201)) (q (w 0x26ac02c8001145a 0x9450b805b034a 0xb403a803e804b 0x14b4743843d02de) (w 0x16c10082c7004a 0x249c1a28059162e 0x10f47548532804b 0x96402d83450a5a))) (q (q (w 0x4516910106da 0x14ca016c1a51356 0x249c1a281bf0972 0x5a431d883e80b3) (w 0x28ec51c8c7b0ee6 0x207442084090b06 0x37c0cc8dab0f9a 0x2a4039811b120a)) (q (w 0x1b641c38a170192 0x22d44df8e8700c6 0x16c00282e9068a 0x176c17c84490132) (w 0x3e3426481a51356 0xb44e9894500b2 0x3d3202cc927004a 0x218c002907b1d0e)))) (q (q (q (w 0x4516802d08a2 0x96c05581a51356 0x16c1a280590462 0x45169101124e) (w 0x1649381a51356 0x201421687771f25 0x307431781430b56 0x96c44581dd0892)) (q (w 0x17c1a28f8d092a 0x10c2016c2f92202 0x35460e405990c6 0x274c14a81dd005a) (w 0x16412d80b30d5e 0x440402f82610ff2 0x28b41a28f45092a 0xb60d289ab0002))) (q (q (w 0x14b451b86d900c5 0x9843fc8b17005a 0x440402f834500ca 0x6944d58001145a) (w 0x160128927000a 0x3e2c012cfed00c5 0x249c0d289ab000a 0xc447c58264800b)) (q (w 0x28b41a2910100be 0x18440d289ab0002 0x26ac0028a25004a 0x28b2002c927034a) (w 0x34c2012c00100aa 0x249c002833f0462 0x9601289aa805b 0xb600288e1005a)))))) (q (q (q (q (q (w 0x166002802511c1 0x113a032c33f02f5 0x15c2039cb4102fa 0x1d619b817d096e) (w 0x52427686690b59 0x6bc36c8a1700ea 0x43cc0398a2d1ec2 0xf8419f84571402)) (q (w 0xb3c1268253144a 0x258c0bd830f061a 0x249c02c833f059e 0x1941674073805a) (w 0xd5c58b4065924e 0x8ac4b186d9142e 0x1cc4e9892700ca 0x9600288e1004a))) (q (q (w 0xecc1f187e11459 0x1b34316822480cb 0x24c01d40738d96 0x3e1203ac37f0196) (w 0x5543b880a70e42 0x24144ef83a9036e 0xd8450b812700ea 0x22d44df837f0db2)) (q (w 0x2641d98a2b067e 0x1d61eb8891029a 0xe9c2ae81b71e79 0x285c33582a48127) (w 0x32c18f86d903be 0x99c0938093120a 0x29e1d3835f06c2 0x3e1409381fb06c9)))) (q (q (q (w 0x6dc03b81590126 0x29c1c0890513be 0x1f1c03a8945074e 0x289403288770f66) (w 0x22440a683b31456 0x1b32032c96307ae 0x285c308865d20da 0xcfc0a680650db2)) (q (w 0x10dc49c8a2b12c6 0x94016800511c2 0x274a002c92700b2 0x2ae2012ca011ec2) (w 0x285c58b8f8b152a 0x28ac4b1822b0db2 0x164938005086e 0x2d02016c1c30849))) (q (q (w 0x15cc25b405982fa 0x1d629888a480cb 0x24e00085f91291 0x3192053cc291289) (w 0x38b44a240a981be 0x32661589448157 0x2ac219818510cd 0x1f544418fa081ab)) (q (w 0x23a40cc83831c3e 0x361c37985410aba 0x188430989370992 0x251400089492192) (w 0x362449680d510ce 0x1f5c4a380c91266 0x24bc29780a71216 0x2314055894514da))))) (q (q (q (q (w 0x32636c892c814f 0x250c30680d5927e 0x23144a280ab014e 0x2ae0bf8572814f) (w 0x24b43eb800f128d 0x1b9449f878f0c42 0x29c25986e10b9e 0x188207ac0c9128a)) (q (w 0x12cc37441118966 0x1baa08dc34d0c36 0x3b3c49d4123869a 0x195c7d84125926e) (w 0x24fc3098124824f 0xd34485821b0192 0x24bc05386e10dca 0x12cc07a89451bfe))) (q (q (w 0x188406a40c9928a 0x251425989450192 0xea409386f48193 0x1ddc74b893a81ab) (w 0x13c4968e650ece 0x143c4a189370992 0x37fc34080610c26 0x32405383431a92)) (q (w 0x242c4a280d511d2 0x139415883d281eb 0x1cb45f28bdb04fa 0x1d9c07280e114c2) (w 0x147c7328e3d0ec2 0x24dc10d8943009e 0x173c30985fb0c1a 0x3244a28935110a)))) (q (q (q (w 0x323a070c0a70196 0x206c13e8f591aee 0xac40ef81e303e2 0x2f945ed8e3d09ca) (w 0x13c2cb85e30436 0x13f43f140e58a3e 0x221c2d441259792 0x2fa42348447085a)) (q (w 0x4944a185f50992 0x1cb43bb80e50c42 0x39943b0876714c2 0x24d449b804f0a3e) (w 0x29c06589450192 0x45ec485892f01c2 0x3d44a280d511d2 0x219c4a28cb9125a))) (q (q (w 0x3863af86f481ab 0x1a9206ac0d51259 0x21344228a551d06 0x67c6c485f5014a) (w 0x1a62072c51f009e 0x219a07ac08f0ea6 0x32407289431466 0x242c00089451292)) (w 0x29c06a89330126 0x45ec4334093925a 0x25144968093126e 0x127))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(1,106115154387097),(2,136351723749416),(3,1327236),(4,84628386437720248095547414),(6,999917878492004448),(7,344407132190505754661962692927077289992217),(9,846776793020416028),(12,1387146622408237061),(15,9187509983536232071320),(16,138550008258604),(17,212945636025510547506212257796),(18,74960780085759623610294369),(19,41875550108572500209479062399088656517),(21,4219248810406530747288944932692101),(22,7121298997547969658976),(23,39881485020772211170624449615529934981),(25,11363433064927097757716),(28,1121522214451314790),(29,6368840042372337305821100747309060),(30,8855504611853881311290),(31,11678236816),(34,1080970026125492282),(40,9740061028098951421956),(41,9740205143287027277828),(42,1148483880039546905),(44,9408843886423996555423),(48,136904567095398),(49,824251650809536564),(50,139103188000926),(51,900812295256481924),(52,900812294652502148),(53,10330573032681254363144),(54,11585127267880887640093),(55,742798178566701107933872422941),(56,138542827675677),(57,76775681921121956176199783),(58,136902687375456),(61,102815948365981),(63,1121522215793533081),(64,130855306838118),(65,7121271975399778410649),(66,75264081699544476282822759),(67,9187559518732140019735),(70,77076142272404161912217757),(71,136905372803174),(73,139099764621356),(74,13614192579538177155113),(75,132504104607902),(77,31133049917338538226163732),(78,1787984032748314628),(79,111225344864159679268397065),(81,572023679639806007),(82,7464558117719842023722693190615065),(84,3062923655733699649749763911893060),(85,14966841441),(87,42207877501355026656426605706725875808),(91,132503030833310),(94,136902687793254),(95,1950072933779144723),(104,125907571646617),(105,212942009174246711825828847620),(110,83572884013085),(112,139100838297644),(119,2150123604822501389363800002658310),(120,227060358823991),(121,9372067455029222309961),(122,140204444622950),(123,855785096552366232),(124,76775644883490027472691228),(128,1085496168627871949),(133,66497856896844568011686036),(134,1139547610694852809),(135,108862792130662),(136,136904566423648),(137,136350784594040),(138,140200686117008),(140,136897721016344),(141,1121528811319795808),(142,11474338737941583159369),(145,1121528812863496361),(151,347106791653561244955461308555216248053766),(152,136902151053414),(154,140200551866512),(155,631407757753843346914694824069),(157,11806353092076256993309),(159,106389051190798418794749973),(160,4868313156636005469310303903744097),(163,140200551833744),(165,415974451855563279319819296788),(166,106115691372688),(168,2064632),(169,4888605466434945753940263481614484),(173,136905372663977),(176,210015244001311),(177,9335174023511216169024),(178,1396168115448373279),(181,2109620689266770942332214974791685),(186,106114751766686),(187,72542928694232192385818678),(188,14966546529),(189,101167352037535),(197,132506789388390),(198,15089873537195483340806),(202,11806425149670160572433),(203,106389051217824415410790417),(212,88521357631584),(218,88521223381088),(220,88521223315552),(221,106113677893728),(224,106113677860960),(227,5940563246247708852321),(229,7084274890716094791777),(230,3813571725788089092477206226161504502144958470),(231,10920940892388331905032),(232,11474446827631376261193),(234,124825317383255969222696995),(240,15237474508084322050083),(243,1121502422369673373),(244,89464311009554755215458329),(250,61312933467957664356735874309363597337),(251,9335174023512826839104),(252,11437553330685313736729),(261,125355869667493),(262,869295343665283174),(263,1139516821147672745),(270,99135754568056224639819793),(273,9298019303495060914296),(275,855785096552423587),(276,1031432078150107238),(278,1121505170209136742),(280,100616656707686),(281,100616522457190),(282,100617059360870),(283,819750800968704162),(284,783718705347731559),(285,819750800901554279),(287,55314776475501594624000133),(288,869292046204280985),(289,10920981453922304860198),(295,9335174026812233982121),(299,10367507070271844188192),(300,1630311),(303,15369347237),(309,139104060285024),(310,11437445232199628939305),(314,16644964464),(315,1058441031329284259),(317,2109610787560398836092710112460808),(318,89464680084040121072164881),(320,106114550341789),(322,4787228079226556281432398797979805),(325,911158025127218641355399340069),(332,1148554810352009318),(334,15302393920),(335,1945606721976852550),(336,10920981438528873611281),(339,76472712416232191306178581),(340,8892177417026584002700),(341,71032841357924768882655372),(342,9335174003719402758301),(343,106390158035981836828803097),(345,1612345848115896367),(346,131957435752551),(347,13208364209916567085103),(350,130870278536229392593797158),(352,819752450236145829),(354,9372085503515880833088),(355,55617339998828973620756616),(357,75262421429518648862384231),(358,16980500668),(359,106114751733918),(366,13577312601638340780073),(369,12618144956902162227225),(371,8117540280463371935840),(374,13208377720163478659113),(377,1785032802502925514603269586100244),(378,108208269550728013725229097),(379,9408924976507130470472),(381,106114550341785),(382,139095737892908),(383,136901479833696),(385,1148524020469530807),(387,8892393618947433750630),(388,13208332683068834390054),(389,71636418769958504596865160),(395,1144053409747542142),(396,138555109965948),(397,1967574488935790530401647559155737),(398,15302098972),(405,15705120965),(407,138548934516764),(412,4888568327327072827818845402079356),(413,13221798050),(414,97020466443138347389263913),(428,9334921798840795529369),(429,72542928694254735662645351),(440,1121528261027111024),(441,131407545991220),(444,783714856452989024),(445,102258943959069),(446,37783101291024319775170601),(449,96718234970215893875105821),(455,96718677692073662367473689),(456,11806353092075317469213),(458,13208377722364784074822),(459,1135012669683114037),(460,279803768724151307705702940697),(463,864795044787486765),(471,10201538584),(472,136903694753961),(481,106389641527147773028466705),(488,12617996333166656675859),(490,89464680084046718611824678),(492,869299193969369241),(495,1085497268340342886),(500,103367843486943064869093398),(504,105561170247744),(511,34155954726160522683949092),(512,140203907735654),(517,139103792046285),(521,139103993372892),(524,240186966203243294590826127368),(525,16980123821),(533,139102986543277),(537,16980476000),(538,1459221259950268420),(539,2031741),(540,132506722279625),(549,59485184133954048180570436418668724230),(550,139102985781348),(551,140202632290487),(552,1638599),(553,2398355981898612973593),(554,8892393618948104921257),(557,1967611635297845658095384078295062),(559,83571407069208),(561,127556637286502),(565,8519243417109728885767950257487897),(566,299615645646431282466164056109),(568,1139536613296283801),(571,941364485729673313),(573,8117414164280642871429),(574,36574175403855696391274537),(575,37480611536681379310354460),(576,77075773301490041740353689),(577,1148550411500191846),(578,1463728159052103746),(579,1824016129241743426),(580,279803768797938281252567457817),(582,100067035119783),(583,11806353092075653038109),(584,10957861432924001722409),(589,7221280614359363798183568682098724),(594,16980222149),(596,106390158108042179981795401),(598,900812292034994279),(601,16711884896),(602,136903761535072),(603,16980353120),(605,9408920444869084110951),(606,144296839352552605758951502419591453343750),(607,1139547057784029212),(608,1860047126223708198),(616,12396644407632368042000),(617,9334921798841265365145),(618,8892389116999154401382),(619,9335137999664684048585),(621,132505178579040),(622,114912723607648),(623,1139543212245459046),(624,36573843403010711197777952),(627,132505178087520),(628,1080978823225868385),(629,941364485729419361),(639,8154348190872022229128),(646,279803768023161510011229995033),(657,109961364316249),(658,139103993077933),(659,14832345184),(660,139103053652064),(664,136903761928288),(665,7969822190145161535621),(666,14832738400),(668,51508923621792879963710693824400588804),(669,136904566931558),(670,136902083477568),(671,1932095923363209242),(678,140200014766176),(679,140202699120736),(680,990910679237263456),(682,999920078052130912),(683,139104126632036),(685,129757741654118),(687,1080994216724201616),(688,1135028615823720545),(695,136905372541112),(697,14966571105),(698,34155954825249611298906159),(699,120959769190533),(700,16980082784),(701,108203546837467422882455593),(707,299615645498785259635716915229),(708,16107118704),(709,9408960980014241022112),(710,1139536614571737276),(711,136901546942560),(712,13023838200940886155293),(713,999920078052008032),(714,132507191836774),(716,84628386433217749590450201),(719,1139543212245155942),(720,972891882479943776),(723,1148550408681480294),(727,1693419985244069913),(729,95668317397088),(730,1144053409479696510),(735,111225787599528249327460393),(736,131407277252710),(737,130857454583910),(738,130857454321766),(739,170437120548886),(740,127556637737062),(741,130855172620390),(742,1080995317913337959),(745,132506789159014),(754,83571004678233),(757,180759195041015678651917811721),(764,1148510821765619737),(765,136904835899494),(766,136904835670118),(767,128108473950310),(770,8855486619451510816871),(771,132507192090726),(772,140203773485158),(773,140203772993638),(783,132507191599206),(784,136904567357542),(788,77078208510414495778406502),(789,15495773987504701005869),(792,99135939067030405934293062),(795,34154847867463557793947673),(798,38388006967746290587639849),(800,125907571605606),(802,1022571720197425513278413840422),(803,1031434826929086567),(805,1337602078234935316),(806,869295344202227814),(808,1139516819871432732),(818,1139543212245393565),(827,139104865853560),(828,31435650307131915578294289),(832,1121528813735911607),(836,97318390276254),(837,16980476109),(838,812122821726034709945124069384),(839,75264081857187507617464422),(840,139102986444987),(841,15053110678730052517934),(842,1062975417483550822),(844,1148550411701502054),(845,136905372663910),(847,75264081771615265467179110),(848,140203504681135),(849,1148547663123529830),(850,96718234970215894344867865),(851,1071984266945257574),(853,15237474527328661594185),(854,1121526064956604518),(859,2292152473388247436163924824924185),(887,1139536614571647149),(892,9335174016364389597237),(894,125907571646627),(895,257511175429775839270266994696),(896,240188780772721979184090939424),(900,106390084249003342296588320),(907,16980517084),(908,1751958535203815490),(909,14499438098204019703812),(910,9335174030110769070182),(911,14647012050793696116740),(913,1783450743219552262),(914,520009945263154331902782951914856830443526),(915,139104932896969),(916,3088713),(917,13023824702788266934294),(918,3481897),(919,3547417),(920,1860034479021023257),(923,3252489),(925,2760969),(926,3300651863962746514136990435403236947538280452),(927,1751925545827958790),(928,1765436344710070278),(929,60450091401854050543935513),(930,1805968741356404742),(931,1860000941231734803),(932,1661864000788856880),(933,2292152473388800928571324677619744),(934,76775645027645354099114086),(935,26599578044244082919940116),(936,1878052727834763290),(937,16711737446),(938,9334921798839654285336),(939,75264081857186408105836646),(940,1139514067334758452),(945,8560181062994285052006),(946,84931208228988104170799129),(948,3514649),(949,3449113),(950,9408979017502763098214),(951,11806353092076122890271),(953,111225344837137533896089645),(954,1148554810351992934),(955,3481929),(956,3481959),(958,3481969),(960,12101532535098593320967),(961,125907236135076),(962,85766269542445),(963,196819561537543),(966,3449129),(969,3547433),(970,94568469504061),(972,1121522215793655910),(973,3416365),(974,3481901),(975,3547437),(976,3514697),(977,3514711),(978,3416379),(979,3416373),(981,1265544484197007380),(982,136901479964774),(985,3547445),(986,227052842434582),(988,7121289990349184671904),(991,3547447),(992,3383611),(993,3449161),(995,3547451),(996,136901547073638),(997,279803768023161512760277540889),(1004,1769972933713297474),(1005,16980516960),(1006,3252549),(1007,2292093042594217275201951136686100),(1008,1720444884228038718),(1009,1139543212245418086),(1012,140203907334246),(1013,16711753830),(1014,1085497267937640550),(1016,136902151168096),(1017,1080961228892078239),(1018,1783483732595408962),(1019,11437819078802019901478),(1021,9372026982013452468326),(1022,36574175336290705454956569),(1023,1139536613564973213),(1024,3383639),(1025,1139547610291740841),(1027,314468205850091591984893730852),(1029,7379454300749256532008),(1030,136905371730016),(1031,130857454600294),(1032,1121527164468248678),(1033,1031433177661751398),(1034,1080989266169634919),(1036,6287802019076682445849606809059332),(1037,163424709612943488351884935172),(1042,3514721),(1043,1144053408941981792),(1045,3416421),(1046,94019519832167),(1047,3449191),(1048,139103590490214),(1053,12618721468781823713302),(1055,262470491963644309505084358662),(1059,14610105065593773359110),(1060,138549337817212),(1063,215421515808933400127878594564),(1065,3088753),(1066,8032626513990053603891803133820934),(1070,4464621025928092917792),(1071,125357747929141),(1072,1135037413594202224),(1073,1148547110884655206),(1074,74960411407617964070862950),(1076,140203504681062),(1077,262470491963644302907209203716),(1078,55617303037778584380014728),(1085,16712007776),(1088,415961757322706005379592093700),(1091,8560181062994285076582),(1094,15827770334388765138966),(1095,57430913249740898260287591),(1096,1523770),(1097,1117002665797935145),(1098,16980418656),(1099,55011880640527521374502937),(1100,1139536611417333862),(1101,136904567234656),(1102,1031433178601300070),(1103,136903761911904),(1104,2150123604822501335320604474130436),(1105,1121496923871846502),(1106,136903694819430),(1107,56826413392396192471875724),(1108,628950013407439397946630979687),(1110,1031434826929193062),(1111,1085496718383431782),(1113,136902688120985),(1115,139654688481406),(1117,1080995318114664551),(1119,1062975417483559014),(1129,139104060145760),(1130,1135035763789889564),(1132,15906717917),(1143,1135012671696379957),(1148,128656551936028),(1152,136905372401766),(1162,2576128492272046993798200480104454),(1195,1139516821349032090),(1204,837769594772398143),(1209,89464680079549716725309476),(1221,89464679944441726964629529),(1231,128657692524572),(1243,125354794983452),(1249,1139531665762648237),(1251,1134996177076527228),(1263,1117014211945234460),(1265,106389641527147773028442129),(1267,11806425167262682415121),(1269,1121522216062230676),(1271,11806425149670294986797),(1273,995395581528948764),(1275,1067479014090604588),(1304,812122821726079750340384202820),(1305,139104932995301),(1309,106389641527145573267013661),(1311,13208377720715449131055),(1312,12618009843414642122777),(1313,13208364209916567019561),(1316,628911623518638018466926559257),(1319,864796144299327633),(1320,9408699769036830245020),(1322,3547457),(1328,3383607),(1329,36574175444402937182822429),(1330,1144053404110143532),(1331,255035295425023585710525194272),(1332,3383655),(1333,16711614617),(1334,16711606425),(1340,1121528813735747748),(1341,136905372475561),(1342,9187564026181668372520),(1346,136904768495769),(1352,11806353092076257017881),(1353,16979435581),(1354,1139547061073256568),(1355,3449175),(1357,572008833682432038),(1358,139104060145821),(1359,1139536612423999645),(1361,11806208974138462412825),(1364,9335110950025614958756),(1366,129757741818020),(1367,3449209),(1369,3383679),(1371,13422764104),(1372,129757741351045),(1374,1144051209113960601),(1375,38387564223370525569056809),(1379,11843246596168608317472),(1383,136905372770520),(1387,127558718529700),(1390,500914421643819640010762882085025894088710),(1391,2547993),(1394,8560118009301034098824),(1397,3137889),(1398,38387453493361539474456656),(1399,1121522215793655977),(1409,129757943210185),(1411,127558718398628),(1412,125907571646628),(1415,1121522214787023001),(1416,139103590383789),(1417,10872717364),(1422,139104395731117),(1423,36574175403855696391118880),(1424,139103590424749),(1429,1860056472475148375),(1430,101167351906343),(1434,140203706007647),(1436,140203706032311),(1441,36573843362462369485029408),(1444,136904768299161),(1447,16980475997),(1448,16979435613),(1456,138550008356925),(1459,9298023787845046935576),(1461,136902688121001),(1463,136902688047273),(1465,66526963769396),(1468,16980123805),(1470,1031445275444060308),(1472,136905372664009),(1475,1148521271623278762),(1477,139102986395805),(1478,16980074653),(1479,1720444883154165822),(1480,76473450493251442659688617),(1482,19647258416743740181053460),(1483,16980484269),(1484,7140004939524117465482027539824672),(1485,16980344941),(1487,139102986403949),(1488,111225861386506744732852297),(1489,136903694753945),(1490,846779546565075101),(1493,19647000139802112772251668),(1502,1085496718383685828),(1505,11806488200064943972400),(1509,127558718136453),(1516,136905372770488),(1517,89464311009554755215458312),(1519,31133566376633007266406436),(1522,1396172513494884393),(1523,1693419987324706841),(1524,812122821504678280811744927752),(1525,1693419986854944809),(1529,36573843362444225194147860),(1530,1396148323769245737),(1532,125907840114851),(1537,84628386370159656615223316),(1538,136904567357641),(1539,2048741269480400219812491260272662),(1540,2292130184724847454198364400459796),(1542,106389641527147773028802592),(1543,2695489),(1547,257511175429753319072771342344),(1548,299612925157436709688140177437),(1556,16711491737),(1557,16711688345),(1558,13208364209916567281737),(1559,217895582757038166813528195080),(1562,106389641527147772021833753),(1563,106389051208817216625811481),(1571,17046683769),(1574,217897094172621145327458762760),(1577,139654889193525),(1578,17046683773),(1579,17047715966),(1580,2398355985748178812960),(1581,10957861432924001845286),(1582,217903743338447527280149446664),(1583,1143983581094944841),(1584,92369782481033),(1585,139104395952333),(1589,1540314091594899526),(1590,66497856833785376866992273),(1591,12618009845614873600070),(1593,1062977070777573509),(1596,139104396026057),(1597,111225344855152483302449200),(1604,1026913077574344741),(1606,855785096551391255),(1609,9408708775136103604384),(1615,8412471985915394564120),(1616,140203907702974),(1617,1058450378654703789),(1618,1058450378587480221),(1620,210564597743704),(1625,1396163716931960857),(1628,136904567169193),(1631,1121523864054538393),(1635,1396149973036687401),(1636,89464237222574612355031048),(1639,138542827675707),(1640,1139547061341356152),(1641,13614165527149926465544),(1642,2292179711696774707165239630397465),(1643,111225344855152482161369129),(1646,314463368523481624088825462792),(1648,17114316895),(1650,99136086609449551411879961),(1652,31133566376633007266439209),(1653,13577871053491303743536),(1656,2150098839976533167854894152990724),(1657,2292174757820739162940200003551238),(1659,97020134343202075430125576),(1663,742796666782169733297973993489),(1664,89464679944432381115793433),(1665,2150175607069896720337866078683142),(1666,1139543211641413805),(1670,99139259480963673854910532),(1675,3800358072197025439769),(1680,139104060407869),(1683,3023201),(1685,1265563178243907606),(1686,128656552149046),(1690,15705145396),(1692,139104127590452),(1694,2398315445104255696916),(1697,15302066200),(1699,128656552230976),(1700,136904768495799),(1704,17114316911),(1705,11806488200064876650521),(1706,1139539913710731452),(1707,38387564232380474274070576),(1710,1720444884228038750),(1712,14093884491596093202491),(1713,1139536614571606189),(1715,128656552034344),(1724,7121204404911619604625),(1727,10920940892388331929605),(1728,11806353092076257058845),(1729,131956697178224),(1730,1121522215793066036),(1734,1139541011544252468),(1735,139104127131700),(1736,104465954168855),(1739,1139541005369638964),(1743,89464347776934416151093256),(1745,138554170245244),(1748,89464347821974261319671843),(1759,132507057823948),(1761,140203907703006),(1762,10920972448372451778596),(1764,4058752127205418278919),(1767,4685909891718998056985),(1768,4685909891718796730393),(1769,96718234826097956214775833),(1771,869298635421351964),(1772,31133086873886977576714262),(1773,1860109247556804678),(1777,1720444884026662999),(1780,2892057),(1781,38387564232380474274332752),(1783,31133308239327159508197417),(1787,84628054184646193965113349),(1789,33249297426078882578489385),(1791,136903694753975),(1797,11806353092076122857503),(1798,279807698175818435469571915808),(1800,139104396026044),(1801,299612925157369155694736310301),(1803,2089268948069116113408595908100121),(1804,1860043827621445670),(1805,255046177048825342514161827862),(1810,1265559879641776150),(1812,16712081609),(1813,28413003779731519931858964),(1815,15238159079970586419241),(1829,111225344864155832655675433),(1830,136904567234713),(1831,16711753897),(1832,17113669727),(1835,34156213156240481751449648),(1840,314467903397424396375348027424),(1842,84628386370166254490329113),(1843,129757943210201),(1846,65289263105101471140708485),(1847,14130750952647586144329),(1848,31435871654545605177712678),(1849,136905037226185),(1852,1481744757524586566),(1856,89464347812967062064930824),(1859,1116981778298609784),(1860,106389641527148872540430368),(1862,15975348768584749072392),(1864,26599578080260235085398024),(1867,812122821726039217393512292360),(1871,272378244514546306219145355289),(1873,8449581673792694198408),(1875,279804976543085203773632880678),(1878,136904567095465),(1879,136904567087273),(1880,1148519072331473055),(1882,136905372393641),(1884,1067482317055287450),(1885,29319919527920164951162950),(1888,136904566972569),(1890,1139529466135158937),(1895,3800421132487614578713),(1901,695756458033213471552994615304),(1902,869299194036617249),(1904,12618036868861905264713),(1906,1459221259950268425),(1907,139100770697260),(1909,15906676909),(1910,1139543212245229737),(1913,106390158035981287140491293),(1916,1139514622123343916),(1918,3800421132487614603289),(1920,11584834533905108541466),(1922,84628386370159656816549908),(1923,11806425149670295044137),(1925,1121528812863561912),(1930,2089306090804246212804507454439432),(1932,84628054328772927114387461),(1934,84628386370172851560062996),(1935,13208377724013984391206),(1939,16980517052),(1940,140203907358895),(1943,15301845044),(1944,1867901),(1946,14093884482798926389303),(1949,1720444883556638767),(1951,9334921798841802350744),(1953,8560118007651766509701),(1955,9408681751338913300631),(1959,684603773108674584),(1960,31133566489232894494957609),(1965,12885893184),(1966,106389051208817216156344337),(1968,4685981958111478079561),(1969,125357210992693),(1972,7379269648765816676404),(1973,139101174341684),(1977,15705350341),(1980,139103993372860),(1981,50779570405772536815624232),(1984,139103926198324),(1985,1031417234474434612),(1987,74958086829595815662329929),(1990,136345952133193),(1992,31133049917325893372657684),(1993,812122821726079750339444654148),(1996,163418362088262686699541307398),(1997,17046683749),(1998,17047519358),(1999,1058449279075852442),(2000,17114579007),(2004,89464680079549715785760804),(2010,119988322805682997972582406),(2014,108202661339699891323461673),(2016,1139543212782174262),(2019,1121515061316747316),(2023,139101979648157),(2024,210015244501039),(2025,12214804534),(2028,1085498367650930864),(2030,38387859353258007475183678),(2032,139103925928109),(2033,1139539363417735222),(2034,1396185707433091110),(2036,812120101421584147896101838865),(2037,16980222140),(2038,136354743648309),(2040,2398315446753187569689),(2044,1080989268317118505),(2050,138549740216360),(2052,58493130969887786348735114278743572510),(2054,16913301590),(2058,131956697071669),(2068,1080956273908154417),(2070,16913006656),(2071,16913301557),(2074,125355600289832),(2076,49186790657690541945617043362045624329),(2077,9187451440589568508040),(2078,138554572144693),(2083,16644866168),(2084,15301812324),(2085,15301812276),(2086,1867897),(2088,8117414164280441512081),(2089,163281637924902),(2094,138550947881021),(2095,136904768544952),(2097,31132127521590258159665193),(2101,90673421260580225223573545),(2102,8560230603689764896913),(2104,1720480069539602519),(2105,1139547060871864440),(2108,11806208975238309716009),(2109,1917132),(2110,1121498023382646808),(2112,9335101965919057543316),(2113,139104060186811),(2116,11806353092076055748637),(2119,12987503176741796053024),(2122,139103590375597),(2123,16979959965),(2125,16980459741),(2126,16980476138),(2127,1062977070777999577),(2130,139104395681965),(2131,130307497238580),(2132,96718234970215894344900633),(2133,819750800968704165),(2138,36574175403855696256901152),(2139,1080973869852729385),(2140,990910678767476869),(2141,129757741613093),(2145,8892402629997261103249),(2148,16980418765),(2149,140203907735756),(2150,1026930674324283433),(2155,1144053409278304382),(2159,16980484325),(2162,139102986404013),(2163,1148520721598955670),(2164,1139539913710534820),(2169,16913465397),(2171,111225344864155832655814697),(2178,1139536612960870563),(2179,1085498367919587473),(2182,139653278580789),(2186,139104060137645),(2188,11806425149670160785455),(2189,1117025214645706872),(2191,1062975419295572101),(2192,129757741424773),(2198,128657692794932),(2199,13208364209366676987945),(2200,132506990715081),(2201,16913301556),(2203,7464758664006427647793953608433680),(2205,9297888682611179692156),(2208,1134999469436674088),(2209,139104396091436),(2211,139104396091444),(2213,11806208974138261184544),(2214,2064505),(2215,89464975272481545563455496),(2218,27039018126277227942404603511050983243172121018374),(2219,11437553339481406758953),(2221,16644571200),(2222,139654889193573),(2225,16175112393),(2226,136352327270453),(2227,139104396091596),(2230,991318),(2231,7379400247656378327068),(2235,977366891315003420),(2236,16980418780),(2237,16711983305),(2239,138553766936697),(2240,16980517101),(2243,3088737),(2249,139654620758069),(2250,11806208970289970487328),(2253,12618144970096973111318),(2254,16913465464),(2255,2398355981899217051668),(2256,136903694672025),(2257,11363487112520941248532),(2259,8120967257),(2267,17047683198),(2269,125354526547992),(2270,1139536614571606173),(2271,9371810785588483047585),(2272,16644866101),(2277,1139514620110077996),(2282,1121522211497771032),(2285,15237582624166152822822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472778 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca2053c5fb0b45 0x24c01040c98436 0x1d5c3104021925a 0x221c31686ac8127) (w 0x8206ac5c30ff6 0x35e2010c92d0da6 0x3b82072c32701be 0x2ac38741258ac6)) (q (w 0x167423186b08157 0x182438a41278c6a 0x50e81c914e8253 0xc9a0a2c1a10785) (w 0x29a451f4149877e 0x56635782fc82ab 0xd620b7c54b186d 0xf9c2b941718482))) (q (q (w 0x351a0bfc70d0e1e 0x15747b187ff1aaa 0x144bf4185929e 0x15748de8a16833b) (w 0x6165bc81848343 0x25620d2c55d0b19 0x77c3fe41ad8146 0x147c28e88e0835f)) (q (w 0x459429786f8837f 0x1f2c75689128387 0x58c03089a10892 0x253c29e86d9134a) (w 0x253c0e19165119a 0xea48ad41c38752 0x71425986f8838b 0x6140e183a9129e)))) (q (q (q (w 0x252a0e1c021030b 0x114408741ad835a 0x7161d98424821f 0x1be20e4cb79129d) (w 0x70c5bc899b0a56 0x1b640d041c38392 0x7240e189ab0752 0x6843ff904c8343)) (q (w 0x72605188d68387 0x70c0d2904d0341 0x6941d48f5a834b 0x19c09041a18342) (w 0x430c2754067823e 0x6960d483788243 0x2ae34b80ab1b85 0x31ba0d4c2bb056d))) (q (q (w 0x159c38141c38892 0x1c7c076872283a7 0x10a4242843483af 0x28645bc88fe844b) (w 0x3ab4886422f934a 0x259c11e86d3000a 0x1b92120c33f0606 0x9461a6824d8966)) (q (w 0x1bd412ac3a70041 0x259212ec6350c86 0x3fac69a42618daa 0x8477c852504c7) (w 0x1e4c8ab82431122 0x86c2bd88350f7e 0x90c717878884cb 0x9944b38f6b0042))))) (q (q (q (q (w 0x252c10d86d512ca 0x25847e385dd1bfe 0x996372834d121a 0x994141cc0512b9) (w 0x9964a98b8112a6 0x18742fc907d0dcd 0x5543e642918db6 0x1b541414155a232)) (q (w 0x4454010428392a6 0xecc6748ee6852b 0x3fac1b942a58e1e 0x90c0108ef9222a) (w 0x19ec89788350f26 0x243410d9029054a 0x30144ae82911296 0x2e044b0828312ca))) (q (q (w 0x9944a7800112ce 0x1012152c9530db6 0x846c786f506ea 0xffc53081ef0f9a) (w 0xa944a683b504da 0xa0c4b28c0512ba 0x2e044b090291296 0x44b38291121a)) (q (w 0x254c132894f0db6 0xa962ac85508507 0x11d40568d350ae6 0x129426c903a8563) (w 0x51c1fa82b11a6a 0x1b844b3870f0e1a 0x253c000828312a6 0x1542158c6db04ca)))) (q (q (q (w 0x128c2b9903b18c2 0x34d42ac86f30a02 0x24416887110656 0x2e0414882b10b9a) (w 0x253c000895312ce 0x2562158c6db04ca 0x1f54412857f0a2a 0xdd42a0819f0d4a)) (q (w 0x18b437a86f30866 0x24345c089610e1e 0x231c4a989670522 0x253c00082832342) (w 0xade15886db04ca 0x294409781a505cd 0x1bcc37b865b0042 0xfb41fa894d00ca))) (q (q (w 0x158c15b83f3028e 0x2e044b089511112 0x25744b38291121a 0x46844638953180a) (w 0x253c36d80010506 0x1c02032c2b104ca 0x131c5348f1f097a 0x256470687cd0a2a)) (q (w 0xdd42a0819f0d4a 0x1bd437984330132 0x19ec31683b3028e 0x188c032870d0e22) (w 0x40a44a888890562 0x24345c089610bba 0x30144ae89670522 0xa0c8d088c712a6)))))) (q (q (q (q (q (w 0x9944a786db0002 0x22944a98c052266 0x2dc154406592a6 0x45d1894e825f) (w 0x2562141c6db04cb 0x41f4486869b1ea2 0x1941d986e501f6 0x2a4c20242919296)) (q (w 0x1f343dd877d18f6 0x1db413142a994c2 0xfda158c0211df2 0x1a8c38682c90a9e) (w 0x10aa15bc65b0c12 0xac415b8d350a52 0x19bc34542b18042 0x16047288e0c856f))) (q (q (w 0x23ac3ea8199104a 0xafe1ba91cb080a 0x150415f8d8d0de9 0xade01082b70992) (w 0x18d41ba874918f5 0xadc15fc6f30dee 0x253c1d980650562 0x15743ca42b192c2)) (q (w 0xa1c15f833d080a 0x8448298242856f 0x1374228867510c6 0xfbc09a85b30aa2) (w 0x25844ae82870766 0x6d42af85508487 0x1bdc1218a4f075a 0xa1c15b84b70de6)))) (q (q (q (w 0x258430290290562 0x41f44a7890d0522 0x1b8437285cf069e 0x3cc44b2828312ce) (w 0x257403284570766 0xa920dac94b01f6 0x153c01f8d3509ba 0x2e2c47542438b66)) (q (w 0xed420688910332 0x3e0437b82bf06ea 0x90c87b884d14aa 0x1c3c33d860b0e22) (w 0x24341a7894f00ca 0x21a407d86e520fa 0x1814814913312ce 0x1b941a7907d129e))) (q (q (w 0x252c07d84570dc2 0x25744b085e7036a 0x90e36d826500ca 0x1af434b8f810de5) (w 0x44cc4b386e10e1e 0x46840da82430506 0x14e40608746836b 0x10b4450881b0a02)) (q (w 0xa4c2cd826f002a 0x2fd424d8cff051e 0x29840ea879b1056 0xdd466487890f16) (w 0x190c17281ef11d6 0x222401081a10af2 0x13c25b85e712a2 0x7561d38578802b))))) (q (q (q (q (w 0x75400a83b11219 0x252c25b8691129a 0x25940da8dff118e 0x5625983fd0b2e) (w 0x218a0eac4b50369 0x3022121c869065a 0x84060818103de 0x128c33785010aa2)) (q (w 0x14641218d35094a 0xd4c302895908a2 0x12dc12684330dc2 0x231c2fc890d0966) (w 0x253c000896703aa 0x115c36d86af002a 0x29200ac59712ca 0x67c4b0902903ea))) (q (q (w 0x34d20eac90d0bde 0x156463141ef8156 0x7be4b281ef03eb 0x1b6c53d85f9129d) (w 0x254c295806484cb 0x7bc8a3843284df 0x195469a428392ca 0x345c4a5428f8cce)) (q (w 0xa4e29589528523 0x2564295874301e9 0xd3c4638a7b121a 0x1cf2152c3431296) (w 0x1e343e181ed043a 0xb843e88c4d182e 0x1bb40108b61071e 0x13c22485e3033e)))) (q (q (q (w 0x1c8c16d873c83db 0x338413d40e781ce 0x87604c84cb028e 0xac6071871f01cd) (w 0xa3e4a8828f03d9 0x213c158821918b5 0x1c240f2809c856f 0x209412380e708ca)) (q (w 0x20d441987930f42 0x67c15b82150b6e 0x27602784490bc6 0x130c0a38b3504f5) (w 0x92a073c6c3220e 0x3c74366801705a6 0x9ec39787930986 0x11242f1819f053e))) (q (q (w 0xfd43884147809e 0x39e423340b7816e 0x158c05b86cd0986 0x7b4444809d028e) (w 0xa3c073867b12a2 0x3d42f18449009e 0x253c0cf86db00aa 0x13c0cf821c813b)) (q (w 0x2dc04e8e90816f 0x254c2f18449009e 0x12cc29580f5033e 0x99402a83530506) (w 0x1b7c28786db01f6 0x276152894f12b2 0x27405bc52f118d 0x12cc79881ee813b))))))) (q (q (q (q (q (q (w 0x243204ec09d17b2 0x11244ac40e79a2e 0x2b3c7978282828f 0x1b5400a409d813a) (w 0x1944b081ed92ba 0x2744ae81d5013a 0x19436d894f0bf2 0x4fc00d80d283df)) (q (w 0x41c4c58e9708d2 0x1a945488f1d00d6 0x1cbc3c987c3104a 0x2134422884b14aa) (w 0x147c264819f014a 0x417200dc04f0bea 0x1ae1ba85790976 0x3a5c00b84cd0561))) (q (q (w 0x1e343e18109039e 0x305c20687d10ed6 0x146402785f51d22 0x1aac3f240178892) (w 0x15442b184c31d2e 0x64447585270aaa 0x254444480170302 0x10ca052c519009e)) (q (w 0x1ac05240d39a72 0x25644b083210036 0x1b941a981ef0bf6 0x40a448680fb0dc2) (w 0x2744a786db0bf2 0x334c87b401b80ca 0x170c2e4867b0422 0x11aa035c5f50bf6)))) (q (q (q (w 0x25740358e970f86 0x17d402784c903aa 0x14ac4ac845112a6 0x40a400d850f0966) (w 0x1b6c4a785f9121a 0x5fa00dc09d12c2 0x17ec2e140a58cf6 0x19ec59c894b1dfa)) (q (w 0x25844ac84511c96 0x4fe22b801b013a 0x21143e1814719c9 0x75604e8961027e) (w 0x75401cc69f0071 0x33942348447085a 0x6c09f88450f86 0x17d411e84c90a1e))) (q (q (w 0x4fe027809d12c2 0x332401041d59e5e 0x7be02786f7074e 0x15640bf86091a69) (w 0x1e4c0ea896503de 0x4fc4ae801b109a 0x97405286b483ab 0x7be31f8c7a814b)) (q (w 0x2960f780a512c9 0x25842fa801b0992 0x4fe09f895d013a 0x7543e18e9712b1) (w 0x143c027813f108a 0x4fe04e89610992 0x16dc15c842f0399 0xc240258f93072a))))) (q (q (q (q (w 0x1f0c4ac8e970892 0x2104422880114d2 0x174426489511112 0x2574098809d12c2) (w 0x1744052801b1972 0x243465c813112ba 0x2584264850f027e 0x732025c01b013a)) (q (w 0x29622483950566 0x15ca09fc0e91119 0x252c227858b1d62 0x3394486834d027e) (w 0x6c04e89610f42 0x10920e6c9590892 0x1cac74441d582e6 0x158c2e3871283df))) (q (q (w 0x10920f7c0e903de 0x3a40f781810b8e 0x25841a68b391296 0x7be4ac801b013a) (w 0x18147de8d491295 0x16dc33d81ef121a 0x11240e687bd1066 0x6c22b850f12b2)) (q (w 0x179c2cb804b05a6 0x31720e6c09d12c2 0xf9404688eb0326 0x252c074870f0766) (w 0x11442e186df1672 0xb4c22b850f12b2 0x24341728021009e 0x2584025801b0262)))) (q (q (q (w 0x7be0e6808d813a 0xa1403b830b0ce1 0x324c08a83e700d2 0x44b4140842308f6) (w 0x1ac210ecb79074a 0x99631f816f1a4e 0x9944b283a704c5 0x182c304821d11d6)) (q (w 0xb9401081ef0cf6 0x179c0e68131121a 0x115c28780fb0b2e 0x6c04e89610992) (w 0xe20e6c04b05a6 0x11a421681471972 0x20841cc87c3088e 0x143c0c9816f0a96))) (q (q (w 0x259402785f50992 0x243417280211642 0x257400d804b1972 0xe604e8961039a) (w 0x2e4034801d026d 0xa1403b866d09d2 0x108c649811507ce 0x39c30586090502)) (q (w 0x79c4a5845701f6 0x24341728dd70042 0x25840e6895d1972 0x23ac02582d3013a) (w 0x39c046801b0072 0xe447581e71296 0x32e448682e50042 0x258402581cd12ba)))))) (q (q (q (q (q (w 0x15ca00ec01b013a 0xd0c01cc44f00b2 0x12cc00e82928097 0x103c400883a803b) (w 0x34d40838feb0ec2 0x5fc47586090326 0x25844b2801516f2 0x13c0748519013a)) (q (w 0x243477e862112ba 0x37fc4a586e5069a 0x3cbc00e801b00ca 0xd344868efd0c42) (w 0x6c6ff86e51296 0x564ac801d00ca 0x5400dcc2b118d 0x15f472890f6803b))) (q (q (w 0x166264881d1082 0x151c2a186390449 0x1646bf8f9318f6 0x38643c487e51082) (w 0x86c4ac85110892 0x252c48690290b2e 0x14bc5368c29036a 0x231c04e89610bb6)) (q (w 0x259400e894f002a 0x254c29b806480d3 0x1645a88c7a80cb 0x5405b40599082) (w 0x1640a38e1880ef 0x253c81489610bb6 0x252c10d801d013a 0x6d4760890d2342)))) (q (q (q (w 0x231c032806900ee 0x14444ac4069802a 0x54463806500d2 0x231c44a81b480d3) (w 0x2360348077002a 0x3426180950d71 0x1c34168867b0b66 0x1e8c770400d8e22)) (q (w 0x2de2de80959066 0x1c4475852720a1 0xecc09a8f0706ea 0x16fc33d80210e1e) (w 0x9246f7845d0d72 0x38643c487cd1082 0x342b189590892 0x2344b2837d1122))) (q (q (w 0x40a44a5821b00d2 0x6d476091a1121a 0x2744b085db00ee 0x231c032801d129e) (w 0x18840da400d802a 0x54463800d0a5e 0x563c48248801b 0x98200ec5fb01a9)) (q (w 0x41c0c988eb171a 0x4c4486804f0a3e 0x344b38001129e 0x2574695826f0db6) (w 0x3da42b48131003a 0x44a7895908a2 0x1abc19084570db6 0x344b3826f0a3e))))) (q (q (q (q (w 0x259c0748dd11122 0x3cba032c959001a 0x1944a5834300c2 0x253c13784571ed2) (w 0x1b6c00689670002 0x1c60f381a080d3 0x9f412381e5109d 0xecc06f83330422)) (q (w 0x3f4438381071bee 0x20a4559872f0f26 0x23ac0c98583103a 0x13c034896500e2) (w 0x4c44ae85cf121a 0x252c1a180610dc6 0x25647b4856900ca 0x1b6c000894f12a2))) (q (q (w 0x9bc28f84c908ae 0x253c00d800d12ce 0x1b6c00689670002 0x4615894e8037) (w 0x19600689670db6 0x82034c0df1659 0xd345774077a23e 0x12cc6ff894b01ce)) (q (w 0x259c000894f0036 0x231c13786db001a 0x6c13781ed00ca 0x9bc00d81ec811b) (w 0x6e00d808d0222 0x3612046c4b3159d 0x3bf4347409d8036 0x2744a5826f08ae)))) (q (q (q (w 0x6c4b08681121a 0x344b38001129e 0x231a04ec9590db6 0x183404e80b9950a) (w 0x44a7801b12c2 0x29ec00689670db6 0x258436d8001129e 0x27600689670036)) (q (w 0x1b2c7ec906d09d5 0x19ec1a6830f0422 0x3a474f890d1c36 0x175422b85691dfa) (w 0x252c04e895d04de 0x259c000894f1a92 0x6c4b086db001a 0x46c48640d592b2))) (q (q (w 0x9bc06a89591dfa 0x44a78d491296 0x258436d800d12ce 0x44a780b90036) (w 0x2e600689670db6 0x41c0c090710849 0x2a5c43888090e5e 0xd0c034804f0a3e)) (q (w 0x257440287790612 0x243477e894b013a 0x6c4b080b90c36 0x253c1378065118e) (w 0x344b386db0002 0x1a40bd809680d3 0x20143bc83090422 0x252c1a1809d12ba)))))))) (q (q (q (q (q (q (q (w 0x2e430d890d1dfa 0x259c000894f118e 0x6c4b086db001a 0x15a4770806504de) (w 0x9bc28f800d12ce 0x1a64ac8065118e 0x1a42598dff0521 0x186c4868065118e)) (q (w 0x259c000894f0172 0x258413786db001a 0x54c21140658036 0x37441d988910736) (w 0x64c475912d1b9e 0x41408380c10302 0x25642b480e91a56 0x143c2598753115e))) (q (q (w 0x23c6a4894b0d36 0x24041a788c7009e 0x25840328131121a 0x259c000894f0036) (w 0x6e13786db001a 0x2562032c39d0af1 0x1a600d89630a36 0x230a04ec2ef0e95)) (q (w 0x67c04e40b980aa 0x2b9411d409d8a3e 0x13ac836808b0162 0x39e101802081ab) (w 0x6a083c6d90035 0x32c3d54111a05e 0x1b5c00d411b8b32 0x23d42fa8902826f)))) (q (q (q (w 0x23442fa88de828f 0x5be46c8b7c82a7 0x17220dac1ff0041 0x86c10885cf0ea6) (w 0x79654a90f2839b 0x26920f3ca950ab5 0x14f20f6ca1b0002 0x1f8a0f7ca290002)) (q (w 0x3b9423041ff9ee6 0x15b4225420388ce 0x1a0c26484cf0ad2 0x29a455987030bba) (w 0x18c4a5421d8d06 0x6c36e896280c7 0x254c69c855a8477 0x24346398f82848f))) (q (q (w 0x254c2ef85f70b3e 0x413432e85cf18f2 0x91a130c01b12c6 0x9844b085f10bb2) (w 0x258c3678965209a 0x464a11dc23b0036 0x3a471542478a56 0x185449442618ad2)) (q (w 0x64c13042639432 0x23d44e482618196 0x233429781f684cb 0x426c1d68f7884df) (w 0x8417482bf0aba 0x204a13dca3311be 0x27bc2ed87cd01e2 0x200c228802104f6))))) (q (q (q (q (w 0x237c29584b311a2 0x1b8c1a88a330dc2 0x18541ae826f076a 0x9be36b88e281e3) (w 0x230213dc6610041 0xeec0cc88cb171a 0x446f847d216a 0x15045cc427d91ca)) (q (w 0x1bdc7bc909a8503 0x227445684508507 0x358c01042318462 0xa3e080907a850b) (w 0xa465f5885321ed 0x2382149c1f520f5 0xb4c14042a59466 0x216452a8825081a))) (q (q (w 0x350a158c37510b6 0x1bca159c4b722f2 0xade01084b7172e 0x107a15cc45f1199) (w 0x425c010414d829a 0x215416f8722857f 0x3f82168c9e70ede 0x3bcc0d142d79946)) (q (w 0x245441f877b1d12 0x71a0d1c4c90e8a 0x820e3c08b0122 0x190c66b42db8dde) (w 0xb5e16b802085bf 0x350a173cc9f118d 0xebc47083471d5a 0x165c295860485f3)))) (q (q (q (w 0x238437286e305f2 0x12c47242fd875e 0x237c15988d71ec2 0x494388430391a2) (w 0x1df433d8e4a824b 0x3c1c2b987d30e1a 0x494184c3b307ea 0x2004141837511ae)) (q (w 0x1b9428782ef00b2 0xbe446185dd0566 0x2384371861311a2 0xc0c466827d075e) (w 0x236c309828306ea 0x1b94371850f05fa 0x237c1d788e10566 0xc2202cc2f91186))) (q (q (w 0x239417c88c305de 0x23841a188cd08be 0x395a092c2b3075e 0x494387867b1e9e) (w 0xbbc15985dd0992 0x239446f82f91186 0x1641a188cd08be 0x23848ea83af11c2)) (q (w 0x12ec4484125875e 0x350c092837506ee 0x2334463845f11ca 0xebc47080590686) (w 0x1641d782a480b3 0x423a02cc8c72376 0x1c3437981258ac6 0x43dc63d867b0c6a)))))) (q (q (q (q (q (w 0x1f4c3ea877d104a 0x17d417781990706 0x45e446d427d8992 0x9f446086d90aba) (w 0x230c15987eb11a2 0x117c472805905f2 0x233446383af11c2 0xa9407a88de854b)) (q (w 0x164466845f11ca 0xcd2152c3af11c2 0xbf61f18b390b82 0x1b467f849b0345) (w 0x1f043cf882b104a 0x210442688431096 0x84172838505be 0x37ac33f86870836))) (q (q (w 0x235c79f85691196 0x233c12e80711182 0x143c1fe88c310f2 0x18417388db0b9e) (w 0x17f446884c905f2 0x1b946a482fd11ca 0xa941a1890111be 0xacc1d788e100b2)) (q (w 0x1b6172802080b3 0x68e41a87bf1965 0x17843688a4313f6 0x124212ec3af0436) (w 0x225412e42a58bc2 0x16e212ec6cf1406 0x68e10d85e10346 0x178416fc4c110a1)))) (q (q (q (w 0x97429086dd0436 0x68e2f083af0346 0x1b7212ec2fb0849 0x1b435942e78bc2) (w 0x160a036c6350cd6 0xb7c17342f9a012 0x290a16fc21b0bc2 0x2f942f087bb0ef2)) (q (w 0xb7e8d382de85cf 0x1f6a17ec7830041 0x1944a6430385be 0xc0c2c44309929e) (w 0x429c2d54303a29a 0xbc404f430b8876 0x134439d8142813f 0xb9c1d9842285e3))) (q (q (w 0x68c16f81c105a6 0x7041d3914c8383 0x3d6c18182e50042 0xb9e18181c185de) (w 0x1ae424b845d05e1 0x29a4420809f0d66 0x86c2f086dd1486 0xa9416f81a301f6)) (q (w 0x50c39d913685e3 0x16f404f86b908b2 0x214442b8a690efa 0x86c2f082e705e2) (w 0xc0c16f81a301f6 0x704124409f854a 0x86c2f082a5013e 0x34c825409f8606))))) (q (q (q (q (w 0x34e36986cf12ca 0x298410d8fe5188d 0x354404f414390a2 0x29845f283b30286) (w 0x469c069414390a2 0x68e03488c681a7 0x17840a180d30db9 0x50e736806681a7)) (q (w 0x70638c88390c9d 0x160204fc683013d 0x28626786b90142 0x592124c2a30041) (w 0x5c4269416582d2 0x5c6139802082d3 0x82139c44f1451 0x2de451342a39622))) (q (q (w 0x1c8a152c9610dae 0x290216fc84708b6 0x4ac06180bf1012 0x87c0b582df0e3e) (w 0x3b3c0c986790442 0x173c28788df0892 0x30a40988a1513a2 0x9345b786e30dca)) (q (w 0x22c415289031972 0x27fc0438371137a 0x2fc404850882d7 0x9ca05fc12b0186) (w 0x30e28583e90ac6 0x2024397800912c1 0x1464043824d0186 0x1eb4224800311be)))) (q (q (q (w 0x27fc1b88b6f13a2 0x289c7578d82810f 0x25f40438903055a 0x116022808782d6) (w 0x11401e90832079 0x21c448896107fa 0x237c1b88a6a807b 0x26a436d81ef0bf2)) (q (w 0x11613a803d807a 0x1912043c3d7111d 0x371416a82190352 0x1246cf40c394d2) (w 0x6a61d2802082d7 0x820f7c3050041 0x81c01042738536 0x7ee0fd8020840f))) (q (q (w 0x82100c2010041 0x19ac010429b8742 0x82e143820a854b 0x9fa156c66f0041) (w 0xa1c18a427f850e 0x826143820885ab 0x8216fc3ab0041 0xa1c33a407980f2)) (q (w 0xbc632d802085cf 0x8213cc2790041 0x31b40104297852e 0xc1665280208607) (w 0x82186cca30041 0x5d401043119a0a 0x97e12f802082eb 0x8218acf430041))))))) (q (q (q (q (q (q (w 0xac010432997f2 0xcae77580208057 0x8203dc07b0041 0x29e4010432da20a) (w 0xcd655480208663 0x8219bcfcf0041 0x4254010433d9132 0xd5e7cf8020868f)) (q (w 0x82085c10b0041 0x229c010424f849e 0x9e013802086b3 0x8219cc3390041) (w 0x9dc010435d963a 0xd96872802084ef 0x821b6ceed0041 0x2a7c010437188f6))) (q (q (w 0xde6292802086e7 0x821bec7b90041 0xaac010437f8d12 0xe0614387f28557) (w 0x821c7d0a50041 0x4484010402f805e 0xe6e4e180208733 0x3a162c2c50041)) (q (w 0xb1c010400f850e 0x68614381a0858f 0x82143d0a70041 0x106c010412f825e) (w 0xc2e18580208743 0x3372010cb210041 0xb0c12443a581d2 0x3bf44ea42c38592)))) (q (q (q (w 0x225c46042c99406 0xb2447143a791ea 0xbc483d42c99302 0x30d46f48f048757) (w 0xec677e89fa875b 0x10921ddc0451249 0x1cbc732407380e6 0x9761a7825c877f)) (q (w 0x3bf41e1ce291399 0xf1646d89fb01ea 0x25e212ecf2904b9 0xf1661583e3078a) (w 0xf161e28a7b1241 0x3ca41a180390059 0x25e41d888da805b 0x1fa401683c30073))) (q (q (w 0x29ec49083c51856 0xf0e35f86e28763 0xec418981150e1e 0x24821e2c6d917b2) (w 0x1b5c16443d38072 0x4021f0c45707b7 0xf846b3860d1942 0x328414c83d31c22)) (q (w 0x1b6422b8415082e 0xf141a6834f0686 0x18346df86c48533 0x432c14c86d90762) (w 0x1b3424f85a2878b 0xec430683c50cbe 0xa6600686d90532 0xec41e2c6d90019))))) (q (q (q (q (w 0x5fc27386cb0c1a 0x1c3c1f38115012e 0x5fe65988d0822b 0x1b5c4ea43d3869e) (w 0x44bc1d88a3307c3 0x27241e987bb0ef2 0x25bc10d800d0cf6 0x45420082990686)) (q (w 0xb61f1802c87a7 0x45414c82f704b9 0x9743df817e84bb 0x25bc10d912f106a) (w 0x2f641d889c9005a 0x100433d829907a6 0x29f2016ce29022a 0xb614c802d1c52))) (q (q (w 0xf820bfc1150786 0x5fc20b800d1fd6 0xb434b829920f6 0x2e02016ce29022a) (w 0x186c49041158a62 0xacc471417f8c1a 0xa6637084b504bb 0xd4425a8acf1241)) (q (w 0x1a6c44f869885ef 0x12cc0ad43b1811e 0x15421e1c8c302b7 0x1b6417b4117822e) (w 0x1b6c02a800d0786 0x934357802d0a7a 0x2b3c42f800c85ef 0x86c73843c3896a)))) (q (q (q (w 0x178c4fd89790892 0x9341a4800d0db2 0x12d434d83c3159e 0x16821e1c3b305ee) (w 0x1a742d9907b09b6 0xf0c65084b50e1e 0x42406588fe8787 0x15443978181034a)) (q (w 0x146429a8449053e 0x236c4e689fb009e 0xf0c17b800d159e 0x158c83d84b309b6) (w 0x328438787110d3a 0x178c61643d3878a 0x100c07e850887c3 0x20043d387d12346))) (q (q (w 0x92c3c4878b0f1a 0x3f61bb81eb05c2 0x69629381a50aa1 0x146407e8159205d) (w 0x273402789fb0892 0x21ec2e783c511b6 0xfb444884b3159e 0xd4c1d883d30766)) (q (w 0x93417b823d0786 0x1abc016853d001a 0xe44e640fd822a 0xa4c05580fc822b) (w 0x56636b800c8157 0x1b6c2fc80b90592 0xb429e80ab1c52 0xbde07a82938d5e)))))) (q (q (q (q (q (w 0x566055815911c5 0x9ec73342f785ee 0x92c3c9829e86ef 0x280c02785e30892) (w 0xb840f586d713aa 0x143c02a800d06ee 0x38a436d8acf0c1a 0x1c442b185a70156)) (q (w 0x14f40ac82f707da 0x320acc6af005a 0x5660558159205e 0xa7e00680ab205d) (w 0xa7c567860d06ed 0x38a470b89d4853f 0x7ac07e819f199e 0xb429e80f505c2))) (q (q (w 0x2ac14f86d70d5e 0x3405c81591122 0x1abc016853d0db6 0x2ac006826f1d6a) (w 0x2ac149826e805b 0x11443ba800d005a 0x854487402d9c52 0x112405b40ab843e)) (q (w 0x158c33d89fb0a22 0x3f41d98fa10e1e 0x86c71489cd0b9e 0x5fc5678a6d12f2) (w 0x14bc34d86e1078a 0x39442de40b7805a 0x1eec3bc8449023a 0x3f405b8be513f6)))) (q (q (q (w 0x86c71489cd0b9e 0x5fc5678a6d12f2 0x14bc34d86e1078a 0x6d4198402d805a) (w 0x2e608381ec816f 0x3d6615802d0db6 0x1b82076c0ed0291 0x30ac07a860d157a)) (q (w 0x2f6405c40f5805a 0x2e601686db07fa 0x3f60c983930635 0x35403981c71151) (w 0x3ad42958b7903ea 0xb430d8123061e 0x2e429e890101ea 0x166400d40738d5e))) (q (q (w 0x20243978b7911ce 0x47628a80e907d2 0x3f2091cbd91241 0xd7400d80fd83d6) (w 0x2f6446d822f139a 0x1abc05c853d01ea 0x14ac08380730246 0x37fc30681148293)) (q (w 0x48c0a486e91e16 0x41c48080f500e6 0x1ce35780b90a7a 0x41c0398bd91431) (w 0x4562ab86f480e7 0x1ce37280730965 0x1ca091cbd91399 0x48e2b781230daa))))) (q (q (q (q (w 0x48c07a8bd90071 0xe40bf86e28073 0x1a0479880728073 0xe435780b90a7a) (w 0xe603986d51202 0x9ba039c531015d 0x2be07a801b0566 0x1ce07a802d00e5)) (q (w 0x10ca05cc2c91251 0xd0c0578efd1f82 0x23400d885f0072 0x56c40681370172) (w 0x40d407a80390686 0x48e0ad808d0036 0x526091815b1239 0x403450280650fed))) (q (q (w 0x86c0f4878914c2 0x322405780f5005a 0x20340ad808d0036 0xd0c4ba81490246) (w 0x48c4e481230072 0x186412c807280cb 0x1960ad880d00ca 0x40798e2913ad)) (q (w 0x1abc09b80650a7a 0x4432032c02d0db6 0x1abc29e8001011a 0x1ce00d802d0db6) (w 0x1cc032835d0221 0x6141884065811a 0x1bb41fe88e7133e 0x2361c7889080e7)))) (q (q (q (w 0x23c457826100e5 0x24ac00d811d0892 0x245c28f890f005a 0x247422888c300ca) (w 0xd3471480f50686 0xd3449090050072 0x32c0a540738072 0x224447383cb0326)) (q (w 0x197470890830752 0x147c03981371252 0x230c4878e29122e 0x19407a802d1256) (w 0xe400d834d0686 0x23e08388fe80e7 0x3f41d2808d1431 0x32c36b8515009e))) (q (q (w 0x236c50d89fb139a 0x6c032802d020e 0x3f8a046c0f500e6 0x3f44c0831106f2) (w 0x234464896f0dae 0xd0c039801b00ca 0x322046c0f50072 0x2be074859915be)) (q (w 0x2360478e290119 0x7443fb875507b5 0x3ce46b88d10436 0x2394079871d04dd) (w 0xd0c032802d0d5e 0x45ec22880730036 0x275a079c03901ea 0x143c05b80fd04ca))))))))) (q (q (q (q (q (q (q (q (w 0x19401686210ec6 0x1834039801b0686 0xe41a6917b08a2 0xf6a05bc08d01e6) (w 0x2bc4e480fd0042 0xd0c03280f3016e 0x3d48bd80730036 0x2602057c08d0072)) (q (w 0x25bc36b80fd0042 0xd0c03280af1192 0x3d48bd80730036 0x24a010c08d0072) (w 0x45ec2288021074e 0xd341a180f5011a 0x24a010c0730072 0x1cc1a181370592))) (q (q (w 0x45ec22880210cca 0xe601c834d01ea 0xff401c8107045d 0x8609b80210272) (w 0x7b201cc30520f5 0x1b5c36c8a2f1466 0x14f4000802d0036 0x8636d86af0042)) (q (w 0xb62d186071ee5 0x1964b380212325 0x1b1a039c1b505f9 0x1d94084408d88ee) (w 0x2d2446040938a3e 0x23c400089090bf2 0xc7465c86150db6 0x2de228801c815f)))) (q (q (q (w 0x1fac4db80af0042 0x447883430036 0x26da079c6db1212 0x3cc1d3801b22f6) (w 0x242400088f10686 0x3ce05788e70db6 0x1b6447f917b074d 0x3cc00680af11ce)) (q (w 0x1d4c443853a801b 0x3405780f58bf6 0x1e14151400d811e 0x23e00d8375072e) (w 0x3140b385030045 0x2fa462681cf1e32 0x13c28f84891e3a 0xbbc47988f5028e))) (q (q (w 0x1f0c3c6876b033e 0x8448186a50fa2 0x23c8bd80af11ce 0x6c190810711fe) (w 0x5a011c8c111e2 0x240c17788f310fa 0x5e05788e70042 0xbb410c8e8d1069)) (q (w 0x124c00c8434811f 0x1e9c3d08e9708ca 0x412083c78b0f22 0x3ed442780c51c4a) (w 0x41c4c581cf03e2 0x66c0c487230fba 0xbbc027808f0a32 0x23ec8b78017011f))))) (q (q (q (q (w 0x165c8bd862111ea 0x8448188f310fa 0x173c00d80af11ce 0x23c401184b30dc2) (w 0x5e460800d0686 0x3cc00b83c511fd 0xdd42bc8396802f 0xd0c00d8023002e)) (q (w 0x104c4db400d801a 0x26da00bc6f10036 0x6c00b88f90cd2 0x6c19784330af2) (w 0x3ce197801a802f 0x4161d98a6905e9 0x7ac1ea83ff0f12 0xaa413641078436))) (q (q (w 0x41c1a38891076a 0x393407a88f5028e 0xbbc00d834911da 0x8448180af11ce) (w 0x448480f3002e 0x1b6c006834f11e2 0x1d32006c01b136e 0x225a079d05f09e6)) (q (w 0x230405788e70096 0x17ec01080f28097 0x1844db40f38f32 0xe9a084c01b001a) (w 0x115c8bb804b0046 0x2bc47381090db6 0x23d2011c00d0dca 0x3437280230a56)))) (q (q (q (w 0x1b92011c00d049a 0x42400680f90a56 0x360108023002e 0x241200bc27b0fd9) (w 0x36475800d0da6 0x8e264851d08d1 0x12e5598f3b1229 0x21643d08d0d024d)) (q (w 0x2be21688570efa 0x3207cc2550af1 0x3de486b41098376 0xb940f5806e8223) (w 0x4760cc8d3c80df 0x4467ce81110ded 0x315a091c5111461 0x14bc47241118222))) (q (q (w 0x23942e7800e824f 0x1b943708621054a 0x28a44b3843314da 0xa94739400f8042) (w 0x300c8d1814793ae 0x8920a4c9670196 0x31ec23086250032 0x112428882cb0992)) (q (w 0x2c3c4eb8a051c96 0x52447283490f32 0x1e9c3b587c30efa 0x15143e787d10fa6) (w 0x8f400783830a92 0x28a4177896707fa 0x4441ba85970042 0x7ac7f84149945a)))))) (q (q (q (q (q (w 0x2af437988e5054a 0xbbc1fe89670292 0x150451680211452 0x5264b38a2f221a) (w 0x28b20a5cc5f0e95 0xeb40a34159a342 0x32c0c8800f023a 0x84514815911ca)) (q (w 0x5244b383fd145e 0x51e5168f9b1436 0x12cc123874b13ad 0x143c55e88e50322) (w 0xff41778149028e 0x28b40108a2912ce 0x275a0a3c11106ea 0x28a44b388b70c6e))) (q (q (w 0xd0c37281270042 0x28bc0a389af04aa 0x311c516811118aa 0x1c44d741119306) (w 0x444006898318ae 0x50a038c9672326 0x1124288842d0152 0x2af43cc800f1d8a)) (q (w 0x35c18b8a290692 0x464c23889d7140a 0x8f44c18f9b1436 0x34038896707fa) (w 0x2a64b38c530222 0x314c093c2df06e5 0x45720a1c967001a 0x340a18a1b14ca)))) (q (q (q (w 0x67c259800e8287 0x13c2fa86ff001f 0x28a41fe89eb13ae 0x1964b3838700ca) (w 0x194060800f1a79 0xff42ae86d3145a 0x286c629896711ca 0x1c405481431f36)) (q (w 0x260c4b38111001a 0x260c75791b6801f 0x259c886800f1256 0xe4c0d0800c801f) (w 0x1c65c6800c80cb 0xd92032c38700c9 0x3a9a054c00d0aba 0x4461778217077a))) (q (q (w 0x320a1c15d064d 0xab41d541478352 0x9e06d80268293 0x311c5168c2b135d) (w 0xb141c4800c81b7 0x28bc1ba8065024e 0x259c36c8a1b0dae 0x24ac177814a82b3)) (q (w 0x664086824f13ae 0xb14469854121ae 0x28b40108a29050a 0x341528159188e) (w 0x286c36b8a2f024e 0x11420a5c9670db2 0x24ac10d801d0ab6 0x84007832101e2))))) (q (q (q (q (w 0x286c1528c47145a 0xa6c4cc82550db2 0x29244b386d7145e 0x340ac819918b2) (w 0xed436c8a1b024e 0x26bc007829b1332 0x1b5c517814b04aa 0x286c152843312ce)) (q (w 0x259c36b8a2f0db2 0x1b644138a1a803b 0x52e4b386d7145e 0x28bc36c85b51435) (w 0x46a0adc9670dae 0x239450290e903be 0x28b4007852f09fa 0x56436c8a1b188e))) (q (q (w 0x157400690d70296 0x5664b386d7145e 0x36c3c687d10705 0x86c17288e5048a) (w 0x185449581eb0c6e 0x275c0ac86e10c42 0x157486b800d021a 0x28a4007815b0de6)) (q (w 0x286c6238a2d0042 0x259c36b8a2f0db2 0x17aa007c14b003a 0x20941ea858102ca) (w 0x305c0638a610f1a 0x4743e687d10faa 0x157400683910332 0x760f584c90a82)))) (q (q (q (w 0x275c62387271459 0x1a06dc967221a 0x2f2c22b8451045a 0x24ac2ed85e71436) (w 0x8451480db0bea 0x311c516800f0b9e 0x32007c96718a6 0x7dc0f640db81ae)) (q (w 0x3c36d8001135a 0x86c24883d48297 0x1b64615814a82b3 0x280a0a5c52f026e) (w 0x21c4392415b9ec2 0x5764008a97103a 0x6a0adc15b13a9 0x3dec48b414b8296))) (q (q (w 0x5fe156907a82cf 0x5860b281611d11 0xb0a0c4c4870f2d 0x5c4280836b0676) (w 0x68600089aa8337 0x11b20d4c20106b1 0x80412441bb8992 0x3a0449441c786fe)) (q (w 0x6c4b141cf92ca 0x7a61698edc83a3 0xd7c780826901dd 0x85e30f86c483db) (w 0xd84138812d0311 0xfcc350418986be 0x1de21f8076845b 0xa3a117c0fb0a45))))))) (q (q (q (q (q (q (w 0x832123c451115e 0x83632683410a66 0x17dc85b87db13a9 0x421c8588849f) (w 0x98412390b684c3 0x42f085f30b9e 0x3c000904d001e 0x9862ab8860848f)) (q (w 0x48426a42659606 0x19740ff84410c0e 0x42dc4ea824f0fc6 0x17cc82686cf04ca) (w 0x173c2fb85e10bda 0x178c25689d0849f 0x17bc50b4265847a 0x9c67fc802113a6))) (q (q (w 0x93c13880212235 0xa3e2468632850b 0x236160808d2155 0x224c142802d101d) (w 0x93c13885cf0042 0x274c2fa8a24805b 0x3cc1a180b6850b 0x8f42fa899b016f)) (q (w 0xb41328285048e 0xfc2079c24f04e2 0x91c11e80f3016e 0x994127828504e2) (w 0x173c370402d805a 0x411c05bc02d0a56 0x3ce01684df049e 0x28942f481e7142d)))) (q (q (q (w 0x2dc016824f01e6 0x3ce05b824f233a 0x285c512911b2261 0x2dc07985d70bba) (w 0x1b0a016c24f005a 0x32c01940b78242 0x32c0c2800c81e7 0x61615f800c8243)) (q (w 0x18ca0f3cc2b142d 0x5ec1bf424784f2 0xd140fd822b0902 0x7ee1f6830c82f7) (w 0x1c8a115c171170d 0x3fc38f85070ad6 0x3ea4125816b042a 0x30e40085dd0186))) (q (q (w 0x16c18a82c7047d 0xd4430a80e7010a 0x2161da832480b7 0x120a07fc48b0201) (w 0xb68b1802d1126 0x40609481791d71 0x28942ee81e50ab5 0xb60e8802d050a)) (q (w 0x4a606780c710d5 0x1b6450b8a950865 0x7961de8cc682d7 0x28aa01cc3390071) (w 0xff40e5904d0966 0x14342818c068397 0xc6211fc2ef0912 0x6e411f89d50a56))))) (q (q (q (q (w 0xdc40c08a0316ce 0x45041038a1903be 0x140428788490402 0x1ec4e383750676) (w 0x341c383fd11de 0xba0dcc38b0712 0x72c0cd402f840e 0x5c40d4812f005e)) (q (w 0xdc40b683fd007e 0x271c424807902ae 0x6e4513417180f6 0x55c0b68249025e) (w 0xdc40b880b300f2 0xe2c1ba89c71092 0xe1c1fe88ef00f6 0x9a0b6c389001a))) (q (q (w 0xda46d180390056 0x5b403d884904f2 0x5c405680b50166 0x212403c837102ae) (w 0x1ec1c58375138e 0xe2400683fd11de 0xecc1864027870e 0x2d9c4148a551522)) (q (w 0x450451382ef0a4e 0x9e403c81c7025e 0xdd4424802711aa 0xe2400688ef00f6) (w 0xae1c583fd070e 0x7ec67981111301 0x15fc00785650ad6 0x28640158585055e)))) (q (q (q (w 0x45040978a27005e 0x1e445c89c1038e 0xdd403d89c71092 0x149c28a819f0a82) (w 0x188c5b38a03001a 0xe2401388d504f2 0xe1c1fe88ef0716 0x53c09a91be8057)) (q (w 0x2240998ba506de 0x235413c802b0122 0x271c4248079004e 0x23bc03d838b06ea) (w 0xe24006838707fa 0x81c8bf8000804f 0xfc09a82c3001e 0xd5c0998079060a))) (q (q (w 0x1ec1c5884906ea 0x341c383fd11de 0x1d4c431402b8712 0x28641aa81f317be) (w 0xecc89d802f10da 0x260403d8849060a 0xc1419083fb046e 0x22c0978a2705de)) (q (w 0x450401581b100ae 0x9c1ab8133038e 0x212403c827906ea 0x34477807b0716) (w 0xae1fe83870712 0xac4c086d30445 0x341c58387060a 0x23541fe88ef0712)))))) (q (q (q (q (q (w 0x52a015c38b0712 0xfc3698a2b0456 0xac181810b0266 0xe1c03d913b06ea) (w 0x23bc1c4800d004e 0x41ea013c38b07fa 0x340138387066e 0xbc454e402b8712)) (q (w 0x341c383750056 0xe6a013c0270712 0xbc414a402b8ab2 0xe614d802b20f6) (w 0x274202bc2f10de9 0x1e65128a15021a 0x1df441280a10895 0x1f343e987d514d2))) (q (q (w 0xbbc35285dd1b92 0x3c02a802700f2 0x147c12b40a18002 0x145456340ad9cca) (w 0x2b403c80a10d4a 0x1c4438785630cf6 0x9c1d983b910d2 0x400780550332)) (q (w 0x26c408689b88143 0x131c16e40ad937e 0x1e1c0568cf11142 0x4ac03c86a30bba) (w 0xd7c1b08e6504ce 0x1f04534876b0efa 0x7c43e687d10fa6 0x9c2298d8103c6)))) (q (q (q (w 0x3c02a82f10c46 0x2d3c05040798002 0xbc421986d900f2 0x1dac410828080f3) (w 0x274c14b8e650a3e 0x1a5c50b91310c66 0x1b6403c80210de6 0x3c219819900aa)) (q (w 0x234203cc2f10002 0x3c48bd88c304fa 0x232401088df07fa 0x144460640a180b2) (w 0x238405091ba815b 0x4007843300f2 0x1b4c448800d05e2 0x15e01c82bf00ae))) (q (q (w 0x15c83d82ad0d15 0xcea03cc0fb00af 0x303c74b40a1836a 0x1324027806b0d4a) (w 0x2754228850f0966 0x289c17789eb0a02 0x42ea035ca030042 0x9c1798c090656)) (q (w 0x1b4c000800f00aa 0x1884224808e8167 0x9c28c85f50166 0x1b4c000800f00aa) (w 0x45ec4ea408f8b2e 0x270445c84f5011e 0x3045018021144e 0x3c02a8a2b00d6))))) (q (q (q (q (w 0x1ae01386d30002 0x2ce369917b1455 0x34065808f1405 0x275404e84b30a4e) (w 0x9c03585410166 0x22e4000800f00aa 0x28ac0108a271382 0x376c3f2406b8da6)) (q (w 0x112401f84650b26 0x280c2a684f70a32 0x18841a98f73045a 0x3c07d84b3049a) (w 0x23e21d89d5085a 0x1a9428f84c919ed 0x13c047804f0bea 0x10b421d89d50bea))) (q (q (w 0x8f401383fd00d6 0x289c000800f00aa 0x40bc3698a2b0042 0x1144121406b8dae) (w 0x844e8408f8c0a 0x32c08e409d93a6 0x1540358079001a 0x2ce3698001001e)) (q (w 0x1ac059855d22f1 0x30a078d1c1016b 0x27344fd87eb0a2a 0x224436c88ab1372) (w 0x15744c580f11716 0x2e5406280cd0166 0x1f3417081eb004e 0x1548ca87d10f1a)))) (q (q (q (w 0x4007806b00f2 0x2ce05a819f0da6 0x2cc05a80212029 0x2ce36980b51fda) (w 0x1ac05987db2029 0x23c23781a4816b 0x1404252907b045a 0x468c07980c1001a)) (q (w 0x1b843ed8079096e 0x1ac12683530966 0x3c02a823d0166 0xff407d86d30002) (w 0x30e85c8006811f 0x30c1cf8f4721cd 0x8444e6826703ba 0x1e74122898b20d6))) (q (q (w 0x1b6404787af0e5a 0x93437083530b9e 0xb840f580fb0966 0x82c31a8579096e) (w 0x10cc03c8055047a 0x2cc3698001001e 0x15605a83fd00d6 0x154059816b00d5)) (q (w 0x2cc21990df0da6 0x74209405580d6 0x54c83d88c911a2 0x237c467805922f6) (w 0x22548648021004e 0x104a035c2e100aa 0x25bc696827d13e6 0x225486486ed020e)))))))) (q (q (q (q (q (w 0x173c3108a6d1c9a 0x3c035852f0dc2 0x299a03cc0550232 0x9140cc8789020a) (w 0x25f42ae821b001a 0x18842e78079089a 0x1ac2978a6d0dc2 0x165c01381eb05c2)) (q (w 0x46400788950042 0x2b448e406b80aa 0xeec7268ec1122e 0x427c37040798042) (w 0x230c14186150de2 0x123c3ea882500f2 0x15042ae800d0332 0x8403583bb05d2))) (q (q (w 0x1ae8bc8055112a 0x29b4487859100f1 0x25ba03cc1991d82 0x3162047c97d04fa) (w 0x1e404783b50436 0x3d444881990a82 0x1bcc7268a6d1d82 0xa9402b8347001a)) (q (w 0x9c44a806b024e 0x15408c800f0042 0x1e602a826f00d7 0x1ac2cb86d704c5) (w 0x23e03c84b50dc2 0xc401a8e190029 0x3b43914015806e 0x3ac7da403183ca)))) (q (q (q (w 0x20d43df80c90062 0x1e2415089730b76 0x86c50184491c32 0x1b5c4e089d51302) (w 0xbfc03582ef002a 0x12d431086e10b9e 0x56047889b00f2 0x8400a806b2079)) (q (w 0xc6010903c802b 0x284053403580d6 0x19ec35986350d5a 0xc9410881cd1022) (w 0x1f4c530877d04da 0x9c1778f070f9a 0x2d2201bc3b5006a 0x165c047c92904c6))) (q (q (w 0xdc36b806b00f2 0x11c24c8224806f 0x3a5c518839518f6 0x13243f78835109a) (w 0x11242fa82ef0a22 0x604635811e8143 0x31bc0508a55081a 0x11241778511004e)) (q (w 0x1f7424c8ee4814f 0xb4474b8a3118f6 0x201452a87770efa 0x29c28884c91012) (w 0x17d429780d70f32 0x1e42cb802705de 0x2122053c015006a 0x16e451817b00b6))))) (q (q (q (q (w 0x280c02d80a71251 0x26041a48b0f13aa 0x3c01b86d71172 0x1e403580550232) (w 0x29c50140379122 0x1e41a48b0f13aa 0x73a02dc06b1172 0x73410980bb1f32)) (q (w 0x29843c68085064e 0x41e48cf87cd0fa2 0x8f402d8981076a 0xba4448813900aa) (w 0x270445c8035006e 0x1e42cb808f00d6 0x5ba01bc6d700d6 0x18a42288e730202))) (q (q (w 0x260449481eb12e6 0x1f344f783b30dae 0x543dd8a610e5a 0x35c01b800f00d6) (w 0x15408c852f00fe 0x18a202dc03500f2 0x216297807f0ea6 0x5e47398eb902dd)) (q (w 0x19ec224871513aa 0x29a452185bb1406 0x25cc10d83b30f12 0x24a40f585dd17ca) (w 0x1fc01a806b1302 0xdc06b80850a5e 0x4640078079002a 0x16e36b805b00aa)))) (q (q (q (w 0x16c03d802f000d 0xff429780d700fe 0x468401b80790042 0xbe03c852f00f2) (w 0x18a201bca6d00f1 0x1d2c52a85450142 0x24a428882ef0706 0x165c01389d51406)) (q (w 0x1ac02a8119001e 0xbc0068199006a 0x1b5c2288037002a 0x14042558560806f) (w 0x168c0ef8bab0182 0x24a4177843b160e 0x340cc803500d6 0x14dc3098015005e))) (q (w 0x3b0436b8079006e 0x195c319401580f2 0xd61a8858e805f 0xf201bc0e90f69) (w 0x4334138403d8042 0xb7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523808833),(1,106115154387097),(2,136351723749416),(3,1327236),(4,84628386437720248095547414),(6,1277980),(7,2080894),(9,846776793020416028),(10,136904566120501),(11,1085493415284359212),(12,1387146622408237061),(13,2039860),(14,189337264344795150808979753005961152130242647066779689),(15,9187509983536232071320),(16,2040049),(17,812125239946685391217179000840),(18,74960780085759623610294369),(19,4362575925),(21,139101979770924),(22,1117018609723187241),(23,1139541563380900010),(24,138555176124469),(25,11363433064927097757716),(26,136900540309600),(27,1860034478551121945),(28,16980074540),(29,6368840042372337305821100747309060),(30,16711491696),(31,11678236816),(34,16107511920),(37,562167573798013890136103402028023119216646),(40,9740061028098951421956),(41,9740205143287027277828),(42,4362510361),(43,1139494272970956844),(44,139100503080984),(45,125357748199465),(48,136904567095398),(49,761192454027657268),(50,139092314988589),(51,534850550051423518200377278596),(52,5973114905),(54,911200342216918585003840700457),(55,742798178566701110682651533341),(56,16980074524),(57,125907236053036),(58,136902687375456),(59,1062975419630788652),(64,130855306838118),(65,7121271975399778410649),(67,58337607614451870141317223),(70,328071751031882412328530964046446490591329),(73,279803768724151286813908172808),(74,13245226167368030019657),(75,132504104607902),(77,31133049917338538226163732),(78,109959216758856),(79,4686017992406457573417),(81,572023679639806007),(82,267918644973836807642336594124521899866806612721270790),(84,139100837740572),(85,819747498070695971),(86,106389641527147772961693728),(87,62644676799476307715235160705523646537),(91,72846562344937562622722145),(92,76169706153098623186862183),(94,136902687793254),(95,217903743633613445208744312851),(104,125907571646617),(105,544992183720534057),(106,38551851406509712621966464366888673377),(109,10268876828),(110,83572884013085),(112,139100838297644),(114,767581161263420805325544472631),(115,125905424130092),(119,2150123604822501389363800002658310),(121,11363433064927097757721),(123,855785096552366232),(124,139101173710892),(126,29319144589005041095122969),(127,132506722279629),(132,106113677393948),(135,109962303758438),(137,136350784594040),(138,139100838297700),(139,66498890009094884722647136),(141,240186663971797407479105822745),(142,29318849441099861742297108),(144,76467251603519573124653077),(145,99136086636484344456749124),(146,12987512252110973042720),(148,2150158270166174214993048353546246),(152,136902151053414),(155,2039933),(157,11806353092076256993309),(159,129661094579312764018679833),(160,4868313156636005469310303903744097),(161,1396149973036572703),(162,106389641527147773028737041),(163,106115556016156),(164,16980484140),(166,7121289990349184696464),(168,2064632),(170,34155991790787105546231855),(172,279807698175922012762839293993),(173,76169705905376451808256097),(174,56993226465101700389534976172187951110),(176,63477776974471430240255609680217694239),(177,9335174023511216169024),(178,170430678097951),(179,60452489658759507140681768),(180,1139516821147558041),(183,8744810659159710703764),(186,106114751643692),(187,72542928694232192385818678),(188,14966546529),(191,139104127631404),(194,16978903068),(196,427412266665269416948591183847394459795485),(197,132506789388390),(198,15089873537195483340806),(202,11806425149670160572433),(203,106389051217824415410790417),(206,136347495350312),(208,136352327786616),(209,10201276468),(214,819724959290761268),(215,49872654680116184255635481),(218,125905155678252),(221,2454451369135565106499611177525293),(223,1116976276981882953),(224,307042076882518959892279607340),(225,103366958043229176145305673),(226,869295894964731967),(228,5608382222087343235096),(232,983092),(233,1720444884026663003),(234,8228117156068496638111),(235,14456693229382109350876470473903882244),(240,15237474508084322050083),(243,1026926828181192804),(244,869299194035576865),(246,427412266665269416948591183846843697201158),(247,97318121644076),(250,16980517069),(251,9335174023512826839104),(252,11437553330685313736729),(255,1139543212581232742),(257,6653432566578965880628686281580614),(260,756695457980252205),(262,7969862735186191491174),(263,1139516821147672745),(267,8892393620595224731750),(270,1022576860013924956294701457414),(274,3911160153072286081028),(275,855785096552423587),(276,1031432078150107238),(279,109959283679257),(280,125906363687014),(281,100616522457190),(282,100617059360870),(284,783718705347731559),(285,25233653812),(288,869298094457823358),(291,1071986469458370604),(296,136902151053408),(298,139101174472748),(300,1630311),(302,83571205996568),(303,15369281580),(304,1067479014090604644),(309,139104060285024),(310,11437445232199628939305),(313,103915325792300),(314,16644964464),(315,1058437182904361004),(317,132507057823788),(319,837765199679471661),(323,130307496247340),(325,911158025127218641355399340069),(327,8781713157802637459623),(328,36574175502952481117708329),(332,1121523858886361112),(333,139100906020908),(334,15302393920),(337,139103590383660),(339,76472712416232191306178581),(341,71032841357924768278478892),(343,106390158035981836828803097),(344,62644757951409434040674467217976860704),(345,139098422247448),(346,131957435752551),(347,16979329068),(348,105563317854232),(350,130870278536229392593797158),(356,76169706153089825214619689),(358,16980500668),(359,106114751733918),(362,8855234388183416438829),(363,1139515171947372588),(365,1139536614571647020),(367,139100905775148),(369,12618144956902162227225),(371,8855504637150434525229),(376,139104127639596),(380,7140274776597630137997032073461790),(381,106114550341785),(383,136901479833696),(387,8892393618947433750630),(388,1139463486578311220),(389,1031434826592714796),(404,125907840032812),(405,15906676780),(406,1139536612960788524),(410,9335110950025614884908),(414,1139536611148349484),(429,72542928694254735662645351),(434,139102986403884),(438,1139543212245196844),(444,139103993077804),(445,102258943959069),(446,7121289990349184565292),(448,1080961228623568941),(449,96718234970215893875105821),(456,11806353092075317469213),(458,13208377722364784074822),(460,129757741097004),(463,864795044787486765),(464,16980123692),(470,279803768724151291762180300820),(471,10201538584),(477,16107044904),(479,130869798970425820422840345),(488,12617996333166656675859),(490,89464680084046718611824678),(492,869299193969369241),(495,1085497268340342886),(496,13208364209365737611305),(511,34155954726160522683949092),(512,140203907735654),(517,139103792046285),(524,240186966203243294590826127368),(537,16980476000),(539,2031741),(552,1638599),(554,8892393618948104921257),(566,299615645646431282466164056109),(574,36574175403855696391274537),(575,37480611536681379310354460),(596,106390158108042179981795401),(601,16711884896),(602,136903761535072),(603,16980353120),(607,1139547057784029212),(619,9335137999664684048585),(624,36573843403010711197777952),(629,941364485729419361),(639,8154348190872022229128),(670,136902083477568),(671,1932095923363209242),(685,129757741654118),(688,1135028615823720545),(697,14966571105),(698,34155954825249611298906159),(699,120959769190533),(700,16980082784),(707,299615645498785259635716915229),(708,16107118704),(711,136901546942560),(714,132507191836774),(716,84628386433217749590450201),(719,1139543212245155942),(727,1693419985244069913),(737,130857454583910),(738,130857454321766),(741,130855172620390),(745,132506789159014),(754,83571004678233),(757,180759195041015678651917811721),(765,136904835899494),(767,128108473950310),(771,132507192090726),(772,140203773485158),(773,140203772993638),(789,15495773987504701005869),(792,99135939067030405934293062),(795,34154847867463557793947673),(798,38388006967746290587639849),(800,125907571605606),(803,1031434826929086567),(805,1337602078234935316),(808,1139516819871432732),(827,139104865853560),(838,812122821726034709945124069384),(840,139102986444987),(841,15053110678730052517934),(842,1062975417483550822),(851,1071984266945257574),(853,15237474527328661594185),(859,2292152473388247436163924824924185),(894,125907571646627),(895,257511175429775839270266994696),(907,16980517084),(909,14499438098204019703812),(916,3088713),(918,3481897),(919,3547417),(920,1860034479021023257),(923,3252489),(927,1751925545827958790),(928,1765436344710070278),(930,1805968741356404742),(933,2292152473388800928571324677619744),(935,26599578044244082919940116),(936,1878052727834763290),(937,16711737446),(940,1139514067334758452),(948,3514649),(951,11806353092076122890271),(953,111225344837137533896089645),(956,3481959),(958,3481969),(960,12101532535098593320967),(966,3449129),(969,3547433),(975,3547437),(976,3514697),(977,3514711),(978,3416379),(979,3416373),(985,3547445),(992,3383611),(993,3449161),(995,3547451),(996,136901547073638),(997,279803768023161512760277540889),(1004,1769972933713297474),(1005,16980516960),(1006,3252549),(1007,2292093042594217275201951136686100),(1008,1720444884228038718),(1009,1139543212245418086),(1013,16711753830),(1016,136902151168096),(1018,1783483732595408962),(1022,36574175336290705454956569),(1024,3383639),(1027,314468205850091591984893730852),(1029,7379454300749256532008),(1034,1080989266169634919),(1036,6287802019076682445849606809059332),(1042,3514721),(1046,94019519832167),(1047,3449191),(1048,139103590490214),(1055,262470491963644309505084358662),(1059,14610105065593773359110),(1063,215421515808933400127878594564),(1065,3088753),(1070,4464621025928092917792),(1074,74960411407617964070862950),(1077,262470491963644302907209203716),(1085,16712007776),(1088,415961757322706005379592093700),(1091,8560181062994285076582),(1096,1523770),(1098,16980418656),(1113,136902688120985),(1117,1080995318114664551),(1119,1062975417483559014),(1129,139104060145760),(1162,2576128492272046993798200480104454),(1195,1139516821349032090),(1204,837769594772398143),(1209,89464680079549716725309476),(1263,1117014211945234460),(1265,106389641527147773028442129),(1267,11806425167262682415121),(1271,11806425149670294986797),(1275,1067479014090604588),(1309,106389641527145573267013661),(1311,13208377720715449131055),(1322,3547457),(1328,3383607),(1329,36574175444402937182822429),(1332,3383655),(1334,16711606425),(1357,572008833682432038),(1361,11806208974138462412825),(1366,129757741818020),(1367,3449209),(1369,3383679),(1371,13422764104),(1372,129757741351045),(1375,38387564223370525569056809),(1387,127558718529700),(1390,500914421643819640010762882085025894088710),(1397,3137889),(1398,38387453493361539474456656),(1412,125907571646628),(1417,10872717364),(1423,36574175403855696391118880),(1429,1860056472475148375),(1441,36573843362462369485029408),(1461,136902688121001),(1463,136902688047273),(1465,66526963769396),(1470,1031445275444060308),(1479,1720444883154165822),(1480,76473450493251442659688617),(1485,16980344941),(1487,139102986403949),(1488,111225861386506744732852297),(1502,1085496718383685828),(1505,11806488200064943972400),(1509,127558718136453),(1517,89464311009554755215458312),(1522,1396172513494884393),(1523,1693419987324706841),(1525,1693419986854944809),(1529,36573843362444225194147860),(1538,136904567357641),(1548,299612925157436709688140177437),(1556,16711491737),(1557,16711688345),(1559,217895582757038166813528195080),(1562,106389641527147772021833753),(1580,2398355985748178812960),(1591,12618009845614873600070),(1597,111225344855152483302449200),(1604,1026913077574344741),(1606,855785096551391255),(1620,210564597743704),(1628,136904567169193),(1631,1121523864054538393),(1640,1139547061341356152),(1642,2292179711696774707165239630397465),(1653,13577871053491303743536),(1664,89464679944432381115793433),(1665,2150175607069896720337866078683142),(1680,139104060407869),(1690,15705145396),(1692,139104127590452),(1700,136904768495799),(1705,11806488200064876650521),(1706,1139539913710731452),(1707,38387564232380474274070576),(1710,1720444884228038750),(1712,14093884491596093202491),(1715,128656552034344),(1724,7121204404911619604625),(1736,104465954168855),(1739,1139541005369638964),(1748,89464347821974261319671843),(1768,4685909891718796730393),(1769,96718234826097956214775833),(1772,31133086873886977576714262),(1777,1720444884026662999),(1789,33249297426078882578489385),(1791,136903694753975),(1797,11806353092076122857503),(1798,279807698175818435469571915808),(1801,299612925157369155694736310301),(1829,111225344864155832655675433),(1831,16711753897),(1835,34156213156240481751449648),(1840,314467903397424396375348027424),(1842,84628386370166254490329113),(1847,14130750952647586144329),(1859,1116981778298609784),(1860,106389641527148872540430368),(1867,812122821726039217393512292360),(1873,8449581673792694198408),(1879,136904567087273),(1885,29319919527920164951162950),(1895,3800421132487614578713),(1901,695756458033213471552994615304),(1904,12618036868861905264713),(1918,3800421132487614603289),(1923,11806425149670295044137),(1930,2089306090804246212804507454439432),(1939,16980517052),(1946,14093884482798926389303),(1951,9334921798841802350744),(1965,12885893184),(1966,106389051208817216156344337),(1968,4685981958111478079561),(1969,125357210992693),(1972,7379269648765816676404),(1977,15705350341),(1980,139103993372860),(1987,74958086829595815662329929),(1990,136345952133193),(1992,31133049917325893372657684),(2025,12214804534),(2030,38387859353258007475183678),(2036,812120101421584147896101838865),(2037,16980222140),(2038,136354743648309),(2070,16913006656),(2071,16913301557),(2084,15301812324),(2086,1867897),(2089,163281637924902),(2097,31132127521590258159665193),(2105,1139547060871864440),(2108,11806208975238309716009),(2109,1917132),(2112,9335101965919057543316),(2113,139104060186811),(2116,11806353092076055748637),(2125,16980459741),(2126,16980476138),(2132,96718234970215894344900633),(2138,36574175403855696256901152),(2139,1080973869852729385),(2164,1139539913710534820),(2169,16913465397),(2171,111225344864155832655814697),(2200,132506990715081),(2209,139104396091436),(2213,11806208974138261184544),(2214,2064505),(2218,27039018126277227942404603511050983243172121018374),(2219,11437553339481406758953),(2225,16175112393),(2226,136352327270453),(2227,139104396091596),(2230,991318),(2240,16980517101),(2243,3088737),(2253,12618144970096973111318),(2254,16913465464),(2259,8120967257),(2285,15237582624166152822822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472778 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a035c65307bd 0x165c13040798682 0x1fe0108cd080f7 0x3c1a041c055054d) (w 0x9c62c4085804e 0x286022835a811f 0x8a037c39300dd 0x6442c340238be2)) (q (w 0x2ce07180be814f 0x7b205ac2b10fb5 0xfb400740bb870a 0x30e200800e817f) (w 0x3a062c697001d 0xf8c00740c98d3a 0x35e1ee800e819b 0x3a071c60b001d))) (q (q (w 0xf9c00740ed87ca 0x3d6304800e81e3 0x3a080c713001d 0x1c4400741058e1e) (w 0x3e386800e820f 0x32085c3a90019 0x1574006410d8746 0x4660d9800c8223)) (q (w 0x3208fc1b70019 0xb7c0064127834e 0x1f609c807c801b 0xe7a095c1390ac1) (w 0x3d4040412f8272 0x4ce36c81d08103 0x4d636d8615134a 0x4d437181630539)))) (q (q (q (w 0x4e608886f6826b 0x266c4d08efd1199 0x58c295852f00c2 0x244c36c89a503ee) (w 0x52e36d81d1026a 0x53e2958c050539 0x1fbc15183bf0019 0x1324224868d0f96)) (q (w 0x58c25980611342 0x14f44a78f6303ee 0x23340a7899b009e 0x244c0a5896b14da) (w 0x64c1d64061826a 0x20e2a081110106 0x40b209ac80105c5 0x2fc082406180c2))) (q (q (w 0x52e0309164817f 0x1acc088810d173d 0x1b3c17480a712ca 0x41340e840a780d2) (w 0x54e0858138829f 0x62c2058607016d 0x2de3ed81ff0cba 0x3fb20abc23504fd)) (q (w 0x58e36980b70042 0x58c0e880b72099 0x5ae8c382ae82c7 0x181c03581db0b89) (w 0x58c2ac85d320f6 0x9fc035907a82db 0x3c9c12a839d02da 0xc0410b406b8ab2))))) (q (q (q (q (w 0x58c2e986f100d6 0x5b6379806b9e4e 0x5b60b686630b29 0x5b426b91670de5) (w 0x1ae0b185d300d6 0x41a0b6c0cd0209 0x3b401f4171819a 0xac83d40ed81e2)) (q (w 0x5ee14d86f68057 0x10920c8d04d0001 0x30c082419b819a 0x109407182d4834b) (w 0x1092071c1a5020a 0xa3c2e541a58626 0x1ca42d741a781ea 0x2562011c04f0046))) (q (q (w 0x2a8a0d4c9a100aa 0x8ec42d8a55071a 0x412034c05500d2 0x5ac36e41b1818a) (w 0x5c41d785130326 0x5ae03c833302fa 0x169435f802f1ee5 0x5ac41682390b56)) (q (w 0x25c18084170822 0x197437a85e1047a 0x192431d87d882d7 0x64c270417d8e82) (w 0x31405a86f48367 0x253c0cc823b0322 0x2dcc245812b0ca6 0x2d402580c4836f)))) (q (q (q (w 0x194c31186f5016e 0x2164412857f10a2 0x3d742c284c50a82 0x14745f58859104a) (w 0x6640db913112a6 0x15044448951129e 0x12e245812b0ca6 0x254c28e8e6112b1)) (q (w 0x39bc0e28706816b 0xd044ac856902d6 0x2d40c08193118e 0x34c4a589530a82) (w 0x3340d840b580d6 0x1ac069894b016a 0x44c40259083129a 0x4134245812b0ca6))) (q (q (w 0x4134323890c8097 0xe6458940b583a2 0x2de18581b5050e 0x355c4b286350865) (w 0x178405b82e50c7a 0x7448b189610d06 0x744289851712a6 0x32a438240b7829e)) (q (w 0x17843ed89610d06 0x7442f08fdd03a2 0x2de0e8914d016e 0x4ae4388aaf0475) (w 0x53e0e88513171e 0x114341812b0e09 0x2dc486814f0fb6 0x145c05a89528257)))))) (q (q (q (q (q (w 0x2d605b81d10346 0x74405a812b2299 0x2de0628d34816b 0x2732095c3b30209) (w 0x5d40a6414f96de 0x47e1be8127023e 0x752093c0f520f5 0x5c4199857304a6)) (q (w 0x37c0748979019a 0x3d843718f9113f6 0x24841a687c913f6 0x8450a83790c6e) (w 0x5360c9895d0196 0x2484082867b02b1 0x1b9472785cf081e 0x8450a895d0dc2))) (q (q (w 0x14ac6ff89790fd6 0x5ac6e889fa82d7 0x27342958dff12f2 0x42c1bc8433029a) (w 0x420c4c7909d0dea 0x285c61588db142e 0xde40bf4181a09a 0x2574032817f8302)) (q (w 0x6de06b81068363 0x92a0dcc21b07a9 0x41340f341c58bd6 0x5ac40a8806838f) (w 0x263c31b89cd00ea 0x12dc2bc86910216 0x71c46d895d1912 0x285c0108a1505ca)))) (q (q (q (w 0x25e20e5c92102fe 0x72e50b81cb0fe2 0x273439681b90fd5 0x257407980fd0f5e) (w 0x4e40dcc021142a 0x16a09cc92111b6 0x8449088150fd6 0x4e40dc810a80b7)) (q (w 0x285c0e388db00b6 0x16e0e5892102fe 0x273468081210c95 0x16c4bc8dff0a56) (w 0x285c0108a1505ca 0x5fc64481b107fa 0x24844ae81c711b6 0x30a450b405ba09a))) (q (q (w 0x35c082413980b6 0x16c1288a168363 0x41ec0a6814e8373 0xd3437b8feb0222) (w 0x4e446d805b142e 0x5ac4e6414d8372 0x3a43a78f910796 0x27ec28a817f0f92)) (q (w 0x32c02d8a17069a 0x4e446d810b0326 0x5341ce898f0372 0x24445d40e992ba) (w 0x3d840b8816d0ae6 0x25e46ff852b139a 0x1f240dc89fb01d2 0x285c010834d007a))))) (q (q (q (q (w 0xf6824805b0302 0x19ec3798125001d 0x132463d8e4b0c6a 0x263c13680bd139a) (w 0x29843be88250072 0xbbc3e687d30faa 0x1b8449085cf0706 0x29b42978c2912f2)) (q (w 0x8450a82b70332 0x257402a88db142e 0x61401e89a50322 0x45c280400fa09a) (w 0xf5202dc4a70946 0x1d4040821120a6 0x18b408283b307fe 0x12dc219805b05ce))) (q (q (w 0x25e425a81910fb6 0xbfc4908c890b9e 0x285c01a82990b1e 0x1bb44ae805511b6) (w 0x269400787db142a 0x31ea01ad04d007a 0x2f44e6801d1736 0x1f4c3c6877d12e6)) (q (w 0xba401389b90fa2 0x25e401a8021142a 0x30a4644892114da 0x14bc37085cf001e) (w 0x285c4ae805511b6 0x263a00ec03d134a 0xe4483c8071076a 0x30a44bc8921003a)))) (q (q (q (w 0x257402a88db14da 0x8450a800f05d2 0xf44d28035142e 0x1924681400fa092) (w 0x2574007902e803b 0x10840788174801f 0x51c08c834f084e 0x51c1a1811e806b)) (q (w 0x16e0c986b6807b 0x253a038c0611355 0x87c43540758296 0x3b4071408181d6) (w 0x2f607a81048123 0x274a064c0c902d9 0x249c51281d10c6e 0x3a6368813281c7))) (q (q (w 0x3d4123400f801e 0x3600680e0822f 0x34d2070c057118d 0x34025c5590096) (w 0x362c491430de6 0x4662be81451a05 0x280208bc2f1022d 0x252a056c9d3015a)) (q (w 0xfa08fc8c900aa 0x33417d81a507b2 0x249a01fc0c90682 0x2dc36240c99166) (w 0x18ac4178394816f 0xd2c1a78926824b 0x28ac0108a268267 0x238466a89d28273))))))) (q (q (q (q (q (q (w 0x36606c8b12828b 0x28920a3c09901d9 0x42c009414d80fe 0x42c2bc40139302) (w 0x5ae0e488c8829f 0x5d65c78aeb0951 0x10920bfc10b097d 0x145c4ac41818702)) (q (w 0x3e607c8a2a8323 0x75a038c00100e1 0x84408740eb81d6 0x696051916c821f) (w 0x4d62cc81350ec1 0x6e64b286cf03a1 0x17120e3c25f001d 0x30c00b80ff011a))) (q (q (w 0x5e007818b04f6 0x5ba046c6cf00e1 0x10ec2ad852d177a 0x3a07fc00f0316) (w 0x185c007416f8c26 0x72e21d800e8393 0x3a0e6c611001d 0x16ac00741cf8b5a)) (q (w 0x75e2d2800e83ab 0x3a0edc5a3001d 0x183c00741dd8cd2 0x796102800e83c7) (w 0x3a0f3c1fd001d 0x195c00741ed8b52 0x7ce5e5800e83e3 0x3a0fbc0e91b2d)))) (q (q (q (w 0x355400741fb9a72 0x7fe3f1800e83fb 0x3a100cab9001d 0x27dc00742058652) (w 0x82e418800e840f 0x3a10bcf73001d 0x42040074223955a 0x8b656b800e8457)) (q (w 0x3a11bc32d001d 0x3a8c0074239a1d2 0x90e5c8800e847f 0x3a00fc01f001d) (w 0xc1c007424586da 0x8a6114800e848f 0x3a124c5fb001d 0x62c007407380e6))) (q (q (w 0x92e5be800e8317 0x3a126c641001d 0x1a54007424f8816 0x95e45f800e84a7) (w 0x3a12fc5ff001d 0x32e400742618b3e 0x996323800e84c7 0x3a136c2ab001d)) (q (w 0x3a43ac426f9612 0x9e67bc800e84e3 0x3a112c0e90449 0x1bf4007427b8ab6) (w 0xa0616d800e84fb 0x7020dac1b5001d 0xcac00741c181d2 0xa161cc800e8507))))) (q (q (q (q (w 0x3a101c0e90405 0x1b40074287867a 0x39e073800e80db 0x3a068c0d1001d) (w 0x2bc00742318462 0xa3e22a800e815f 0x3a149ceaf001d 0xb40074015802a)) (q (w 0xbe017800e805b 0x3a03dc07b001d 0x2254007407780ee 0x3a60748114801f) (w 0x202a08ac27720f5 0x2bc0f64277a16e 0x79c00340af84ae 0x42dc13b83ba83db))) (q (q (w 0x8bc0df88d084ef 0x238402a89aa837f 0x6e636b81b8852b 0x18400ac0150035) (w 0x7360e6804480c3 0x1a0dcc6ed0371 0x8c4b041e583ca 0xa5e48688c712a6)) (q (w 0x24a14cc2811eb5 0x150408881930196 0xa7636981ac8127 0x53214fc1490866) (w 0x954140804f0126 0x3e449389d303a2 0x9ec14f81a111c2 0x24e0dc8149050e)))) (q (q (q (w 0x97c0eb81f1042d 0x2c4a10bc1510452 0x1b4c0f3825f03e6 0x33ac0ea4217842e) (w 0x10b417284c90453 0xa5c4a98961121a 0x9844ff429f84ee 0xb9421682288543)) (q (w 0x2474011c4c90046 0x215c3be82a11392 0x98413b80a30dba 0x214c0114229849a) (w 0x243c4b7897d0b5e 0x9dc2f280930452 0x85c126815104c2 0x3f44b0402382d6))) (q (q (w 0x4a0b5c9d10776 0x25bc0a587fd01fa 0x252c08f88c9121e 0x77c04981b9034a) (w 0x54410b80230416 0xf0436983088027 0x29848b6873103f2 0x2adc2f886dd10a2)) (q (w 0x7ec6904023845e 0xc241728bc3023f 0x7e436984b7121a 0x216c5308a5522da) (w 0x8bc2c486dd10a2 0x41ea0d2c7db04ee 0x8c02241f983e2 0x3f4c10587db034a)))))) (q (q (q (q (q (w 0x54400980930566 0x8e33b827a8027 0x5120d2c67704ad 0xb944ef810b173e) (w 0x249c071802d03d6 0x5160e88a2511c2 0x514089c1130349 0x1ac04981b90046)) (q (w 0x24e00981510342 0x24c0d2c6770865 0x2ba009c1510026 0x97c0f981ed04be) (w 0x2be11b80068127 0x5c1428297085a 0x7b60a4827b050e 0x266c48980830531))) (q (q (w 0x16240f680550742 0x524143827b002e 0x1ee03d827a802f 0x6e403d81630b11) (w 0x20e0fd827a80f7 0x24c48681af053d 0x17c436e88570efa 0x5c2f289530992)) (q (w 0x1b4c041807b0d5e 0x10ca00bc6d3118e 0x7740fc407b83f6 0x453400b800e8107) (w 0x5e0e880138026 0x8c0bf811301c5 0x5c14a806b0742 0x6e40098a2b11c2)))) (q (q (q (w 0x8cc0da81148027 0x71c0ea4017840a 0x524379814909ee 0x1ff40ef81d48127) (w 0x254c14b8961085a 0x44e02c806b121a 0x2d0c08ac1111a41 0x17dc0cf82e11832)) (q (w 0x44c4868953129e 0x1484049823104f6 0x544041801300b2 0x44e0a8800f0127) (w 0x6be088810b0df5 0x16a089c6d30225 0xa0407c81af0a82 0x1f7a02dc6ed0292))) (q (q (w 0x16c090806503d6 0x1ac4e981d1144a 0x67400081a10046 0xc840a880590226) (w 0x5c00340018026 0x74200bc283050a 0x24e0a8800f0126 0x1bcc13b85410365)) (q (w 0x1ac290827b035e 0x33405e907a81f3 0x3e40ee80010026 0x8c406681070ac6) (w 0x4c000815100b2 0x44e0ee907a81f3 0x52c06680bd0866 0x38c0bf40bd80aa))))) (q (q (q (q (w 0xe8405e80f90046 0x24c02a814b00d6 0x40a880590462 0x94c00340018026) (w 0x4c4443822c8027 0x18412486e10ea6 0x9246a4406b8002 0x6000806100d6)) (q (w 0x2192014c0290411 0xa407f406b8682 0x1a9c2e18451049a 0x8c400080c30316) (w 0x24e1d081508053 0x68205ec03902a1 0x11f2061c093053a 0x25a448689530322))) (q (q (w 0x16241ba8f5b0da6 0x2f406187db11a6 0x24c0a4827b0342 0xaa05ec151050e) (w 0x54405e829b022e 0xdd41bd80a88057 0x25341da851d08fa 0x253c4a5890d12a6)) (q (w 0x52413d85890da6 0x43c70640a9850e 0xbbc0cc84c9011e 0x274c44883b5005a) (w 0x289449389ab03a2 0xac15b80a912fe 0x9ec143809302c6 0x5c0a881850292)))) (q (q (q (w 0x97c0f98012802f 0x3a009c1510106 0x170a015c151053a 0x97c228824f024e) (w 0x24e0a8800101a2 0x2a61ce82cd0361 0x426a05ec20b02a1 0x20c0a886f3034e)) (q (w 0xac04980bd08a2 0x7f4089402b82a2 0x7c40d340938df6 0x38e04186f28187) (w 0x22244a9815d2335 0x54207cc95912a2 0x2dcc07c40ff81c6 0x19c06f85890da6))) (q (q (w 0x444278820d09f2 0x54407f84f703fe 0x401583410462 0xa444864067817a) (w 0x254a07cc94f12a6 0x1624369894f14c6 0x44427b81ff00ce 0x2f40a880ff0a82)) (q (w 0x5cc044809080cf 0x41a081710ae6 0x1a4a044c231002e 0xaec236818d0c76) (w 0x144c264847d216a 0x24340fd80f91a42 0x253c4ac888912a6 0x8c413b81510da6)))))))) (q (q (q (q (q (q (q (w 0xa40448589017a 0xa6015801700ce 0x76411a80bf04fd 0x88c07a86330b96) (w 0x156400b808320f6 0x55c2e5408382a2 0x114404140918c66 0xac05e80670052)) (q (w 0xf52014c151001e 0x20941e88161038a 0x29844008ab30f26 0x15a4420884d1096) (w 0xae17281eb0a22 0x15143d981290065 0x2a6c0ba88770426 0x19e2b483cb1e6a))) (q (q (w 0x36a409e87510251 0x1e7c3c9828d0066 0x20a440f82670f66 0x150483984a90c66) (w 0x19c448839d0df6 0x1aec33d867f0c92 0x28042b4802b1c96 0x249c01681eb05ca)) (q (w 0x68433b81af0026 0x1944bf89bf116a 0x58c51284c9002e 0x2f44e9815103a2) (w 0x41cc379402b8052 0x19dc00984510186 0xa40a880bd0056 0x832009c151001e)))) (q (q (q (w 0xe7403586fb09e2 0x4c33b800107ae 0x1bca015c02902a2 0x19e01481510cee) (w 0x19ec1d982270121 0x41cc576817503aa 0xac033854109ee 0x40d085690682)) (q (w 0x28942648a010a22 0x5c2288677048e 0x544009802313a6 0x18ec8aa402b8052) (w 0x13463d90f70b06 0x1e343be88250a92 0x1f4c3ea874b0dfe 0x7ac1c181990fa2))) (q (q (w 0x1ae264851105ca 0x26ac03589df00cd 0x22d4376802b0112 0x140168a01137e) (w 0x28940e8806513a6 0x8c2288677048e 0xa4009801702a2 0x182009c151001e)) (q (w 0x600080131856 0x5941e481431d11 0x42c13c8d348027 0x9aa00bc10b1fd6) (w 0x794137402383ba 0xad41b7402984fa 0x86c01b402b82f2 0x231c4868959006f))))) (q (q (q (q (w 0x2532033c0011296 0x44a5890d01a6 0x9f402e80068107 0x964295801f047e) (w 0x544615800102a2 0x304019807280bb 0x72c2bb824b000e 0x2dac00f40078a5a)) (q (w 0x243404f894a803f 0x2268c081da80e7 0x2460e5805d03c6 0x2892039c0730001) (w 0x27e4ff897d0146 0x476c0c287610b31 0x249c10d85dd02b2 0x280447081d112fe))) (q (q (w 0x17404f8683053a 0x28e00080910052 0x1b42c18193035d 0x2564486821d0ad2) (w 0x43418889118e 0x2fe2a08364817b 0x20943be86d30179 0x1b74428885910ae)) (q (w 0x413a85d90bca 0x1a0c595881c817b 0x1ea407940c18002 0x160c2a0821d0502) (w 0x5fc0c980c1055e 0x74400285690a2a 0x2f445a8a0111c2 0xa404880a304ea)))) (q (q (q (w 0x112051c00100ba 0xa403340bd9e4e 0x176436e88510da6 0x429080910b12) (w 0x6cc2a080e28053 0x158c00085210bb2 0x2442c4802902e2 0xebc02e80a302a6)) (q (w 0x7ac13789268053 0x19e1c9811b03be 0x784060c219109d 0x1cb4448810307aa) (w 0x255c02180490ed2 0x30bc3d487b10f5e 0xb40f580f302f2 0x25fc0ce80cd02e2))) (q (q (w 0x32c500851500ce 0x74451281930726 0x24401489bf11c2 0x17405181530742) (w 0x1ecc07940298002 0x28e007805c80cf 0x44428040298052 0x1b4c03940c381b6)) (q (w 0xa40488265013e 0x1b4c041409f8002 0x17413280a98152 0x27e014809f0002) (w 0x21a069c10b01d1 0x2442c44087873a 0x466c64685b881c7 0x21cc1d987a30ef2)))))) (q (q (q (q (q (w 0x15a46ae80b510ea 0x1a0c2ec834112b2 0xc04340b58002 0x2d2043c0010682) (w 0x38c014809f0da6 0x15cc0d58180816b 0xe8406680e982e2 0x38c35780b501e7)) (q (w 0x17404f80030682 0x5640e3409f8052 0xb433b868303aa 0x9940488927144a) (w 0x4014805d0396 0x2d604f81d112fe 0x38e04f80911449 0x19ec530812b17c9))) (q (q (w 0x86c1ea81590f12 0xa413280c9005a 0x402e83a112fe 0x27c0e880b501c6) (w 0x19dc14280ae816b 0x4b429f40af8396 0xf3c1e6883f0a8a 0x1ae431d84cf0176)) (q (w 0x2bc172806f0d66 0x21cc3e3879f0efa 0x15a46f1887710ea 0x30c0438a011122) (w 0xa402e81cb0a5a 0x17740e889bf116a 0x289434180b5000a 0x3cc000809f0122)))) (q (q (q (w 0x2d400183410122 0xa6051802900ba 0x9640b78cbf003d 0x74200fc0010052) (w 0x39c0eb4029835a 0x1be224820280bb 0x2e82043c15302a1 0x1d3c50040918516)) (q (w 0x2f41ce88910796 0x27e00f89d30a3e 0x16e438283230011 0x21345348ab30e5e) (w 0x27a051c0011082 0x25fc06581931f0e 0xa414e88e113a6 0x40a8801f010e))) (q (q (w 0x20c1ce8270810f 0x1b4c039c1d100e6 0x512041c151010e 0x7c085818500fe) (w 0x16c0a6409f8dda 0x249c04f80fd04aa 0x1cc04188e113a6 0x16e0a8801f010e)) (q (w 0xc3c0fa80d5051d 0x7c02281cd2302 0x1b4c01240738002 0x7c1a58073004b) (w 0x13401d40838002 0x1cb40198bdb019e 0x1edc3dd87a70f4a 0x22440f583cb22ae))))) (q (q (q (q (w 0x534085839d04aa 0x26fc4e9897f124e 0x20c00f829d116a 0x40a8805b0052) (w 0x4014801f004a 0x1c5c27b8088804b 0x7c7b48045039a 0x1c5a014c6d30002)) (q (w 0x9c44b0810b0096 0x1164868f690077 0x400f81510052 0x3f412a40298da6) (w 0x3e1c0a6405b8216 0x7444e9819d00b6 0xc8400f802911c2 0xa60008151004a))) (q (q (w 0x1b4c000801f0089 0x76411c40458006 0x22c0de84ff04fe 0x25c36484eb0162) (w 0x7c017882d00f2 0x1c5c8c083410006 0x203cc00103ea 0x2541f040838d56)) (q (w 0x95483980790cf6 0x28940a68717073a 0x28047c68f610ad2 0xa402289d3033a) (w 0x5440128321003e 0xd2c03940258002 0x24540af8e888053 0x18ec17587e1107e)))) (q (q (q (w 0x1e0435c87730c92 0x1a0c0e984c91742 0x207c421886f0002 0x11600085db0fce) (w 0x2da02ec1cd00b9 0x734187828f0942 0x54438b80252302 0x1cc01d890c80e7)) (q (w 0xee36981510b12 0xc3c36280c520e5 0x74402d8927039a 0x460437a801f13a6) (w 0xec5128717004a 0xecc831407382a2 0x3140178267020a 0x2384014892720e6))) (q (q (w 0xe841c9897f00e6 0x420c448871701a6 0x940a88a252302 0xa6000803b03a2) (w 0x1401f805b00b1 0x28948c086f50052 0x54401d81d113a6 0x2562002c025003e)) (q (w 0x231c5f38859027e 0x428e894b0bb2 0x28ec0f486ba8053 0x132428e85d90c62) (w 0x1df442c88250f42 0x31bc112800110ae 0x48c74b84490022 0x132428e801712b2))))))) (q (q (q (q (q (q (w 0x2144400801f12a6 0x5e00088590f42 0x96c6bc81e701b1 0xb3c02f821101be) (w 0x3c40768325064e 0x298431580170766 0x176436e8851155e 0x25341a5851d0742)) (q (w 0x7c4a9802902d2 0x252c012914d000a 0x39407640178002 0x1b4c00b40298766) (w 0x5e012914d0152 0xbac14480ef06c5 0x1ac435c86490c76 0x208c3e0877d0ee6))) (q (q (w 0x25342648e89103a 0x17644a8888912a6 0x36445f9402f8002 0x83c1ba802f0196) (w 0x176400f8241067e 0x33408385630742 0x1640c9816d0cf6 0x1b448b402f8002)) (q (w 0x20943be86f31d12 0x6cc42c88570a82 0x1640c9802f0dba 0x176400f81bf02a6) (w 0x3340838563000a 0x948a6816d0cf6 0x2562017c001002e 0xb9435c88410106)))) (q (q (q (w 0x254c486851d0992 0xc36980010bb2 0x5b42b1867b005e 0x3348a683a1020e) (w 0x14012801f002e 0x420a00bd19d0007 0x26c000402f8cee 0x18dc0ce8a010077)) (q (w 0xe840a981210326 0x7441fe88e1002e 0x1400f800313a6 0xf1c3428dfa807f) (w 0xaf4426405b8002 0x9a434287730442 0x1cdc39f884705b2 0x278c0c380510e66))) (q (q (w 0x4411285491476 0x1e8c74b812318de 0x112409284c90f42 0x20fa028c0010bb6) (w 0x3aec0cb85450a92 0x96a036c0010892 0xb3c02f8e8703ce 0x40407880ed0052)) (q (w 0x19ec108806d0ac6 0x4c2db8a3f0b76 0x22d402887bd1066 0x249c07d84c9137e) (w 0x11240928133033a 0x400f89d30bb6 0x4040a388188027 0x15ac191867b0022))))) (q (q (q (q (w 0x16ec74b81230ac6 0x1f0c28285090b6e 0x2084530880114d2 0x176c4df8013103a) (w 0x274c224819d0992 0x28042888001003e 0xe8401f801f13a6 0x5fc002802f1122)) (q (w 0x460018017004a 0x1343c481e101d5 0x16c1ea8dd9008e 0x7ac2ed821b1e2a) (w 0x3a2009c0010892 0x4c4bf80cd0682 0x4411e8a010a22 0x5c1d0802f1122))) (q (q (w 0x7444e984c9007e 0x1abc00188b5137e 0xe00f8025000a 0xc21b807b12c9) (w 0x69451540058da6 0xe0028003086e 0x2722002c6d702b5 0x56a008c8d1026a)) (q (w 0x28400d86d70742 0x400f80030042 0x1b5c0a9815a802f 0xc01080a10036) (w 0xc7a012c001003e 0x1143d380a30122 0x235c4da851f0196 0xe4c7b084c90bb6)))) (q (q (q (w 0x1a0c00b80250022 0x8400f81770142 0x4600080030036 0x5e00180310035) (w 0xc00d83a1000a 0x34a002c001003e 0x7c46f801702d6 0x5e00280030042)) (q (w 0x18d443b8067035d 0x59c1728abf1bc6 0x15a436b815b0526 0x4400d88d11392) (w 0x1a0c002801f0006 0x59a012c001002e 0x194149831f03d6 0x1e9c36b815b0242))) (q (q (w 0x235c4da851f008a 0x1400b80251ec2 0x6c00f83fd0022 0xa002c0010006) (w 0x9444944011826e 0xb2400040178006 0xc00f80170fe2 0x160028011001e)) (q (w 0x8c1ce82791acd 0x1b6c0698138802f 0xc61580048047 0x6c36b8022800b) (w 0xac0db40238006 0x1401080d70362 0x2e2012c0010006 0xe84131801f0022)))))) (q (q (q (q (q (w 0x14001803d006a 0x194449440298002 0x2752015c00304c6 0x1f2a017c01f02a6) (w 0x54c4718a030892 0xa401180030036 0x4008802f0056 0x3da011c0031856)) (q (w 0xd0c066819b0702 0xa400282630042 0xc0118c2b0212 0xa409b80b88053) (w 0x7c011814f1856 0x8e000800304c6 0xa60c980cb0075 0x243c0148c2b1185))) (q (q (w 0x6c00f8917123a 0xa6011800304c6 0x18dc4b7811b1391 0x92015c1eb0726) (w 0x14440098891073a 0x234446b88c90992 0xe8401588cf10f2 0x8400f80a10172)) (q (w 0x8c00182630036 0x30ac00080290022 0x2542db40138006 0x158c33d80010892) (w 0x245c48e817102da 0x35242e78263003e 0x140098dff0a1e 0x3041ea40058006)))) (q (q (q (w 0x1cb402180490012 0x1ebc20c81e10ed2 0x7ac44887a90f62 0xe8479f80650066) (w 0x26c44ea89c90196 0x6c36d809d11a2 0x173c1a180110046 0x37fc002850f1a92)) (q (w 0x400f80030026 0x13c76d8e648013 0x4e44718a030992 0x3f402c40258002) (w 0x1b6c00480250742 0x143c00880230036 0x1400180131bfe 0x8aa002c0031856))) (q (q (w 0x21ec25b800b01ba 0x63c05988810966 0x224411080ab0306 0x112428c8ecf0076) (w 0x245c48e890f002e 0x4405c825d0196 0x7c13180051856 0x4001801b0046)) (q (w 0x25bc01b89c88013 0x2401986370f52 0x97405c80cb0742 0x8400f80a10022) (w 0x30ac01182630036 0x1fc40008003000a 0x266a001c003000a 0x16001895300aa))))) (q (q (q (q (w 0xc4b280551359 0x2e0018f5a8013 0x1c2008c0030119 0x90a009c0031eb6) (w 0x103416987030cf6 0x160c2a084c31a42 0x46040d48569055e 0x29544288ab3033e)) (q (w 0x8ec42c882510b6 0x1f6c290801300aa 0xae403880110012 0x12c0bd40178006) (w 0x29540c28d53129a 0x148402a823b10b6 0x6e00180710fb6 0x6c60c81152295))) (q (q (w 0x295400b890d0bc2 0x1540cf823b10b6 0x1f6c8c085210026 0xae403880110012) (w 0x3062008c0030002 0x1b3c00440178bc2 0xc0c280710572 0x3584053894c8037)) (q (w 0x214442b8ab30efa 0x4c02a81a30dba 0xae42c486830bb2 0x4038801b0022) (w 0xe48a6401b8006 0x21445598d61129a 0x1c402a81a30476 0xc00082b90026)))) (q (q (q (w 0xc00880710b12 0x4c1748068803f 0x7c00180710b12 0xc00882b90036) (w 0x4e00180748023 0x74200dc10d0125 0xc0098015052a 0x2600488e2803f)) (q (w 0x7c010c1852299 0x960e481ce8047 0x243438b80e70445 0x52400f8589001a) (w 0x92014c01300ae 0x29417c40258396 0x1dbc1db8745102e 0x25340ca8407081a))) (q (q (w 0x13242a0817b06f6 0x22244a88011186a 0x29544288a691002 0x209451d85d910b6) (w 0x68c0cc823b10b2 0xae0008013003e 0xb5a012c0e70049 0x2c7c1ba837b0766)) (q (w 0x14012890d1ba6 0x216c52a80290056 0x15c07081a30476 0x6640dc80090292) (w 0x16011801f0026 0x140dc82b70011 0x295408f90a8800b 0x154290823b10b6))))))))) (q (q (q (q (q (q (w 0x44438b8589075e 0x24009801f000a 0x156405b40238372 0x7dc0e680258e2e) (w 0xb84174890d0b12 0x4402a806905a6 0x8c1d7801f0026 0x1400f81b90012)) (q (w 0x2402a807a800b 0x10dc002801304ba 0x2002c013002a 0x5f456e4009802e) (w 0xba42ec8e0b13ce 0x3ec00240118002 0x4264806e802b 0x7e0018060802f))) (q (q (w 0x16248a681110e2d 0x4428e81c28047 0x2544444895312b2 0x214440085d902aa) (w 0x215c3be885b14aa 0x14b412540118002 0x147411d4029800a 0x4636989530022)) (q (w 0xae00280631219 0x6ea008c0110da6 0x9c5cf89530a3a 0x444014801106ea) (w 0x8c2ec8021229a 0x400280db0016 0x81c02e89288023 0x2432010c01f086e)))) (q (q (q (w 0x1b4c0108589048a 0x4ec1e080248043 0x1b74169885b14aa 0x254c2ef851d1c26) (w 0x24340158265039a 0x44010800b071a 0x42c4914d2302 0x2532010c6d3000a)) (q (w 0x216c0bd8a552112 0x147442e823b0a82 0x2434015826512a6 0x4400581990042) (w 0x1b4c0028001229a 0x254c068890c804b 0xba41c68e130da6 0x842ec800b004a))) (q (q (w 0x4600080050022 0x10dc008800d12c9 0x22006c6d3003e 0x340118009a34e) (w 0x462005c0110016 0x20943248c6f08fe 0x214442c846d1002 0x132422486850cfa)) (q (w 0x144c4a980f90476 0x61408889590052 0x10dc4a8888912ca 0x442f0823d003e) (w 0x400980db0016 0x3636980050006 0x72c03b82371625 0xdd405f40218292))))) (q (q (q (q (w 0x8e0cc8e1310ba 0x8c369802112a5 0x178400982ef229a 0x4006800b0022) (w 0x2c00480128017 0x88a004c011001a 0x314319807f04e6 0x289438b90732302)) (q (w 0x2421b8a2b00e2 0x412005c003003e 0x18cc005812f06ce 0x46044ef9073018a) (w 0x1c4512807f0e2e 0x7c21b80091456 0x7bc03e400b8006 0x1564100826d066a))) (q (q (w 0x7c0bd829b20e6 0x360738149030a 0x62433e86270d61 0x20941af80ad0a92) (w 0x1f5410f87c10efa 0x422404787cd0fa6 0x5540068891076a 0x9c4df8927033a)) (q (w 0x26ac0c2819903a2 0x2bc4e984c90bb6 0x7c00484371456 0x3600180010016) (w 0x19f424e85450381 0x209487b8c7b015a 0xbbc3e987d50efa 0x274c2ed800d0706)))) (q (q (q (w 0x7440c280af0332 0x2451589bf1356 0x4005801f086e 0x19dc37d400d8006) (w 0x27bc1da8891021a 0x46001801f1356 0x142400c86490101 0xe540918c7b0b76)) (q (w 0x1e9c3e1877d18de 0x1f443e9880114d2 0x22d400887cd0f9e 0xba40e88027137e) (w 0x112428889ab001a 0x274c2ed8a2b1402 0x10dc4ef80db0052 0x4005801f0012))) (q (q (w 0x212008c003000a 0x1c472b867b0256 0x28042248011033a 0xa44e985db0992) (w 0x74421b89df01b6 0x26ac005800d05d2 0x4001801f0012 0x7463d4013800a)) (q (w 0x1f0c3be8ee11fd2 0x1f343e887d31002 0x224409285750026 0x1324008819d0036) (w 0x274c28884490bb6 0x277c06d80291402 0x10dc51589bf116a 0x26ac005800d05d2)))))) (q (q (q (w 0x14000801f0012 0x7c50040118006 0x4c28880168027 0x19242a287f50fba) (w 0x1ae463d80ad0cfa 0x1f543e1877d104a 0x176c26487d10fa6 0x249c13289d30722)) (q (w 0x2c00682e9137e 0x244d580110332 0x140008003003e 0x9642ac81408027) (w 0x72c29680070132 0x10dc51589d300a6 0x9c37f80410d5e 0x1cd43e787a70332))) (q (q (w 0x1e341ea82150e36 0x22d401683830fa2 0x4c08e80cf018e 0x444d5800b001a) (w 0x7c00489bf03a2 0xc00a80050002 0x40358a008003 0x340088013005a)) (q (w 0x22d44df80270016 0x7c00481d11356 0x4534000c00f0006 0x74400f90f28007) (w 0x10006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h28 h58 h64 h73 h90 h105 h107 h109 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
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
  have good : Claims4 f s2472778 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,(R Z4144 u107 107),Z902,Z902⟩,Z1609,Z2678⟩,⟨⟨(R Z297 u69 69),Z3899,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1072 u69 69),Z1870,Z2810⟩,⟨⟨(R Z567 u28 28),Z3975,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1217,(R (R u106 Z2169 106) u122 122),Z3231⟩,⟨⟨Z758,Z4048,Z758,Z758⟩,Z1506,(R Z2459 u64 64),Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,Z4160,Z935,Z935⟩,(R Z1655 u128 128),Z2696⟩,⟨⟨(R u7 Z342 7),Z3920,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1121,(R u101 Z1933 101),Z2847⟩,⟨⟨Z596,Z3993,Z596,Z596⟩,Z1341,Z2242,Z3324⟩,⟨⟨Z778,(R Z4071 u107 107),Z778,Z778⟩,Z1535,Z2583,Z3536⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,Z977,(R u106 Z1755 106),Z2765⟩,⟨⟨Z440,Z3939,Z440,Z440⟩,(R u71 Z1161 71),(R u101 (R u71 Z2000 71) 101),Z2897⟩,⟨⟨Z671,Z4012,Z671,Z671⟩,Z1426,Z2329,Z3384⟩,⟨⟨Z803,Z4099,Z803,Z803⟩,Z1560,Z2627,Z3589⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,Z1020,Z1839,Z2792⟩,⟨⟨Z496,Z3957,Z496,Z496⟩,Z1193,Z2054,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),(R Z4030 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1470 u25 25) u61 61),(R Z2379 u109 109),Z3432⟩,⟨⟨Z865,Z4120,Z865,Z865⟩,Z1585,Z2656,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3724,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨(R Z911 u90 90),Z4148,(R Z911 u90 90),(R Z911 u90 90)⟩,(R Z1630 u64 64),Z2682⟩,⟨⟨(R u71 Z320 71),(R Z3903 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1080,(R u101 Z1889 101),Z2817⟩,⟨⟨(R Z572 u28 28),Z3979,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1222,(R (R Z2194 u41 41) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z764,Z4055,Z764,Z764⟩,Z1512,Z2470,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z944,Z4164,Z944,Z944⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z362 71),Z3926,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1126,(R u101 Z1938 101),Z2856⟩,⟨⟨Z602,Z3997,Z602,Z602⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2262 106),Z3328⟩,⟨⟨Z788,Z4075,Z788,Z788⟩,Z1542,(R (R Z2591 u113 113) u122 122),Z3563⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,(R Z995 u28 28),Z1773,Z2769⟩,⟨⟨Z451,Z3943,Z451,Z451⟩,(R u71 Z1169 71),Z2028,(R Z2909 u128 128)⟩,⟨⟨Z682,Z4016,Z682,Z682⟩,Z1430,Z2344,Z3390⟩,⟨⟨Z808,(R Z4106 u107 107),Z808,Z808⟩,Z1565,(R (R Z2644 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨Z191,Z3879,Z191,Z191⟩,Z1025,Z1844,Z2796⟩,⟨⟨Z503,Z3961,Z503,Z503⟩,Z1197,Z2058,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4034,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1487,Z2388,Z3437⟩,⟨⟨Z871,Z4124,Z871,Z871⟩,Z1590,Z2660,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3746,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z4152,Z917,Z917⟩,Z1634,Z2686⟩,⟨⟨(R u71 Z330 71),Z3908,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1101,Z1905,Z2830⟩,⟨⟨Z576,Z3983,Z576,Z576⟩,Z1227,Z2228,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z770,Z4060,Z770,Z770⟩,Z1516,(R Z2485 u128 128),Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z952,Z1728,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z367 71),Z3931,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),Z1958,(R Z2880 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4001,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1384,Z2266,Z3341⟩,⟨⟨Z795,Z4079,Z795,Z795⟩,(R Z1552 u90 90),Z2601,Z3569⟩⟩,⟨⟨⟨Z162,Z3858,Z162,Z162⟩,Z1002,(R (R Z1813 u97 97) u107 107),Z2780⟩,⟨⟨(R Z462 u42 42),Z3948,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1175 71),Z2033,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z700,(R Z4020 u90 90),Z700,Z700⟩,Z1440,(R u106 Z2367 106),Z3410⟩,⟨⟨(R u1 Z817 1),Z4110,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1571,Z2648,Z3616⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3883,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),Z1860,Z2800⟩,⟨⟨Z515,Z3965,Z515,Z515⟩,Z1201,(R u106 (R u105 Z2144 105) 106),Z3204⟩,⟨⟨(R u71 Z739 71),Z4039,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1498 u89 89) u125 125),Z2418,Z3446⟩,⟨⟨Z878,Z4128,Z878,Z878⟩,Z1595,Z2664,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,Z4156,Z924,Z924⟩,Z1644,Z2690⟩,⟨⟨Z334,Z3916,Z334,Z334⟩,Z1106,(R u37 Z1911 37),Z2837⟩,⟨⟨Z589,Z3988,Z589,Z589⟩,Z1233,Z2232,Z3318⟩,⟨⟨Z774,Z4064,Z774,Z774⟩,Z1528,Z2560,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3810,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,Z1750,Z2755⟩,⟨⟨Z386,Z3935,Z386,Z386⟩,(R u7 Z1148 7),(R u37 (R u7 Z1974 7) 37),(R Z2884 u64 64)⟩,⟨⟨Z652,Z4007,Z652,Z652⟩,(R (R Z1391 u89 89) u123 123),(R Z2274 u107 107),Z3355⟩,⟨⟨Z799,Z4091,Z799,Z799⟩,Z1556,(R (R Z2616 u49 49) u59 59),Z3575⟩⟩,⟨⟨⟨Z179,Z3863,Z179,Z179⟩,Z1012,Z1825,Z2786⟩,⟨⟨(R u106 Z481 106),Z3953,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1186,Z2050,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z704,(R (R Z4026 u90 90) u107 107),Z704,Z704⟩,(R Z1444 u90 90),(R u106 Z2372 106),Z3424⟩,⟨⟨(R u65 Z843 65),(R Z4116 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1581,Z2652,Z3620⟩⟩,⟨⟨⟨Z290,Z3895,Z290,Z290⟩,Z1058,Z1866,Z2805⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z3970,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1210,(R u106 (R u105 Z2150 105) 106),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4044,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1502,Z2437,Z3467⟩,⟨⟨Z882,(R Z4140 u107 107),Z882,Z882⟩,Z1603,Z2674,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,(R Z4145 u107 107),Z903,Z903⟩,(R Z1627 u28 28),Z2679⟩,⟨⟨(R Z298 u69 69),Z3900,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1073 u69 69),(R u37 Z1873 37),Z2811⟩,⟨⟨(R Z569 u28 28),Z3976,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1219,Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z759,Z4049,Z759,Z759⟩,Z1507,(R Z2460 u64 64),Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,Z4161,Z938,Z938⟩,(R Z1656 u128 128),Z2700⟩,⟨⟨(R u7 Z343 7),(R Z3923 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1123,(R u101 Z1934 101),Z2850⟩,⟨⟨Z597,Z3994,Z597,Z597⟩,Z1358,Z2243,Z3325⟩,⟨⟨Z779,Z4072,Z779,Z779⟩,Z1536,(R (R Z2588 u113 113) u122 122),Z3540⟩⟩,⟨⟨⟨Z155,Z3827,Z155,Z155⟩,(R Z991 u28 28),(R u106 Z1756 106),Z2766⟩,⟨⟨Z441,Z3940,Z441,Z441⟩,(R u71 Z1163 71),Z2011,(R Z2906 u128 128)⟩,⟨⟨Z675,Z4013,Z675,Z675⟩,Z1427,Z2332,Z3385⟩,⟨⟨Z804,Z4101,Z804,Z804⟩,Z1562,(R (R Z2641 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,Z1021,Z1840,Z2793⟩,⟨⟨Z497,Z3958,Z497,Z497⟩,Z1194,Z2055,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4031 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1472 u25 25) u61 61),Z2382,Z3433⟩,⟨⟨Z866,Z4121,Z866,Z866⟩,Z1586,Z2657,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z912 u90 90),Z4149,(R Z912 u90 90),(R Z912 u90 90)⟩,(R (R Z1631 u28 28) u64 64),Z2683⟩,⟨⟨(R u71 Z321 71),(R Z3904 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1089,(R u101 Z1892 101),Z2821⟩,⟨⟨Z573,Z3980,Z573,Z573⟩,Z1224,(R Z2195 u59 59),Z3257⟩,⟨⟨Z765,(R Z4057 u107 107),Z765,Z765⟩,Z1513,(R Z2482 u128 128),Z3509⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z945,Z4165,Z945,Z945⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z363 71),Z3927,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1127,(R u101 Z1939 101),Z2857⟩,⟨⟨Z605,Z3998,Z605,Z605⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2263 106),Z3333⟩,⟨⟨Z790,Z4076,Z790,Z790⟩,Z1546,(R (R Z2592 u113 113) u122 122),Z3564⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,(R Z996 u28 28),Z1787,Z2771⟩,⟨⟨Z452,Z3944,Z452,Z452⟩,(R u71 Z1171 71),Z2029,(R Z2910 u128 128)⟩,⟨⟨Z684,(R Z4017 u90 90),Z684,Z684⟩,Z1437,Z2345,Z3395⟩,⟨⟨Z809,Z4107,Z809,Z809⟩,Z1566,(R Z2645 u123 123),Z3613⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,Z1028,Z1845,Z2797⟩,⟨⟨Z509,(R Z3962 u90 90),Z509,Z509⟩,Z1198,Z2059,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z728,Z4035,Z728,Z728⟩,(R (R Z1495 u89 89) u125 125),Z2389,Z3439⟩,⟨⟨Z875,Z4125,Z875,Z875⟩,Z1591,Z2661,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3752,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,Z4153,Z919,Z919⟩,Z1635,Z2687⟩,⟨⟨(R u71 Z331 71),Z3910,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1102,(R u37 Z1906 37),Z2832⟩,⟨⟨Z577,Z3984,Z577,Z577⟩,Z1228,Z2229,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z771,Z4061,Z771,Z771⟩,Z1517,(R Z2486 u128 128),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R Z1734 u42 42),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z368 71),Z3932,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64)⟩,⟨⟨Z628,Z4002,Z628,Z628⟩,(R Z1388 u89 89),Z2267,Z3351⟩,⟨⟨Z796,Z4081,Z796,Z796⟩,Z1553,Z2604,Z3570⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,Z1003,(R Z1814 u97 97),Z2781⟩,⟨⟨(R Z465 u42 42),Z3949,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1182,Z2034,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z701,(R Z4022 u90 90),Z701,Z701⟩,(R Z1441 u90 90),(R u106 Z2368 106),Z3412⟩,⟨⟨(R u1 Z823 1),Z4111,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1572,Z2649,Z3617⟩⟩,⟨⟨⟨Z284,Z3884,Z284,Z284⟩,Z1051,Z1861,Z2801⟩,⟨⟨Z519,Z3966,Z519,Z519⟩,Z1202,(R u106 (R u105 Z2145 105) 106),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4040,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2430 u107 107) u109 109),Z3452⟩,⟨⟨Z879,Z4129,Z879,Z879⟩,Z1597,Z2665,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3757,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z4157,Z926,Z926⟩,Z1646,Z2691⟩,⟨⟨(R u7 Z337 7),Z3917,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1107,(R u37 Z1912 37),Z2839⟩,⟨⟨Z593,Z3989,Z593,Z593⟩,Z1305,Z2233,Z3319⟩,⟨⟨Z775,Z4067,Z775,Z775⟩,Z1529,(R Z2564 u49 49),Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3816,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u106 Z1752 106),Z2757⟩,⟨⟨(R u1 Z389 1),Z3936,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),(R Z2885 u64 64)⟩,⟨⟨Z653,(R Z4009 u107 107),Z653,Z653⟩,(R Z1392 u123 123),(R u37 Z2278 37),Z3359⟩,⟨⟨Z800,Z4093,Z800,Z800⟩,Z1557,(R (R Z2618 u49 49) u59 59),Z3577⟩⟩,⟨⟨⟨Z181,Z3864,Z181,Z181⟩,Z1017,Z1831,Z2788⟩,⟨⟨(R u106 Z484 106),Z3954,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1187,Z2051,Z3052⟩,⟨⟨(R u7 Z707 7),(R Z4027 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1446 u90 90),(R u106 Z2373 106),Z3425⟩,⟨⟨(R u65 Z849 65),(R Z4117 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1582,Z2653,Z3632⟩⟩,⟨⟨⟨Z293,Z3896,Z293,Z293⟩,Z1060,Z1867,Z2806⟩,⟨⟨Z546,(R Z3972 u107 107),Z546,Z546⟩,Z1212,(R u106 (R u105 Z2152 105) 106),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z748 71),Z4045,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1503,Z2444,Z3472⟩,⟨⟨Z891,(R Z4141 u107 107),Z891,Z891⟩,Z1604,Z2675,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,(R Z4146 u107 107),Z906,Z906⟩,(R (R Z1628 u28 28) u64 64),Z2680⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3901,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),(R u37 Z1885 37),Z2813⟩,⟨⟨(R Z570 u28 28),Z3977,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1220,(R (R Z2191 u41 41) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z761,Z4050,Z761,Z761⟩,Z1508,(R Z2461 u64 64),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,Z4162,Z940,Z940⟩,(R Z1657 u128 128),(R u37 Z2703 37)⟩,⟨⟨Z360,(R Z3924 u107 107),Z360,Z360⟩,Z1124,(R u101 Z1936 101),Z2853⟩,⟨⟨Z598,Z3995,Z598,Z598⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2260 106),Z3326⟩,⟨⟨Z785,Z4073,Z785,Z785⟩,Z1540,(R (R Z2589 u113 113) u122 122),Z3543⟩⟩,⟨⟨⟨Z156,Z3828,Z156,Z156⟩,(R Z992 u28 28),(R u106 Z1758 106),Z2767⟩,⟨⟨Z443,Z3941,Z443,Z443⟩,(R u71 Z1165 71),Z2022,(R Z2907 u128 128)⟩,⟨⟨Z678,Z4014,Z678,Z678⟩,Z1428,Z2333,Z3386⟩,⟨⟨Z805,Z4103,Z805,Z805⟩,Z1563,(R (R Z2642 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,Z1022,Z1842,Z2794⟩,⟨⟨Z499,Z3959,Z499,Z499⟩,Z1195,Z2056,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z722 7),(R Z4032 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1473 u25 25) u61 61),Z2383,Z3434⟩,⟨⟨Z868,Z4122,Z868,Z868⟩,Z1588,Z2658,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),Z4150,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R Z1632 u28 28) u64 64),Z2684⟩,⟨⟨(R u71 Z327 71),Z3905,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1097,(R u101 Z1896 101),Z2824⟩,⟨⟨Z574,(R Z3981 u90 90),Z574,Z574⟩,Z1225,(R (R Z2196 u41 41) u59 59),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z768,Z4058,Z768,Z768⟩,Z1514,Z2483,Z3510⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,⟨Z947,Z4166,Z947,Z947⟩,Z1712,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z365 71),Z3928,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1128,(R u101 Z1940 101),Z2858⟩,⟨⟨Z609,(R Z3999 u90 90),Z609,Z609⟩,Z1372,(R u106 Z2264 106),Z3335⟩,⟨⟨Z791,Z4077,Z791,Z791⟩,(R Z1547 u90 90),(R Z2593 u122 122),Z3566⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,Z997,Z1788,Z2772⟩,⟨⟨Z454,Z3945,Z454,Z454⟩,(R u71 Z1172 71),Z2030,(R Z2911 u128 128)⟩,⟨⟨Z690,(R Z4018 u90 90),Z690,Z690⟩,Z1438,(R Z2354 u42 42),Z3397⟩,⟨⟨Z811,Z4108,Z811,Z811⟩,Z1568,(R (R Z2646 u113 113) u123 123),Z3614⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,Z1030,Z1850,Z2798⟩,⟨⟨Z512,Z3963,Z512,Z512⟩,Z1199,Z2060,Z3158⟩,⟨⟨(R u71 Z733 71),Z4036,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1496 u89 89) u125 125),Z2392,Z3443⟩,⟨⟨Z876,Z4126,Z876,Z876⟩,Z1592,Z2662,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3753,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,Z4154,Z921,Z921⟩,Z1637,Z2688⟩,⟨⟨(R u71 Z332 71),Z3913,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1103,(R u37 Z1907 37),Z2833⟩,⟨⟨Z583,Z3985,Z583,Z583⟩,Z1231,Z2230,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z772,Z4062,Z772,Z772⟩,Z1518,(R Z2487 u128 128),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,(R Z1737 u42 42),Z2753⟩,⟨⟨(R u71 Z369 71),Z3933,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1971 7) 37),Z2882⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4003,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R (R Z1389 u89 89) u123 123),Z2268,Z3352⟩,⟨⟨Z797,(R Z4087 u107 107),Z797,Z797⟩,Z1554,Z2613,Z3572⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,Z1009,(R (R Z1817 u97 97) u107 107),Z2783⟩,⟨⟨Z477,Z3950,Z477,Z477⟩,Z1183,Z2048,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z702,(R Z4023 u90 90),Z702,Z702⟩,(R Z1442 u90 90),Z2369,Z3413⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4112,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1577,Z2650,Z3618⟩⟩,⟨⟨⟨Z285,Z3885,Z285,Z285⟩,Z1054,Z1863,Z2802⟩,⟨⟨Z525,Z3968,Z525,Z525⟩,Z1205,(R u106 (R u105 Z2147 105) 106),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4042 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1500,(R (R Z2434 u107 107) u109 109),Z3458⟩,⟨⟨Z880,Z4130,Z880,Z880⟩,Z1598,Z2666,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z928,Z4158,Z928,Z928⟩,Z1653,Z2693⟩,⟨⟨(R u7 Z339 7),Z3918,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u37 Z1913 37),Z2841⟩,⟨⟨Z594,(R Z3991 u107 107),Z594,Z594⟩,(R u58 Z1308 58),Z2240,Z3321⟩,⟨⟨Z776,Z4068,Z776,Z776⟩,Z1530,Z2579,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R u106 Z1753 106),Z2760⟩,⟨⟨(R u1 Z398 1),Z3937,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1151,(R u101 (R u71 Z1997 71) 101),Z2886⟩,⟨⟨Z657,Z4010,Z657,Z657⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2291 37),Z3372⟩,⟨⟨Z801,Z4095,Z801,Z801⟩,Z1558,(R Z2619 u59 59),Z3578⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,Z1018,Z1836,Z2790⟩,⟨⟨(R (R Z487 u73 73) u90 90),Z3955,(R (R Z487 u73 73) u90 90),(R (R Z487 u73 73) u90 90)⟩,Z1189,Z2052,(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨(R u7 Z710 7),(R Z4028 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,(R u106 Z2374 106),Z3427⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4118,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1583,Z2654,Z3635⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3897,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1067,Z1868,Z2807⟩,⟨⟨Z547,Z3973,Z547,Z547⟩,Z1213,(R u106 Z2154 106),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4046,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1504,(R Z2456 u64 64),Z3477⟩,⟨⟨Z894,(R Z4142 u107 107),Z894,Z894⟩,Z1606,Z2676,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z4147,Z909,Z909⟩,(R (R Z1629 u28 28) u64 64),Z2681⟩,⟨⟨(R u71 Z319 71),Z3902,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨(R Z571 u28 28),Z3978,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1221,(R (R Z2193 u41 41) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z762,Z4053,Z762,Z762⟩,Z1511,Z2468,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z4163,Z943,Z943⟩,(R Z1658 u128 128),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z361 71),Z3925,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1125,(R u101 Z1937 101),Z2855⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2261 106),Z3327⟩,⟨⟨Z787,Z4074,Z787,Z787⟩,Z1541,(R Z2590 u113 113),Z3545⟩⟩,⟨⟨⟨Z157,Z3829,Z157,Z157⟩,(R Z994 u28 28),Z1765,Z2768⟩,⟨⟨Z446,(R Z3942 u90 90),Z446,Z446⟩,(R u71 Z1167 71),Z2025,Z2908⟩,⟨⟨Z679,Z4015,Z679,Z679⟩,Z1429,Z2343,Z3388⟩,⟨⟨Z806,Z4104,Z806,Z806⟩,Z1564,(R Z2643 u113 113),Z3596⟩⟩,⟨⟨⟨Z190,Z3878,Z190,Z190⟩,Z1023,Z1843,Z2795⟩,⟨⟨Z500,Z3960,Z500,Z500⟩,Z1196,Z2057,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z723 7),(R Z4033 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1475,Z2385,Z3436⟩,⟨⟨Z869,Z4123,Z869,Z869⟩,Z1589,Z2659,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z916 u90 90),Z4151,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1633,Z2685⟩,⟨⟨(R u71 Z328 71),Z3906,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1098,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2829⟩,⟨⟨Z575,Z3982,Z575,Z575⟩,Z1226,Z2223,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z769,Z4059,Z769,Z769⟩,Z1515,(R Z2484 u128 128),Z3512⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨Z948,Z4167,Z948,Z948⟩,Z1724,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z3930,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),Z1957,Z2859⟩,⟨⟨Z612,Z4000,Z612,Z612⟩,Z1373,(R u106 Z2265 106),Z3339⟩,⟨⟨Z794,Z4078,Z794,Z794⟩,(R Z1548 u90 90),Z2594,Z3568⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,Z998,Z1791,Z2778⟩,⟨⟨Z457,Z3946,Z457,Z457⟩,(R u71 Z1174 71),Z2031,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z699,(R Z4019 u90 90),Z699,Z699⟩,Z1439,(R u106 Z2366 106),Z3401⟩,⟨⟨(R u1 Z814 1),Z4109,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1569,Z2647,Z3615⟩⟩,⟨⟨⟨Z267,Z3882,Z267,Z267⟩,Z1032,Z1856,Z2799⟩,⟨⟨Z514,Z3964,Z514,Z514⟩,Z1200,Z2061,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4038,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1497 u125 125),Z2408,Z3445⟩,⟨⟨Z877,Z4127,Z877,Z877⟩,Z1594,Z2663,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z922,Z4155,Z922,Z922⟩,Z1643,Z2689⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3915,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1104,(R u37 Z1908 37),Z2834⟩,⟨⟨Z584,Z3987,Z584,Z584⟩,Z1232,Z2231,Z3317⟩,⟨⟨Z773,Z4063,Z773,Z773⟩,Z1519,Z2541,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,(R u106 Z1749 106),Z2754⟩,⟨⟨(R u71 Z370 71),Z3934,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1973 7) 37),(R Z2883 u64 64)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4005,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R (R Z1390 u89 89) u123 123),Z2269,Z3353⟩,⟨⟨Z798,Z4089,Z798,Z798⟩,Z1555,(R (R Z2615 u49 49) u59 59),Z3574⟩⟩,⟨⟨⟨Z178,Z3862,Z178,Z178⟩,Z1010,Z1818,Z2784⟩,⟨⟨(R u106 Z479 106),(R Z3952 u107 107),(R u106 Z479 106),(R u106 Z479 106)⟩,Z1184,Z2049,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z703,(R Z4024 u90 90),Z703,Z703⟩,(R Z1443 u90 90),Z2371,Z3415⟩,⟨⟨(R u65 Z840 65),Z4113,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1580,Z2651,Z3619⟩⟩,⟨⟨⟨Z287,Z3886,Z287,Z287⟩,Z1056,Z1865,Z2803⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z3969,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1209,(R u106 (R u105 Z2148 105) 106),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4043,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1501,Z2435,Z3463⟩,⟨⟨Z881,Z4131,Z881,Z881⟩,Z1600,Z2667,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4159,Z932,Z932⟩,(R Z1654 u128 128),Z2694⟩,⟨⟨(R u7 Z341 7),Z3919,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1120,(R u101 Z1932 101),Z2843⟩,⟨⟨Z595,Z3992,Z595,Z595⟩,(R (R Z1309 u25 25) u28 28),Z2241,Z3322⟩,⟨⟨Z777,Z4069,Z777,Z777⟩,Z1534,Z2580,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z971,Z1754,Z2764⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3938,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u71 Z1158 71),(R u101 (R u71 Z1999 71) 101),Z2892⟩,⟨⟨Z664,Z4011,Z664,Z664⟩,Z1425,(R (R Z2299 u41 41) u61 61),Z3382⟩,⟨⟨Z802,Z4097,Z802,Z802⟩,Z1559,Z2626,Z3579⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z1019,Z1837,Z2791⟩,⟨⟨Z493,Z3956,Z493,Z493⟩,Z1191,Z2053,Z3098⟩,⟨⟨(R u7 Z713 7),(R Z4029 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1469 u25 25) u61 61),Z2375,Z3428⟩,⟨⟨Z864,Z4119,Z864,Z864⟩,Z1584,Z2655,Z3641⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3898,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1070 u69 69),Z1869,Z2808⟩,⟨⟨Z548,Z3974,Z548,Z548⟩,Z1215,(R u106 Z2161 106),Z3211⟩,⟨⟨(R u71 Z751 71),Z4047,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1505,(R Z2458 u64 64),Z3500⟩,⟨⟨Z897,(R Z4143 u107 107),Z897,Z897⟩,Z1608,Z2677,Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
