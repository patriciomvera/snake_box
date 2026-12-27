import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2202838 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7010591510958326464662) (lf 3195197) (lf 9518817198302440767492)) (node (lf 46732801122323) (lf 1630279) (lf 14227767303) (lf 46732801122323)) (node (lf 12819112095) (lf 6376087579) (lf 12214255660) (lf 12819112095)) (node (lf 57727112241189) (lf 8121147495) (lf 1032256) (lf 57727112241189))) (node (node (lf 11074117765) (lf 35738222026805) (lf 3277139) (lf 11074117765)) (node (lf 117110136316053) (lf 778319) (lf 102264782405656) (lf 117110136316053)) (node (lf 88521357631641) (lf 15504007331) (lf 12080119860) (lf 88521357631641)) (node (lf 3288719399) (lf 14093884496544902398014) (lf 13422559304) (lf 3288719399))) (node (node (lf 110511187370117) (lf 69823350956087) (lf 3482023) (lf 110511187370117)) (node (lf 118209782161559) (lf 12544200348022960848916) (lf 100066027552796) (lf 118209782161559)) (node (lf 29140078338083) (lf 1108012517094375590) (lf 109963377180726) (lf 29140078338083)) (node (lf 3959873587) (lf 3162383) (lf 1695870) (lf 3959873587))) (node (node (lf 927837191354318982) (lf 565315) (lf 3506559) (lf 927837191354318982)) (node (lf 10404369013426501148690) (lf 8120885333) (lf 98967321215016) (lf 10404369013426501148690)) (node (lf 30239321546787) (lf 974947) (lf 117660227125306) (lf 30239321546787)) (node (lf 1387137825643986964) (lf 3522857) (lf 15435874404) (lf 1387137825643986964)))) (node (node (node (lf 1204359) (lf 9076653869361651826838) (lf 3408193) (lf 1204359)) (node (lf 46732801122309) (lf 8486466157489704943750) (lf 786439) (lf 46732801122309)) (node (lf 12819095703) (lf 53332555702301) (lf 1597484) (lf 12819095703)) (node (lf 10920940892388331929608) (lf 8523800663) (lf 14362894422) (lf 10920940892388331929608))) (node (node (lf 73735) (lf 33539064504349) (lf 3318163) (lf 73735)) (node (lf 7822230220957683957892) (lf 1728595) (lf 10201194520) (lf 7822230220957683957892)) (node (lf 2617548835) (lf 13134550210374361710628) (lf 13893009460) (lf 2617548835)) (node (lf 12819226795) (lf 3195139) (lf 14227767375) (lf 12819226795))) (node (node (lf 110512261243017) (lf 69823216705583) (lf 3375481) (lf 110512261243017)) (node (lf 7895918115861830975622) (lf 117112082825364) (lf 13087506460) (lf 7895918115861830975622)) (node (lf 29139809902597) (lf 57731273498697) (lf 12214599734) (lf 29139809902597)) (node (lf 12550840499) (lf 3326223) (lf 126458065109076) (lf 12550840499))) (node (node (lf 10805715085) (lf 1614019) (lf 10470088732) (lf 10805715085)) (node (lf 1286173) (lf 8120885321) (lf 13087604776) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 811059) (lf 12483231802) (lf 88859811084653856798556166)) (node (lf 828761849185206420) (lf 3391797) (lf 15436071014) (lf 828761849185206420)))) (node (node (node (lf 1597603) (lf 101717107875993) (lf 3342661) (lf 1597603)) (node (lf 117108257235091) (lf 110514207752328) (lf 1106040) (lf 117108257235091)) (node (lf 35736342749213) (lf 69825364451415) (lf 14362001452) (lf 35736342749213)) (node (lf 828755251310133384) (lf 16577781975) (lf 983107) (lf 828755251310133384))) (node (node (lf 1122439) (lf 33538661785629) (lf 3457381) (lf 1122439)) (node (lf 47832447000599) (lf 14430150867) (lf 10201333784) (lf 47832447000599)) (node (lf 11476967587) (lf 61029942616103) (lf 12080414772) (lf 11476967587)) (node (lf 35737416605737) (lf 3293443) (lf 1695840) (lf 35737416605737))) (node (node (lf 9664831620) (lf 105015911309471) (lf 3473785) (lf 9664831620)) (node (lf 101715094462613) (lf 103367511432038389123694614) (lf 116558702215196) (lf 101715094462613)) (node (lf 55528894341157) (lf 66527500738601) (lf 12214845494) (lf 55528894341157)) (node (lf 12282388643) (lf 3195163) (lf 14362116182) (lf 12282388643))) (node (node (lf 1812111379) (lf 1613893) (lf 12080701492) (lf 1812111379)) (node (lf 85837127663781805736280076) (lf 6510256153) (lf 116559507521576) (lf 85837127663781805736280076)) (node (lf 127005875314855) (lf 2023635) (lf 647232) (lf 127005875314855)) (node (lf 11437260579116744491030) (lf 3522869) (lf 11437260579116744491030) (lf 11437260579116744491030)))) (node (node (node (lf 2483101701) (lf 94905178124557991190806554) (lf 3195211) (lf 2483101701)) (node (lf 99516339658901) (lf 1794243) (lf 92369177608216) (lf 99516339658901)) (node (lf 53330676293661) (lf 6510321697) (lf 983084) (lf 53330676293661)) (node (lf 11678343330) (lf 8523833451) (lf 13422420040) (lf 11678343330))) (node (node (lf 1122313) (lf 35738356244511) (lf 3457383) (lf 1122313)) (node (lf 100615582834835) (lf 14430134419) (lf 10201579544) (lf 100615582834835)) (node (lf 15235113123) (lf 127008828350631) (lf 102266795671606) (lf 15235113123)) (node (lf 3691421747) (lf 3482023) (lf 15436734566) (lf 3691421747))) (node (node (lf 1433745) (lf 1441187619047702560) (lf 3416479) (lf 1433745)) (node (lf 828746454143238280) (lf 1108007568553951382) (lf 126454307012636) (lf 828746454143238280)) (node (lf 99517145063557) (lf 69826438324327) (lf 109963645616186) (lf 99517145063557)) (node (lf 1482805) (lf 3178785) (lf 819296) (lf 1482805))) (node (node (lf 14161207443) (lf 97926681115941660810297348) (lf 12483354682) (lf 14161207443)) (node (lf 2214846491) (lf 6510157849) (lf 126455112319016) (lf 2214846491)) (node (lf 127005875364007) (lf 1728691) (lf 786496) (lf 127005875364007)) (node (lf 105015777091735) (lf 3473719) (lf 105015777091735) (lf 105015777091735))))) (node (node (node (node (lf 1106053) (lf 9076653869361651925158) (lf 3277119) (lf 1106053)) (node (lf 29139004497941) (lf 98530627489893313900199942) (lf 14228185172) (lf 29139004497941)) (node (lf 10671579287) (lf 14967070931) (lf 12482723884) (lf 10671579287)) (node (lf 10920688686960707141640) (lf 8121147479) (lf 14227767363) (lf 10920688686960707141640))) (node (node (lf 11074183301) (lf 35738222026797) (lf 3490133) (lf 11074183301)) (node (lf 117110136348821) (lf 909391) (lf 10201071640) (lf 117110136348821)) (node (lf 88521223381137) (lf 126459072495778) (lf 13087703092) (lf 88521223381137)) (node (lf 7449468971) (lf 14093884496544365527102) (lf 13422592072) (lf 7449468971))) (node (node (lf 92919001391241) (lf 69823350956079) (lf 3359091) (lf 92919001391241)) (node (lf 118209782145171) (lf 14295908548) (lf 102265050841116) (lf 118209782145171)) (node (lf 55528894275619) (lf 135255433986214) (lf 12214460470) (lf 55528894275619)) (node (lf 3691405347) (lf 3211535) (lf 117661971955796) (lf 3691405347))) (node (node (lf 1187857) (lf 581699) (lf 3539327) (lf 1187857)) (node (lf 102815008792731) (lf 6510272585) (lf 100066832859176) (lf 102815008792731)) (node (lf 30239724216359) (lf 974899) (lf 12483035194) (lf 30239724216359)) (node (lf 1387141674136010772) (lf 3309867) (lf 983140) (lf 1387141674136010772)))) (node (node (node (lf 1335431) (lf 9076653868811560468630) (lf 3440961) (lf 1335431)) (node (lf 83418980732527781374738436) (lf 1646665) (lf 1106016) (lf 83418980732527781374738436)) (node (lf 14966579351) (lf 1826911) (lf 647212) (lf 14966579351)) (node (lf 10920940892388331913224) (lf 8523800631) (lf 786499) (lf 10920940892388331913224))) (node (node (lf 188423) (lf 35738221977645) (lf 3514795) (lf 188423)) (node (lf 1237015) (lf 5839167571) (lf 13892780056) (lf 1237015)) (node (lf 2885984291) (lf 1603336999258325028) (lf 116560312827956) (lf 2885984291)) (node (lf 12819226791) (lf 3227907) (lf 14228774996) (lf 12819226791))) (node (node (lf 7379454313395251101828) (lf 69823216705567) (lf 3408249) (lf 7379454313395251101828)) (node (lf 7896026205551422750854) (lf 14295793812) (lf 109961632350236) (lf 7896026205551422750854)) (node (lf 55528894308389) (lf 57731273498665) (lf 12214632502) (lf 55528894308389)) (node (lf 12148170915) (lf 3178773) (lf 14228062292) (lf 12148170915))) (node (node (lf 10805715081) (lf 1630403) (lf 11275395112) (lf 10805715081)) (node (lf 18143888236565) (lf 8120885273) (lf 109962437656616) (lf 18143888236565)) (node (lf 100616656707747) (lf 679987) (lf 12483280954) (lf 100616656707747)) (node (lf 99517749035156) (lf 3424565) (lf 1032312) (lf 99517749035156)))) (node (node (node (lf 873787397950718084) (lf 101716973658265) (lf 3211591) (lf 873787397950718084)) (node (lf 117108525670547) (lf 13490503816) (lf 1032199) (lf 117108525670547)) (node (lf 53330676293663) (lf 122610177917086) (lf 786476) (lf 53330676293663)) (node (lf 101166412513416) (lf 16577781943) (lf 1597560) (lf 101166412513416))) (node (node (lf 1237127) (lf 11658617006051033448476) (lf 3359079) (lf 1237127)) (node (lf 47832446984211) (lf 14698586323) (lf 10201366552) (lf 47832446984211)) (node (lf 15235063971) (lf 108203214782563847118798918) (lf 126455917625396) (lf 15235063971)) (node (lf 35737416605713) (lf 3326211) (lf 819279) (lf 35737416605713))) (node (node (lf 9961593105864873607174) (lf 105015844126878) (lf 3539321) (lf 9961593105864873607174)) (node (lf 101715094462601) (lf 118211661586583) (lf 117658213859356) (lf 101715094462601)) (node (lf 55528357404677) (lf 57731139051561) (lf 12482773050) (lf 55528357404677)) (node (lf 12282388627) (lf 3244315) (lf 126458199326806) (lf 12282388627))) (node (node (lf 1812127763) (lf 55531042054213) (lf 12214255623) (lf 1812127763)) (node (lf 87971467575444) (lf 8120868937) (lf 117659019165736) (lf 87971467575444)) (node (lf 100617059360931) (lf 2023603) (lf 1695808) (lf 100617059360931)) (node (lf 11437512784544503578662) (lf 3359031) (lf 11437512784544503578662) (lf 11437512784544503578662)))) (node (node (node (lf 2483200005) (lf 104466155454634) (lf 3244363) (lf 2483200005)) (node (lf 117108525703317) (lf 14631420098) (lf 10200907800) (lf 117108525703317)) (node (lf 53330676293657) (lf 6510223393) (lf 1032236) (lf 53330676293657)) (node (lf 26941055082509) (lf 8523833435) (lf 13893173320) (lf 26941055082509))) (node (node (lf 40134926082057) (lf 69823350956091) (lf 3539303) (lf 40134926082057)) (node (lf 118207768879251) (lf 1744981) (lf 92369446043676) (lf 118207768879251)) (node (lf 8338730055520019054755) (lf 135255434215622) (lf 12214337590) (lf 8338730055520019054755)) (node (lf 3959857203) (lf 3514795) (lf 983119) (lf 3959857203))) (node (node (lf 1302663) (lf 11806208975238779502624) (lf 3359103) (lf 1302663)) (node (lf 828750302635278472) (lf 1108003719927611542) (lf 10469965852) (lf 828750302635278472)) (node (lf 92370051022980) (lf 69826438291503) (lf 12482895930) (lf 92370051022980)) (node (lf 33538661720085) (lf 3227943) (lf 15435874400) (lf 33538661720085))) (node (node (lf 7748434236364146507923) (lf 117111478853765) (lf 1105984) (lf 7748434236364146507923)) (node (lf 2214846487) (lf 8120967193) (lf 11275272232) (lf 2214846487)) (node (lf 8486285992611741450374) (lf 135255098540210) (lf 819264) (lf 8486285992611741450374)) (node (lf 101717107859607) (lf 3522871) (lf 101717107859607) (lf 101717107859607))))) (node (node (node (node (lf 1335429) (lf 9076653869361651925142) (lf 3350935) (lf 1335429)) (node (lf 29139004465157) (lf 127008023060679) (lf 14362001415) (lf 29139004465157)) (node (lf 12819095707) (lf 14967070875) (lf 524332) (lf 12819095707)) (node (lf 10920940892388331929636) (lf 8121147447) (lf 14228676692) (lf 10920940892388331929636))) (node (node (lf 13221666949) (lf 35738222026781) (lf 3359063) (lf 13221666949)) (node (lf 117110136283269) (lf 1695943) (lf 13087473688) (lf 117110136283269)) (node (lf 88521290514576) (lf 1603338648727339076) (lf 109963242962996) (lf 88521290514576)) (node (lf 7449468967) (lf 14093884494345342271550) (lf 13422755912) (lf 7449468967))) (node (node (lf 110511187435657) (lf 69823350956063) (lf 3424627) (lf 110511187435657)) (node (lf 118209782210711) (lf 14295908500) (lf 10469507100) (lf 118209782210711)) (node (lf 29140078370853) (lf 1108012517094375590) (lf 116560447045686) (lf 29140078370853)) (node (lf 3691405331) (lf 3244303) (lf 14227865684) (lf 3691405331))) (node (node (lf 2214731785) (lf 680003) (lf 10201653272) (lf 2214731785)) (node (lf 120409073885339) (lf 8120967255) (lf 102265856147496) (lf 120409073885339)) (node (lf 56628003282983) (lf 1007715) (lf 12483067962) (lf 56628003282983)) (node (lf 101167217918116) (lf 3391789) (lf 1032292) (lf 101167217918116)))) (node (node (node (lf 1335443) (lf 101717107974313) (lf 3522881) (lf 1335443)) (node (lf 86321931657363) (lf 13490503876) (lf 15435874311) (lf 86321931657363)) (node (lf 14966841503) (lf 69825498701911) (lf 1695788) (lf 14966841503)) (node (lf 101166412513444) (lf 7986798647) (lf 1597536) (lf 101166412513444))) (node (node (lf 319495) (lf 35738221977629) (lf 3375461) (lf 319495)) (node (lf 30238247673875) (lf 5704933395) (lf 116558433779736) (lf 30238247673875)) (node (lf 2886000675) (lf 1603338648727093284) (lf 117659824472116) (lf 2886000675)) (node (lf 35737416622125) (lf 3252619) (lf 14362001487) (lf 35737416622125))) (node (node (lf 24740957921293) (lf 96114251522628260181950494) (lf 3424633) (lf 24740957921293)) (node (lf 1253401) (lf 1761367) (lf 10469629980) (lf 1253401)) (node (lf 55528088969221) (lf 66527500754985) (lf 126456051843126) (lf 55528088969221)) (node (lf 12148170899) (lf 3211543) (lf 14228111444) (lf 12148170899))) (node (node (lf 87970662154376) (lf 1728707) (lf 360455) (lf 87970662154376)) (node (lf 85835946946058649289785356) (lf 6510256201) (lf 11274936360) (lf 85835946946058649289785356)) (node (lf 127004935774371) (lf 13651140118577370775602) (lf 1597504) (lf 127004935774371)) (node (lf 101167217803412) (lf 3473717) (lf 101167217803412) (lf 101167217803412)))) (node (node (node (lf 1089541) (lf 94905178124558541550665770) (lf 3227975) (lf 1089541)) (node (lf 117110136283283) (lf 13490487432) (lf 1106046) (lf 117110136283283)) (node (lf 35736342732825) (lf 122609909481630) (lf 819244) (lf 35736342732825)) (node (lf 101166412497032) (lf 16577650871) (lf 1032259) (lf 101166412497032))) (node (node (lf 1368199) (lf 1564735) (lf 3408231) (lf 1368199)) (node (lf 47832447049751) (lf 14295916691) (lf 126454038577176) (lf 47832447049751)) (node (lf 11476983971) (lf 108203214782563847118798886) (lf 12080578612) (lf 11476983971)) (node (lf 35737416572945) (lf 3350935) (lf 1695844) (lf 35737416572945))) (node (node (lf 1187975) (lf 35738356162593) (lf 3187075) (lf 1187975)) (node (lf 720660063086346376) (lf 1108007568553951430) (lf 10469769244) (lf 720660063086346376)) (node (lf 55528894275589) (lf 66527500509225) (lf 12482797626) (lf 55528894275589)) (node (lf 12550824099) (lf 3277083) (lf 14362280022) (lf 12550824099))) (node (node (lf 10134659219) (lf 55531042086981) (lf 12214919222) (lf 10134659219)) (node (lf 86321998758028) (lf 8120868889) (lf 11275075624) (lf 86321998758028)) (node (lf 127005338427555) (lf 1859795) (lf 14227767360) (lf 127005338427555)) (node (lf 11437512784544503578646) (lf 3408183) (lf 11437512784544503578646) (lf 11437512784544503578646)))) (node (node (node (lf 11074084997) (lf 104466155454618) (lf 3342667) (lf 11074084997)) (node (lf 99516071190661) (lf 12249052440094493409292) (lf 98966247473176) (lf 99516071190661)) (node (lf 53330676293649) (lf 1859683) (lf 100067638165556) (lf 53330676293649)) (node (lf 11068316686594672459788) (lf 8523833403) (lf 116561655005256) (lf 11068316686594672459788))) (node (node (lf 84122371432581) (lf 35738356211759) (lf 3285391) (lf 84122371432581)) (node (lf 100615985504407) (lf 5704933445) (lf 10469343260) (lf 100615985504407)) (node (lf 1351717) (lf 135255434215590) (lf 12214362166) (lf 1351717)) (node (lf 3557187619) (lf 3547567) (lf 1695864) (lf 3557187619))) (node (node (lf 1433735) (lf 1441187619047604256) (lf 3383707) (lf 1433735)) (node (lf 828750302635262088) (lf 1108007568553853078) (lf 10470015004) (lf 828750302635262088)) (node (lf 98967120789636) (lf 13503516619794991923246) (lf 13893058618) (lf 98967120789636)) (node (lf 1387141674136125476) (lf 3326247) (lf 983136) (lf 1387141674136125476))) (node (node (lf 1220629) (lf 109964384813188) (lf 1597575) (lf 1220629)) (node (lf 6375596055) (lf 8120770585) (lf 11275321384) (lf 6375596055)) (node (lf 1384489) (lf 2023543) (lf 15435874368) (lf 1384489)) (node (lf 105015642841255) (lf 3359035) (lf 105015642841255) (lf 105015642841255))))) (node (node (node (node (lf 1597573) (lf 9076626847213796245654) (lf 3375425) (lf 1597573)) (node (lf 46732801187861) (lf 8486430125394151096454) (lf 14362402902) (lf 46732801187861)) (node (lf 14966579355) (lf 122060489244826) (lf 548908) (lf 14966579355)) (node (lf 89464347790445215167578120) (lf 8523800679) (lf 14362001475) (lf 89464347790445215167578120))) (node (node (lf 13221798021) (lf 33539064504365) (lf 3490135) (lf 13221798021)) (node (lf 6641530511650192507012) (lf 1827023) (lf 109961363914776) (lf 6641530511650192507012)) (node (lf 1335331) (lf 1603338648727339044) (lf 12080242740) (lf 1335331)) (node (lf 11745452199) (lf 3162371) (lf 13422805064) (lf 11745452199))) (node (node (lf 110512261177481) (lf 69823216705591) (lf 3252619) (lf 110512261177481)) (node (lf 6715326495144419672198) (lf 117112082825364) (lf 10469531676) (lf 6715326495144419672198)) (node (lf 55528357437477) (lf 66527500755045) (lf 117659958689846) (lf 55528357437477)) (node (lf 12282405043) (lf 3260687) (lf 14227898452) (lf 12282405043))) (node (node (lf 3288604689) (lf 811075) (lf 10469212167) (lf 3288604689)) (node (lf 981871590655615122) (lf 6510272537) (lf 11274813480) (lf 981871590655615122)) (node (lf 56628540153895) (lf 1007667) (lf 126456320278586) (lf 56628540153895)) (node (lf 101167217918100) (lf 3375413) (lf 15436021862) (lf 101167217918100)))) (node (node (node (lf 1597587) (lf 101717107974297) (lf 3547567) (lf 1597587)) (node (lf 99516071190675) (lf 110514207752328) (lf 983047) (lf 99516071190675)) (node (lf 1318945) (lf 69825498701855) (lf 14227767340) (lf 1318945)) (node (lf 92919873962120) (lf 7986667575) (lf 15435874371) (lf 92919873962120))) (node (node (lf 581639) (lf 35738221912093) (lf 3391845) (lf 581639)) (node (lf 30238650343447) (lf 102157552558725185994768402) (lf 117657945423896) (lf 30238650343447)) (node (lf 11208532131) (lf 1892455) (lf 12080382004) (lf 11208532131)) (node (lf 35737416622121) (lf 3260675) (lf 786511) (lf 35737416622121))) (node (node (lf 42333143965709) (lf 105015911309487) (lf 3449251) (lf 42333143965709)) (node (lf 84122774184073) (lf 52232641372183) (lf 13892812828) (lf 84122774184073)) (node (lf 29140078338053) (lf 66527500738633) (lf 12214796342) (lf 29140078338053)) (node (lf 12550856883) (lf 3277079) (lf 14362083414) (lf 12550856883))) (node (node (lf 1543675923) (lf 1859779) (lf 1105964) (lf 1543675923)) (node (lf 85837127663781805736280084) (lf 8120967253) (lf 13892911144) (lf 85837127663781805736280084)) (node (lf 100617059377319) (lf 2023651) (lf 13422362688) (lf 100617059377319)) (node (lf 1499191) (lf 3506485) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1409359877) (lf 94905178124558541550665754) (lf 3342663) (lf 1409359877)) (node (lf 86321931657349) (lf 12175328519692063703106) (lf 85772107743256) (lf 86321931657349)) (node (lf 35736342732817) (lf 6510338081) (lf 15435874348) (lf 35736342732817)) (node (lf 10994736874783114616866) (lf 206716307161192) (lf 1597566) (lf 10994736874783114616866))) (node (node (lf 1630343) (lf 35738356244527) (lf 3424615) (lf 1630343)) (node (lf 84023517438318590189256710) (lf 14698602707) (lf 10201530392) (lf 84023517438318590189256710)) (node (lf 15235080355) (lf 108203214755541699262988326) (lf 12080627764) (lf 15235080355)) (node (lf 1466419) (lf 3449251) (lf 15435874383) (lf 1466419))) (node (node (lf 1302673) (lf 1441187619047702576) (lf 3219847) (lf 1302673)) (node (lf 828750302635278484) (lf 999917328870719638) (lf 10469802012) (lf 828750302635278484)) (node (lf 99517145063587) (lf 7449960491) (lf 13087752250) (lf 99517145063587)) (node (lf 12550824083) (lf 3391773) (lf 14362329174) (lf 12550824083))) (node (node (lf 10403111059) (lf 55531042021381) (lf 12482723847) (lf 10403111059)) (node (lf 87971467526284) (lf 8120967241) (lf 11275108392) (lf 87971467526284)) (node (lf 127005875298467) (lf 1859763) (lf 14362001472) (lf 127005875298467)) (node (lf 11437512784544503480342) (lf 3424567) (lf 11437512784544503480342) (lf 11437512784544503480342)))) (node (node (node (lf 13221568645) (lf 102816283967642) (lf 3457357) (lf 13221568645)) (node (lf 117108257235077) (lf 647239) (lf 100065759117336) (lf 117108257235077)) (node (lf 87046200935750735069642768) (lf 6913040483) (lf 102266661453876) (lf 87046200935750735069642768)) (node (lf 3288719403) (lf 14093884496544902529086) (lf 117661166649416) (lf 3288719403))) (node (node (lf 92919001325701) (lf 35738356211743) (lf 3342703) (lf 92919001325701)) (node (lf 118208171548823) (lf 6241820693) (lf 98966515908636) (lf 118208171548823)) (node (lf 29139809902627) (lf 127008761233574) (lf 13087719478) (lf 29139809902627)) (node (lf 3557187603) (lf 3383707) (lf 1032271) (lf 3557187603))) (node (node (lf 1433759) (lf 1441187618913386528) (lf 3441023) (lf 1433759)) (node (lf 10404368998033204142098) (lf 6510272597) (lf 11274649640) (lf 10404368998033204142098)) (node (lf 1368103) (lf 1007735) (lf 116560715481146) (lf 1368103)) (node (lf 1387141674136125460) (lf 3424553) (lf 1032288) (lf 1387141674136125460))) (node (node (lf 29139004465171) (lf 116561454579844) (lf 1695879) (lf 29139004465171)) (node (lf 10805829783) (lf 1794139) (lf 12080021548) (lf 10805829783)) (node (lf 26940786663461) (lf 8523817079) (lf 983104) (lf 26940786663461)) (node (lf 135801968320663) (lf 3522875) (lf 135801968320663) (lf 135801968320663))))))
set_option maxRecDepth 524288 in
private def p2202838 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12ac25e8223098512ae112822f0a05129e1c581f2820717641a884f480ef040c03b80ca894b162c2d784890bfd121e2d882fb0955120e2cd82f70b6111fe22082eb084d11f617d85de88eb004c17d844088e317c42e782eb096111be0dc844703be0fa41fa446b8bbe0bf617285d685d30ba430884a685d30ba417e84ae88d311a425882fd0b4111a617d82f7094d075e0eb81d5053101b6022806c88af06f40df83ac85930de4164444f8976052c26b4447837207d21a1c1b903e50cfe19f836f0685004e245801288831194220443d892210f221cc475087110ae23d842a885311c4214444589061612213c487084d10862348420883f125420f441588d61052202c46f08090a6e23f829a84d700dc1354289854a0a22143c2a5050d00be14f8263005d0a6e23e829a8023004414d4007800e0a6a007c00f0535004e2c6801288831294009443d8b26004a21cc53f002510ae2b680128853148c00944278b12004a210c4c90025107e2cb8012882b13a400944058a12004a14cc299002509ae135801284db09b4009426984d2004a137c26f00250ece20283b287bb10141ee4001885200021d7c43d075d0f6e22383da881f111c20a43a988ae0ea2200c45708010f8620783e086db113c1b643c58856109a14ec44105390ec6220843886db11141b6428388420a0a14ec41f0539014e1e2805280030ec400043af875e00021d9c3b3000102f610880bc8c6318d431843a387220e8a2d5c3810b5517be1a383a486bb073c32942af838219820b4c02d02d10a0e13282ae84f30a8c1ae426184c209e2017c02f050502de01580b6809700c402540cb8066032a063c033018d05ee01a817a86271a642f742a7854e0c4a13ec26904f90c8e1378322862b0a9c18a428984d60a22143c26b050d041e15381068c3300cc30c46a787220a1419d445d879e0f1e1e3805287530ea400043ff881e0ffa1fec45d07f91a961b48326877f0c2c1df41e186d20782221c45d08850eae06f800107560f4a22ac61b089103161ca80c504090f6624c814b09650f061a3857a85bb0b7402942f385e60bbc2d042dd878211541ec42d785ae0dc416e46a387220a1416e46a1807203521e3c43d078d0b3e16783368d130dfc344469f85de0bd4258469d827a063a34dc14b0a291a6617782e10b9d15ae2b1856b061a158213fc26904fd193614282d4817b081410180bd0c9919f61bf867c8d2f05440a284f68c1301243044047808e064a34ac2db05ba0adc189441d8b0208ac28d4297883a0a5a349c60304b11a460af820a8d1f06ec11081de8c77081c10281ab0c751a1613986848d1b02c41c781f487870f0c029468b8142079a1efc44f07bd1a1e11286868d130e142a8441b88360a5a343c11504b11a1618f83248d07030416d468182be061233fc0c1040919f61c085e88cf7030410882048cf3030432246778446095a339c3510bc919c611381bb0c15184e06082068bef0e340b381f2884b0d9c1b18612880719b41e5c5f703b90e9e22e8424849b014c12683c7087a100a045c00101160e9c22a83ca8cdf0acc164466d89aa19b433884cb05de0bec17284d1092e134c339866e8ceb027c16346738562132423482850722191405d829100260c841a0816d0ce50a46020827b052119ce26b8351097519c6336834f09ad19be26c834709ad19b61cb837f09b9133e26784c9053519ae17d84968cd306ec11081dc874b0c7c19343a3850a19141ba8340820f041c182831286bf0e941af83a28ccf0e7410a466586c60d9c1d046638a6a052c2f146618716091c0fa465f85de14aa32ec22309fd196e04d865985620b12071c0e304a2087232bc30d0741195611584bc88b708bc27f43bf877e116c1d0465382de093c100464188a21902328c22b0442140a327c193025e0652326c16f00c1192e115851888b30bbc27d44318bee0e5a1dcc32908620ee41f681e287af11641eb464984be191e31481e288a310c41cb83b908a11916142839105b5190e0b581d1040d190618f8347065118fe31a801284130dcc104463d82d60744100463b8202018231cc2a5052510be22c842e8c6f055c0f2463584d209ac148463385660b12318c27f052118261428292881b103430483968c5f0a141a043d1879a115c1e843e588b20f92316c1cd011e079a315c5210c4a15d2314c3e90811189e04880d88b570d1c1cb45858b0a004a2abc4830b56018223cc55708f2004a312c0a101b1184e30982568c47091c1d0441980a60a5c1e1845708310326101820702120322310c2590c0607d230fc2b105b518760e6809503cd184e1cf84378c26116a1fdc44f086d0ef61de83fa8c37117422d444d889e113230cc10300ee031a30bc2b105b1185622f83f7889e0fda309c45d080d1846175859e87e30ef41f8460f85620b52306c091056a0b12221c44306d90f2605181ea876b014c1da83c88c1705140ee4609877a114a303c14b03b9108e08d825887770eec2114605885a10ce22e84328c07101c1f9c45d07e5180612c844d089e102a2ffc00100a60ea422b83c2875b00041d5c3ad075517f619383ed0bf7110421845f98372077a1f5c3bd08190ede1db83ea8bef112c1f4c45907d117d60b881928be717cc17282f70b3d17ce2e782e90b4117c617282fb095d17be2e182e50b8917b62a382e50a91) (ReplayFast.packedGroup 6 0x17ec2ea8361056e16941a9832904e209cc35c85ca856f030432282b703391bbe3088518845308a4116822109851b5e2bc822b0a250dde2ba82210abd08a62a98229098906361bb817106820634104466f84e219ba317c6d70c5d08260e982088db3001c0078011084d1b4e00780070022004a2d1c35506a2168a053c00f002209a203ac075014d03260bb80c88d33074436c46978d3211f623e85ea8b3700cc01a820089bf1a5c2cd84de854b0a9436940c5854a0312003c2a5000d003e152800e80230a9400840bd854a02f231dc2a50c751a56152869480c30a9403046ed820e0b6234cc69906fe148a34cc37f06fa0e1c1c583890b961a6414586dd0d550096161802505891bae115850085f30be42ee469985761a620fdc6d7050a187c0fd83408d33179c2ea854f0dba172c2d286450dae00cc1bd82c3058a009434c467f847619fa372c1cf040d1b5e19083750c8a1a0601986d68cff088412c467b872a073c33d440f881e00ba31cc1590b7117be09485fe887710ec0f145c1813215ca2dec2b504d916e604e81ec8b6b05140f14573838e143610781e689d30e5433f4189845a06221a2c4e9068913be08e83b4890f059c0f8448383821b92228c38108a10a962de84830ae616d41a8850d028e06c42e0837f08a20e5c2dc8453054a0f84340448389de16f42418487009218e2253c1b90482129a228c34708a217ba211c22b0372108a369c6d302de0182374c53109c20d4429a445783c6022422b41f78c5217e20f8c1f706c607c235bc39302ee1adc06882028dcf13c42e383510b950f2e1b4836103e503d634281b9079501a607980f500d20142372c247094d1b060e481e68cef08b412f825903c607740da855d0877021422b42dd839619da0d4c0e5043904ee3698203027606a4129413f829204fc1d6411f85ba047a1fdc31f0716059c1a5833708760fec1de845f0d5f19942fb438f87161aba19fc0e501e90c1e0728306854b0a9419f40b1871e02c21b5c02d06d50e361c686c08daf0dd436b463b8d7a18ea342c385072d0d261a486848d070e543414289806e0a22143c037050d107e2e08007083d1b8e04e815903d11b8600f80ff01951b7e04d82c4802f005c04546938d260d0a20fc5c10022003c20f46dd8b960ac42ea410d821a0c0c15346db85f20b8c17684b70baa1a6c2e546d983a610f2064c6bd019105be0e7816f049e080a36bc2c3058a009403a826e8dab0de416a46d3840e042410146d1856a1b3c1bc81e88d9f055c0ac826c8d9b09f416346bd806600d4103418d831a00740c94637839618da12ac2c505860254134419f823a095410a812b033e17fa304c3950bd60c342ea45fd83a205dc1034589800a05ea104c1d104d508061048200833b16f40ce40cf819e154a141c41b05060e6422144a1885e05442f741e185860b14138807d03c20ca2067c6bd019d05560af818e819f033c25085fd02aa15a41a884e5068e159c304856281ff037407f80d889430554067822d0ad207740f181b9010614e4250858906a20d1c2728567042205c4365c049032516261b185690ab316241cb41558ad205542ac43b9858a0b0c03e8271077116262c4844a8d930d841b4835102960f2c1cb46098ad20b9417d85610c121282067c31f0ace1b242b480cf0abe0bbc2b140cf8ab215a42b182e505f6158425082b1050a191414980cf05891b262b4815585ee158a0a1c14302aa115c1d4807f80fe077a363c14b06591946328851e8d8b0a1434d46c387020d341cb46c18bee059c1b483348d1b06e40ee436b82c605842ff40b181621a341b582d082ff06e41f583f1077a05fc12b46bf81360b2a35ec1510a0505fe0f9817f03b91a9635281dc8d77008c0c841ab85b2081c0d5810d04a51ade0e8839302ee082a063c2db05aa042c03a80c688471adc21140c585ae0b6c34a8379021a031220cc39908311ae615882c288330e6c20c401f813e0b1c00f80d88ceb09ec33a43a582960e9235bc62903bd181e0dc86068d6b17dc301825c8d6708fc358c11304b111be06d80d9024602a209ac1a7026906661c5808708dd04d609a819888df08b4120846e8d5f06e412081f48d5b10c40ef46ab85860b14012827c8d53071c10782068d370e54060861e8d3307440e982688473070c0e283a881f308e412c80f9042d06be0d7824304ad1a461c9832102ee0cf2343c247073d086612382188cef073421c46618c2213fa32bc2350d21194e09e81848c9306ec11082168c6b08940c4c11904b100660c280190311184611d84c884cb09940e0853c84cf09b4137837a846f06bc11b825684cb0994133844284970e74187824a86db0db422f45978442165a125c24b074117c61c485d48b6308ec343453f8ae614fa2cbc68f0476165a2cdc1450d35165e31482588b270514324455d8486091402944798aba11e22b5c39d047612ba294c5290ad5163608d811509a9162621783268b0b06ac0bd456d873a12ba1d2c34b074912be1c4865688f3001c23c419d800e12ba026c04d03390f46286800707a115ae008800f000e10a229fc011001e001c215452385e21772284c02108790f8e20483e90c15065e1ab800180020f8c0cb44058ad619921e8c00f0022101206fc0df07a202da274c37505a913260d8867688f300440078478895f0044007843c8447)) (q (ReplayFast.packedGroup 6 0x175436e830b0c120b62300c20f0b6b15a411d85cb0a0e03a438884070c3615ac32c85d48a0f172c26d865b0baa15ac23183eb0ddd0efe0cf80290b96083c29a84fb077e026c236c4db023208b429a807d0df50efe0cf80290b961964014819f0b96083c29a84fb062a05ee26d8119024210242178535074a178a014c19f041e00a40bd80d1049e14ac28f809b073a08ec17284bf0a5a1c441ca82b1080e0efc16c424f80fa093c27284f10b2e026c08c84ba849f01f4361818388a60fc434785b482f7067c107824f0052067c0bd80c1002f137c1a686c30892114c0a4861b07d60fc41f0846d019a03a41bb822b0dda155400b417b833e05ec0c144df85ca13ca0bdc029033e0d34361844908a6186c1f583e102f605241bb865908db115408c867f089f0b942b043778cb619820a4c45307e20fac22483fd06ee0522014c19f041e00a4295844f01a2027c048842903f2073c1ca82b106f60b6409c8107043d113e1078029033e093e295865903f30b9429641bd845e1c1a014c1cf033e00a427881bd01a2026c04f80910976105408c822d05ca13cc1ca82b106f604dc27b820b0b5608d430041bd833e00a40c1c4f105ca011632c84f28053067c014834d0d86114c1f883e1008a0fac03e865503c60514227811904b2077c285825f0a0e11b40df871c808b0334074809b0b06143c11580168053083c02280c103f2060c361845307d60b9438d401783620514305818b03c606f40df8029002d060e0e7821d01ca0b9436c4045808a0d34361845307d60f840bd83f109bd0116361832f008905ee0d8814502020146028818a81ef06c40a281010306014608786a0808b114c1f582e500960c4c31485f30d7e035413d80f7008a0142025c1cf01c60e54025869502f600dc127419f8e3e083c17784fb033e194602f8568833f083c177853509f6067c03e865109b6046411686fa8ca3073c03e8097011a10f428c822b028a078c1db840b0e1a08d438a45b58a0619442da46718ce214120cfc19f0e3f0bbc2bf419f841e0bbc27d8535033e136c37ec119045a1bf21ffc1b500a5067e177820f09f60b7c2ea80c100be15a40cf83fe80bf0bbc29a848f0b2216ec1ce823b00bd0ffe1ca832f02f5067e16f82ef0baa030417685a5041e14d4248848f0b2216ec11a824f0ad20e7402fc19f08c6017a0cfc22103760fac1f883ff033e096202fc39d0a6a0e8418b805e8d2f1124229861b07d60e8418b8258849f0944127806106c21a5a37ac21d01ca0672314c10f020214422c4c37904121a0a090c519020308ac383405f8cc6015e314867e809703041ca82870d061a5416b837900be015c090810d01aa082c2c4804a803b0124108801d03290166080805904a50d76296822d09a505ae0ab81590025047e12c825700ce06b408f404784220d74245816b008e18f233bc15702b21112284c01b044206ec11d839d0892114c1fe83eb042e19fc37a825680db0124036864f0a120652023c251008d115633684550ced16160f380a109a208bc287424d839e1b942c28204846f06c412b84070812186c1f486650c1505ee0e7817a830b144c032c22b03621c340a28707035e09140c58065023d03e61ce81bb044219fc11b80f9023e08ec033825682f71c540bd416588a60fac1f883e10a360d3411581b10ce21c340a28707030a044c08e816504991c7609f87028e3714b42698511023208b4383471985de170a38ac7150439069e1278201034e086a1b0c03106c11c5e296870d0a2103ce079871581ca0042388c1190c6a0964114c2290a3d1c1638287110e2713fc11784be8e231c34387c22d09791c3611581b104ad05ee105821b034e05ea385c26f06791c26047809d08551c1e0d8825e8e0b095c12c81b1023212f2118c4c504621412381c1b50ab9045e088811700a504fe09f843a8d63091435844578b0e16b42888053028a115c305443b8876077233bc4d30ad6130a26fc4bd08da141c285811909be19da32ac22d0ca905260a484f08cc314442b58502829316a42c184810abe06ec1ce823b0cfe19a4347821704ae052437a419f8cd21a3c12b8149033d17f61c985fc8cbb198428f46518ca2088432e4701811e027421e46298c5219a237fc635086e15aa18ac1cf01c60c540ce82b3060d1bf604386fb8a32164e0d885928df314642b486ed828a1bb20cfc081033d1bb633486290c2105e61c98179049e082a061c15702b210f203dc1d30572030c376807a827708340b881c70642055c09d45fb8c6e079c2fd81e4824b0c84092401d803a0a3e013828e8be3028c32c40c9801a03221c1c5f10bd509ce13983830cf91bde060869b003e09aa37ac071033d1bce17785448de30bbc2ba4697824603521c1c27306fe177c139837f07061a2617785cc870709cc1bf83830bae1a5c25c86890d770ac433c865785ee169a325c21102e208022fdc0230879167e091806087db0acc0ce417785be172a092c1770681016602c812486c70d8c16f82ed0b3d0d8e2e182e30b390d4e0228352833f044c0cf4361808a01821a9c12301b909ce13985eb0716153a139c69706fa09cc2f584b7070e0e242f385d5031b03041088171031a081a15bc03f0d760362023c04700c1060e12b8657030509ce2f58389070e179c2bf84fb0d2e12dc0ec83630c96178c33181dd07da) (q (ReplayFast.packedGroup 6 0xfac1f883e1002e144c2bc85dd09ea12242d7810300c903e610781c70726030403580c50bfa023c02cc09d04d500f601e857f000a15f402c82e505ee15dc362856e81ef026c054c2c5056614fa02cc03d00971bc42bf403d800a012c2f3803d038e083c34583a5009b083c0e380c100d617f4380403d800a012c2f384fb007a016402684da80ff0fac1f88016809b0aec02685d50dba1b14355404d861a14d41168119024210241f4848f0b2216ec014851907ca08b40d88145046e01342ae4059857603a402c85070ad1016632d8314807b012c27d8535000a179c02c84db007a01f404b808d0d3210f435b82350a3208ac0a286470e1901662e586fd0a6900f602584fb0a6a1be402584fb0a6a073c01e85d5061a14641158237046a1bd2025c059000a13e41c9804b05de13c404f8091082a0744190837b0562137a02cc04b000a0164047809d0142083c03f82ef0b9203e41c980c1018a17f4135407f85de0bdc2e4859d00fe0c4a02cc05900be02a402c804b00fa1124229861b07d60fc407b868f0626156c23b85550136005c22a40a980b202a402f40f385ca174a054c0590096001422983eb07e203cc04d809f0122043405481cf097e10a408c86b7046a116c12c40a981360b9405484d2821b12342c785b70a66005c26c40f386260166025807d000a0b341ca80c100b2026c04f80910c3e0ac42c4826b05b20c2c086811701e619b40c38711080e102430d83e9074219941ce81df0a3d03ce22980f307d61c4208bc23504761adc2b3410d86f60c8429984d90bc202a41a88453072d0166025807d00b2114c1f5810d0306197202cc2ef00b1043600282ef0b9201fc080c2f70b39012e02584df0096001427c82ef09e20bdc36284ea81ab114c1f880d481f3157c2e1850f0ad610dc308404b809603e402fc2e500be0e5a07cc04b05de196402cc6e7072d012e2b9845307e20fac025805901d204640c3871104be1ac40d7823b036a156c23b85550a3e00a40294059809603cc02584490c36016407b831306ee1bb422740f78a3e15ac29640598cb60162079c45307e212fc26184c708ce133406ac68f0a1219a202cc04b05de0524295404b839e1434002804b01aa0bbc172839700b20d442e88393039e01ac37381fb0b4503561728453015214cc296839301820bbc295861f050a0bdc29240a987e20fac08c82ef045a096411a80a901aa03cc2d684850b0e005a079c393039e0304105861f05620ce41bd40d587e20fac2d484810b06005a054c3f107d612342c785b7002d012e172804b0cda0e5c1a8803d0ba101661cb83510bc1012e1728453039e001402584d9097e134c1c980c1097a08ac02c407f8182073c33c86a3020e01ee086821c8097012c01e852c80b30f841f580f68097112c2178453007a0164242804a80b3016402fc3510ba1012e1f883eb0b86144438b822b02020914121811d08ad00f60e780e3072a030403d804b0d2a05e401b80610246035401e80f304d5001600284f50af2177402f85630d86114c1f586110a25017e00285790bba01fc27a805f0a5e083c05085c505c20cbc10485ce80ff13d4244858b0b5e033403f8563015215cc29740a98d86112422983fd07d60fc400b80f880ff13d40e7805f0a1a14ba02fc34d0912162c2d780cd0d86114c1f583f107c2061400bc22d002e00a609f81bf00fd005e0d7811704b21c0c12f4005802e15fc01c805f002e15fc2738029065e0e5406080c5050e001405480a10de102a62a9857f0a421b0c22983f10ce10016060839508f60cbc0e786e5049a0814006800502e60944030836101b6048c05481d905de18aa054c1370151017e00b857f00520cbc01c8041872a0304062806b01b20104143403985ca15da00bc0290072017c00b84fb0ad208ec0cf809b013e136c0bd86ff0ba9067e1df82bb0b69005e02f80390052005c03e80a10136027c0bd845502320b942b085970a59061e112822882f70e5406082b10b1206ac102401780be00e415d8659002e170422a82e50ac208ec31a840b089a16ac2e84017802e07e202fc03900be028404d817b09f611b429a417b80be01f401c80a10136027c0488029026e0b94279852d09a60d7408c85930a2104de0e7839501820ac437286bd04ce04dc1bd405f8052073c035805f09f600e40f3831502f614d202fc029039e01ac26f8029039e079c0358039069a0b9429686c308a6112c1f5842f0e36016635f82710d8e174201cc46f033e00a412785cb01ae11bc014819f049e15a411d85cb09f60e54060805f038e1704354820509b6057c02c85190446046406d81b10072096c20585e307be0d2c0a3818680bf017c27d424f85de157c1ce823b049e071c2e085850d2e18062d585c6849f093c295446f80520cbc10483a5065e00a41898209839e0e5406080c50d7a09343728205050e00340028173025e0944030836103ca11ba0cfc029033e082429a83bf838e079a104c65f038e01ac189419f83b2067c10484fb0ca2172a104c2ef09e205243614041808208221d2c0d70b95067e01481cf00d6067c18985ca833f00a40e7806b05de035e16f85d480d70e5406080d901ae01ac31d40298052083c29084e70afe1b0c225842f074a15ea014c19f041e00a427d85cb077e15a41ce823b0c02034404d84db0e22101c30d856b0742) (ReplayFast.packedGroup 6 0x9042e5848f0b2216ec1668099003e179c17685a5050a00b41fb845f07420e742b481c900f6079c0f580d3051e18c2016c02d0ad2120c157815f01560e8a016c285048216442dd8099039201ec0f385190156034c0d881f501f207c40e2846307d60974089811d06d60054318401f83b209040b3834b063e010c1fd8407085a0d240178413082e100402c82390bee0fe41fb83b108be0cd41d0835b073a00b400f8259036208ca02cc14d00b1040604680e305de033416681070132090437385c7072e11241f9861b022e157c1ce82af074202ac18586a30201045e1cb8449048207240f5813d022e0c2c08080ff8c360fcc07f4117872e112c21784490c360e84086c365064d041e01185c881ff0a1435180fd815603e2046c08d01e71164278408d81c6090404682ef0dce03cc1cb402380461b0a046c08d0a6903e61c881f103ea057c332830b068901ee3518645020e0de403d40f38482114c1f5852b0e1a143a071c0050de6153a06dc2d506ea0cea06ac1eb06e61b52067c0bd0a31031622983eb0a2602f60d8822f04ad00b608984ee805700ac01681f08173114c1f58704812f09040dc808b0a2502360dc8519011708ac1f1870c80db10cc1f98167069a010c24383cb059d018e0e4806303d60c7409e832880c707241bd401988660fcc12081670bee010c243838d0386071407e835b016e0f341e780190751016613b832880870fcc30d86ae80470d3412080228083090411d85388047114c1f084490c3610cc1f981670bee121c1c683cb066e0714332802b05460d6c131830f016e0f341e7823900330f1c0da8018803f059c12e86b5081606dc1ef865303d5001600280230bd6007c031846a803f001400f80230bbe17ac32b846b009208441ca80c10d36010432180648063006c094808a8047007c00280230bd6083c0e380a100d611aa011c0050a6e001400f85eb0046177c35d846a8047001427e80050bd200140f785eb0b02177c24985bf02ca1b0a00fc0050b9a001400ec5df05de17aa00bc1c70422011c00f8034800b00740e380050422008c018803f0086011c00b839302e21aa415280b902761c2a023c049007e00c405081e902ae16f43664017800a008c00b8395008d005e0028211004601241438017008f011c0248362804700740e380050422007c01a85f5004500d605080d903d21b8c01981570d9e09a41634023800a084400e81c7004600d41ca82890dc618c201ac023000a084400e801f006a0a2402c406185ca05da02cc2110c6205640ca40358422030402080170c860162011c023072a00d40234023850e001410880170046011e18985dc804700141088287002e0d8a00fc08f0172036200ec0050422007400f85f502e20e4c108803f004602e4036801280470e4c2fe820703a6004a00fc01d0bb61774297857909160014108801f09aa011c03082890be617641a3839708a60fc40114047845a08442e2831305e6021c060804901b6043c2cb85630cf608d412c840907d2078c09e81948047008c024821101b2189c03e809f00261a3c023406184220e5406080410562190c04886f6803f00742ee852f0af2122c0028211003e0c4c2f9809b00920d4c36f851301fe03742ec806106e2043c0a8816f00ae158a023c0470ac5007e1ca801e80cb189c04f826a803b001400e857f00ca018c01c4065800a00e41088395002e0a1c10883950182012432181370de10076002801d0422018c0b880650baa0b8c36585a480cb0014031806480db0c8419e406582e2084436585f280c70e4c0c6401f842201040468096803b001400e83950512007c36d80630b49008e05c80490045018e0248292803f0b9400f40238522043200fc063017a008c00e839506e20014108835d0ba6134c1a38119072e114c1f58259046a17cc024806d0422007c032406380c6007205ec5e3003a0e5407c40658422036431e8091084d008e00e839506e2001436f8065006a018c29a85e70baa172c18f82ab024212440248211004601b60ff819280cb00742f183710dbe018e1ca8312806b0e541b1402386e6038c06d81a70b3d0076011801d03f214d200ec0050422019408b804900da008c0628289006a018c05e80b9003902f602482110c860364313809f0879018e079828b04220c7c1a385ab0892114c21983eb05ca0d742d684850b0e134c06a8119019e09640e78235040602f40af8063066e103c2ae401d803a0436327863e818b043418981768047001410881170082084402480c10c8604dc0ca8295004609fa036c005022e01240328211006a031404b806d01361afc162827b06f20acc008826680db01b4189853480db084402480c50626179c2ea85cb063e0aac03681218ad20e740dd836d0ad501b610881cf02de038c030812300d9045e0028211050e005c08b4065800a048403280490422030432185e3026e04fe17785c6826f030415886270ded04860028211050e005c2f985e2822f0a1c2f986db0b49043638c85d481f30b942e840978422030402080170c86025c1354035806600d402d805d0b361b9412940c58172023406c40658ba20b942f1403d84b2101c204861b07d219940ee401781820312002c005007a176c2ee801700ca02842b9406581f20c4a00bc03d0bba005c0818396802f14bc2bc84f50912162c2d780cd08a6)))) (q (q (ReplayFast.packedGroup 6 0x1400c802d005e017c28e85350482014425f8119009e0964296840708160ac41f9861b089a0bdc29280590a6616ac2984051805e0144016405f80be028410981e706f2072436f822280bf1c4c028c6df056614a2027c2e50a6900c604d821303da079c0ac827d059100be01680510482017c036802f0b76164424785d5061a018408c86ff03121a4c203840907e6186c1eb83e9071e12bc1af80b3016a0e641cd81a5007a17e4094808507520eb41e183d308360384184804f01e100be036805f00a200b415d8019019a0b942f98049005e00c436f82b30db101b602f8051048200b432d807309b6062420483e9056201b2039c02d0cb60ac402f805104820aec0668031031210241f4806d8bf201f416240318372119c263866d0806112422983f307e2129c1c780310bf1018626d809b00c5017e016822d045612f432d851105ca1462018c06f006101460168019000a153c37585ed0562196c260811905ee1504024867500a2091412180410a02018422983970cb2024421c854b068e017c2a640618a8614f423983eb07e2097c0d9854b0786014c0a1843a80a30bdc2a081890816113414982850a9616ac2a6402d803201b4044801900da172c17b859d009215d4071852b005a00be1208119045a0624349840902be0fa434e868c805b01b42e5852b00320bdc2ce804900c215d40718241019a00b42af807307ce101c334867f027a0c5c0aa802e805b01b42e5852b05ee1674189857501c609042d485830902006402880ab088e0fd41fc83f307ee0fa4203845f0a1e08ac016868d0d66096412b814f02a2066c18b8319063606b41d083b508321044130829c80a3172c29580490aea01ec2e4850f00a21802036c71f00da006410982ef00f101b603682ef0a6901b617780d705de038c12082cd0a3208ac03682bf0632034a039c221073a06e412083f307fa186c1c7821704960e84039830101bd01b624785910b760904115809707ce101c2fc86b3010201b204bc22b091e16442dd8241019a0fcc30d838f0bc6054434683ef076e0eec205825704b21acc04b81b3035a0c5c04082ad07420b0413a8418812f095c35981b3035a117405b4089842618dc31684450cee16e203cc6370e0207b40f381cd018501de15182a106bd01b611583e7080e17e43468257011205040d981ad0bfd0146115844908a60fcc1f884a70d1a057c34e40238232007e11782588033007c289801f0af2177400c84f5000a1524120803909aa02f4205844d004500e636f82b30da5008e08186848033007c06685af0b161224002854909ea15e42ee85c50032176c0118103062615e42ee83970892186c1f9824100b20bca011c01f000a152427a85790bba0904011852f0072026426a8103018a0e5a01cc01f019a16bc2c58489000a152427a85790bba00642ed85d902060e5c224845307d60f8401c851306f21524120861100a2158c03c80cb00ee042410e4039848200e428980518362051c028825c8073186c1f980ab05a603e200cc241069a1b0c224845300da0f8400c4023803e15e427a8005012e152200fc0230afe00e400f80230562033c05c852081b70e442be40cf819e001401184e70afe036c29d405f8722017a06dc2310af60d442188606819f008c07b801e8097086c025821e80bf0c84021c1d506f5008e01180cf0086007c02f853501ab0284031c3ed0589017e03182410046010c00f81f900be1124229844b0c360fac21780d501b61b7c1bb82b30c2211e206ac0a1039207ac09e80e701e602f406a40fd858a0acc1e840f389a6135c25783510219039e36f86bf0566009c008815a81b7115431a844e80c7008c002854705ca153a02cc645050a03f2011c01f0562010c01180b909c1008e00f804300460ac405c85348047001400f82b10086033402c82410046036c03183970dd202e605082c480c7196c158845308960fac2178635017a02e405082c704e2145c1c885150a060d4403140db8cb612fc045c0a10cb1016632d84c10232152c1a88059072d010e021808b019f137c27d408b8086033c12081b90116146402180cf0372090404580d585ca1442067c0050bda153a011c24100461b0c0368448811b0d441cb4043803e0ac4002865b0086138c27d84bb04820464116825905ee101c20584eb07e611341c780ab0c8a13e42d584f68087001400f865b011a09040ec8043023208b4349817f04b2114c20483e90d1a198c0c083968087001400f865b008602362a784730a7a150c260807f08a60e5c1a8854a809704140734043848206e404584bc805f0e7424186150741007e02580f3011a172c16f808d0bc6007c07182410b96123c2c880cd0baa0bb42d280cf080e0fcc021830b061e03fc01785e68087186c1f98043074219942f3839d03ea15a4055807a819f090406740d383ee0962046c01f02320bbc373839708a60fac0de850e80b3114c1f581bd0a01007e00f84d105de136a00fc01f00b2170c17285ca80b3007c18980d6803f007c079402d823a06cc12e401f81c604042e5808d0132033400f830b005a0e4417685a5050a036a016c30f0616178c2e5848f0b2209042f3816706960c7c01783f507f210bc1d88337050200b4193402f863e0d2c0b382cd0bee121c0e280ab016e0b5c1e6828104720cdc3028058805b04f406a401f8bc6) (ReplayFast.packedGroup 6 0x11a034c07d0cb1008619f80e5004201a205bc39d0c45025e05281ec811f015c01e40878bce19f42ed8005011d01960248211072a030434d864300ca0362038c2b901760b6a00dc0870969000604b801b0cce085c1cf8357025601c400040a784f6029a057c29b0022001c007826904da0b0a04fc39d0d0d021e01e80bd013e021c1c882b10c3e031c307810b0c660a9a04fc0b7007a027c0b880af010d027e011809f093a0dfc01e8499010e0ac425983d906a20e5c229844b07e210bc0f040bd816e0a14043409f807a119404383910562021404f81cb06f502de2348022815f0e4c31740ad8376054411381dc81530d1c320409985f6128a04bc249042a068c1cf408f85f612d2043c4710baa12dc17385dc81070544346406184b2180c030406380b21c3c27f4059845e08ac25f405785ea17ac17a8022809b00240018440807b008c1bf8005005e12b2011c5e3007a153c120804d016e0aec2ee82e70dba0b1403e85190046108c29a4023816e025c026803d0a9e09042ee82e70baa1ae428c82bb04e217c426d8023080e10241f9861b085e015c2f3831f064a018c1ce80590905018e04b80b7057600f42a7804d04820e2c2ee82e70baa14642f884db0046101c1f9861b00ae179c18f8409085e0f5c11784910dba021409386b9033a0bfc162807d04e2046c2dd848f0b220cac192815300c602b405783b3075e0eb41ea80e101de03b4184819b052e0a0c1ac842480c70e2c0fa81f106ce016619880a880af0e2c2ea86dd00b100f628c85dd009a046c05b808309b6178c031853502a2015c2b481cf033a0acc18381a9061608d401e40638106136c05b80a300c5020e28c85e3011e14d42ee804d022a020c2cb8569045a02dc0a88087046a026417385d4811f14640268115016e08bc04784fb0362051c12f8409085e023c27d8491033a0acc04282c30d2209c42f3834b065902de2e58523009902a61cf835f06fa0e1c1c483830616179c36e864c813f0dd4190808481330ac40e7839506f6086c09c81350d02082a04bc04d05f2169201ec22b02a200f2047c1c7041a023a049c14b0cd102460e483c8811f18742fd4089814a0254009408181020b12043c1150106191c12c4085804a0952040c2c3004a024c134404d896e013429a807b84e6001203cc02704d101360ec804d096e03542e54073814a0254220404d805e0e1c1c58535096e0e0c2f3804d0a9d011e0e083f307fa186c2418667073e06941ab804704f20f7421f406f8aaa0e74132406d82720c8a023c1c1073a011c241402983b600a2033c39303a20322030c273088d014e1c9812480a30e543094047842a04b40b4403f885e0c9201dc4bb02b2108200fc4d50b1a007a01cc03b06aa062a017c02f000a1a7c2ee402f85e2001434f84b6805b054426b40298036111c0378038800b00b40028537005e02840234005800a00b42a885df0bd600a401f85cd083a11ac24a82b105ee169c024867500a60fa42258047012218fc32780d100a1014e2fc807d008d014632285e90b561792023c633083d00fe016801c8073095c12c834300ce06842f74029805a17ac2c085df000a00bc20e82fd09fa15442df85950926196c26e8119007208fc11e802908a619cc342402987d60fc412f802907fd00e608c818902fe1a4c204845307d21a140c0868c805f00b42f586890bbd00b6002802d0a92006401c852f005e158c0e080610af2014410980a104460904045803f008e037406c810f0156188201fc2130916028436881cd0396004c01f86e080730064039804900a200b42ee8579000a152401c86d709aa01b42ec834700f217640ec8241091216bc0be851302a21a341f383b707e6102c253825704b2057c0d081b30222063c029815d07b6049c0b44079813e09ec1654073805a16842ee8579000a152402886d700721354036834f0bb101b60dc82410d0a03d4224845307e60fac1f88447094e095c12c81df00de04a40d0811100ce02142524051805a171400280190bba0144297821305e6012431c863106261524017856303820bcc2ec839d050a176c18f83470d0a11242258443085e0af4192406184260264316805f82d607b2017c213005d014601685dd00a200142a481b90b8a15e42ec805f09aa021c0cc822d03be02ac18983e707d20fcc22584a70d0a057c1a383a30bb5017e0168579000a152412084890b5e033407485130456054434683e7076e0fcc205844704b203ec08f4051805a0bcc2e2404f839a023c0f440318c5a004a017c1c90c6e18b43718012805b00b4018802f008702840544031805e148401780310aee0b942bf4031805a196c1588005005e14ec00c857f00a200c403e8091013e10ac11885f905ee0f9c1f4856f07e6186c2258049072e017c1238553008606440b6804e80870ac4099857b00860d1c06d405f80b2013a028c005005e14ec2bf802d0cb60ac4018807d01a208c42fc82f707d215bc2258645072e013e1e0857c80631964016402f809e00b4050801904261b040458005005e017c02882410062012431280dd0156043c12c840707e6186c0fa82af080900c6027802d0142006410986c1011600140288241006201842f985d50dfe15a2030c45509b500d61098047006901462a785ed04260ac402880490c4a19d405d82dd0069014617b8540809f)) (q (ReplayFast.packedGroup 6 0x12ec262803300bf130c111805f0476137202fc1b109b619b422983eb04ad014e0508095014a036403940338362136c336845307c2012c26881c90d16187436081e5092e029409e80d900ae00e409784cb09b6014c019805f098100ee025803b09a1019615880ca80bf137400684d28097012c262405d80be0152024c22b00a9006e02482ef0a8a0b942a382730d72152c138801b01510126177854505ca151c15882f70a820bec24f804d0196007c05f86750872015c0248361019200ca024c2e50a8e0bdc2a0805d05250056026801f00ba012400a829101b9018e2e385d10cb6135a01fc013094500f62d5844b085e114c1f8834702a208ac352401b82a20152009c01b004600f401f82710d72004a01fc01b0046035c259831f068e00fc1cb401385d2004c146405780b6037a01dc17d0c6e187401d80970841015628280550576015c03140558a1e009427f8055014203f2031c03d0a3500fe01f844a804f021401382ca80ab126c28c82fb0031014e0198066808f0acc355402f805e15fa00ec01d008e1732027c60d009d011e050804680a3103412c404f80f20b2a00bc2e50017005c108800b00a20154002802f009d00161c080048017002c00b80c1042207f415b85888017006400b80c101aa0844100815f09d20de4029831f00160e041a38397089210cc19b82810d05002e00b80c101aa002c02780cd007a17aa029c5e3002e030406a800b027d013e00b804f04220e540608643038e1c24035404f80f61482025c08109b9005e2bb85d7019a01ec00b852c806b114c1f883eb08920ff433f803501d61a3a023c633015d00d61ce823b0c91005e00b803c804f0ad413d80da802b016c0628032801b00341758496801b033401a84bf098a003425d82130c6e005401d860d0079005602785b901850036262866d08a60fac224861b07fa0fcc01a84bf019a0e140be8047002a12f430884c30392009c0ad800d0262012c319803c804f033401382cb007900561208467098e014c0f581b7039207340fa81f30986030c05a80b302c605841ce84c900ca01b400a83110756065c10c4053839607aa023c0cd014200f201ac0cd0cda114c1f5844907e6076417284c504820e3c05a8467097a018c01a403788fa12e2014c2fb0079008602682b1005100260108008806b008408f4011804201fa007c53f000f003c0088007018500c6181837a80070174001828c8053017416a40218b5e00c401080290a4e16ec17782fb0b52022c25440318b7616b417285ae804300840238598804300840128526804300842b885bb05420a7c1b8804d006e16b42df854300620904170846308c216a41de83c5016202e425440218b7e00842d680530ae216ec04185a90b660bac254863300e20dfc150829f06f20aa415a803509da0d441cb8449074e186c168803100ee02ac2a18235041e0812029c0210b5a16fc04185a90b76028417584a8804316fc04185a900ba0ac404584a9058a029404a802100a60362041c57101030aec04740758c66000c165407180060b1a036c38b013d01961c580b680bf08ac0414033809a017401940478b760bdc00c40298b7600a418f85b28053142c2d9834704e600a425084348063090403b4029853e0a8c199402580520094017c0230bd500a62bf8025804a006413980050131009600c82fb04e6001425c801b0936029c2594021809a01740634009837209cc1cb80f5017a112422983f307d600240fa40198bba15e400c8512803f017403840198bb2007c27a8351004a14bc2ef837f00320e5c01784b108a617141f586110ac600a404880a300421b4a014c4d50b1a06f200fc01f004a14bc10986370c5a00a402f401f88e215e425880570b8a007c1588046803f15e425880570b8a009429781cb02ae0f24012852f0bb2072c2bc84b100ae1714032820d0a9200c42b1806d01ca0d1c2ef82410d0a114c1f5801f0a2501b60e5800d06de016c036821f009618641828616806313542ec857902fa089401885de80cb009429786370af212c402b85c5004a14bc04480e3008f15e425880570b8a0094042852e80630e141ce85b1080e102c023844d068e1a12014c0250a5e02740184025804a15e2005c06500161a6a012c5dd00520094289822b0bb20c7c0a883470da60acc1dc40258052177413981d90da60acc040800508d211c4012863300ea032a040c6d305660204139805b000a11a4069847080531714139802e8013002401440e5856201341bd40a782a21142001c003014d01e600180788103000c040408580060212071c0030da1038600181d681bf000c13740dd800618fa06dc00304d9030e06c80c3088103660018299019a11d40ce40d786fe008a036c32f00d9021e362808680cf019c04340d58c96021a029c053010d034e353808681a319e404340cf8d22021a065c645010d03260ba8086818b05b4043405d850a021a02dc321010d01560b88086809b0e4404340378726021a019c341010d004e197828880170cbc143400981f60962001c013019200cc0058009000610ac02e805b00aa00dc062804d00ae187c2ab40c9892a002c00480030856008c23f80c5892a002c00480030856030e011837f0009004e1be8013000a1192009c4910016000c00482fb002502f613986ac81770d44364855880030e740004047848e) (q (ReplayFast.packedGroup 4 0x8c1bf800b002e00442794005800a18cc007401585ca008a009c00700f614c2000c0290046001c15d80010a62159417280630ba204640348596800300a4011837f0002004c1cb807b0dd1004e011837f00520004009823b08a600541f581f90c6a0ac400282c4802f16ac04682e5010e13ca00ac23b0892114c01a861b07e200142b680930089004e28f84e50092052c05d40018046005c011800100361472000c001000a01d2000c02305ca01041bf84ab02320964028840708120d1c1f983fd0c3601bc1f480150056158429686690d1e06ec0568000800f001c00980330031001e01480a10c66001a008c01108a500ee0248060803f013400f40398aea0034014c029003100de17d801280670bec01140298052008a016c22f00a9001604d8004804f00f402a400d801a009429b401d837a0152006c01d006d001600c84db0cd6003400284da801b131400684bf00aa00b425f805909b619b4225842f08a60fc40ee81e306d201f426b804b09a20cac33784ce801b009c0e5805b09b6012c26884dd01ca134c00680cf0981009e02a84c50066012c2688053007612ec02f81c903d604f40d88027009e125a013c04b09a2014c26d866d08a60f8401c8027099500ee10684c100961344029804b09a2136c26e800d0cb2134a019c0550076) (ReplayFast.packedGroup 3 0x64002800d0002000c0038039008600fa003c2ef005d001617d802e800700940068521000300a40008047001d000600c8023006e00a401180070002004c00481f90052008c004800502320b3400185ab0022114c00583eb003a1382001c2b10cea000c010801f009a038402b8030802300a401180090a3a0904002811906fe0d1c01680508013008c002811900220ac400a801b002e11cc00440178562005a00dc0170a790056024802306fe090401d801500a1005e01380d08013008c00281190022006c02480230482002401d8015868e02ac0324011800a005400885470482062420483e900b9004600a8587090a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2202838 : (runProg 5 (evenMask 217) (s2202838,get4 s2202838 0) p2202838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h118 h120 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u119 := (R u128 (R u120 (R u118 Z2887 118) 120) 128)
  have u116 := (R u128 (R u120 (R u118 Z2896 118) 120) 128)
  have u104 := (R u128 (R u120 (R u118 Z2899 118) 120) 128)
  have u88 := (R u128 (R u120 (R u118 Z2900 118) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u118 Z3186 118) 126) 128)
  have u122 := (R u128 (R u126 (R u118 Z3195 118) 126) 128)
  have u110 := (R u128 (R u126 (R u118 Z3198 118) 126) 128)
  have u94 := (R u128 (R u126 (R u118 Z3199 118) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2202838 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1388,Z3599,(R (R u1 Z18 1) u5 5)⟩,⟨Z450,Z1765,Z3921,Z450⟩,⟨(R u71 Z739 71),(R u37 Z2291 37),(R Z4000 u86 86),(R u71 Z739 71)⟩,⟨Z974,(R u57 Z3001 57),(R (R Z4078 u96 96) u127 127),Z974⟩⟩,⟨⟨(R u65 Z67 65),Z1501,Z3703,(R u65 Z67 65)⟩,⟨Z482,(R u37 (R u7 Z1973 7) 37),Z3944,Z482⟩,⟨Z785,(R u121 Z2529 121),(R Z4019 u96 96),Z785⟩,⟨(R u7 Z1135 7),(R Z3234 u64 64),(R Z4107 u112 112),(R u7 Z1135 7)⟩⟩,⟨⟨Z182,Z1560,Z3830,Z182⟩,⟨Z529,(R Z2142 u58 58),Z3963,Z529⟩,⟨Z869,(R Z2644 u116 116),Z4038,Z869⟩,⟨(R u57 Z1248 57),Z3382,(R Z4131 u127 127),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1666 1) 37),Z3885,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z625 u5 5),(R u44 Z2226 44),Z3981,(R Z625 u5 5)⟩,⟨Z919,(R u57 Z2920 57),Z4057,Z919⟩,⟨(R (R Z1312 u28 28) u58 58),Z3515,(R Z4153 u114 114),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1392,Z3615,(R u65 Z25 65)⟩,⟨Z460,Z1817,(R Z3925 u112 112),Z460⟩,⟨(R u71 Z748 71),Z2344,(R Z4004 u86 86),(R u71 Z748 71)⟩,⟨(R Z995 u28 28),(R u57 Z3011 57),Z4088,(R Z995 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1506,Z3756,(R u7 (R u1 Z89 1) 7)⟩,⟨Z491,Z2064,Z3949,Z491⟩,⟨(R u1 Z814 1),(R Z2565 u58 58),Z4024,(R u1 Z814 1)⟩,⟨(R u71 Z1169 71),Z3319,Z4114,(R u71 Z1169 71)⟩⟩,⟨⟨Z187,Z1568,Z3858,Z187⟩,⟨Z541,(R (R Z2168 u110 110) u122 122),Z3967,Z541⟩,⟨Z878,Z2650,(R Z4043 u112 112),Z878⟩,⟨(R u121 Z1268 121),Z3390,Z4135,(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 (R u65 Z1692 65) 101),Z3898,(R u71 Z362 71)⟩,⟨Z652,(R u44 Z2231 44),Z3986,Z652⟩,⟨Z940,(R u57 Z2927 57),(R Z4062 u124 124),Z940⟩,⟨(R Z1338 u122 122),Z3564,(R Z4161 u127 127),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,Z3641,(R u65 Z33 65)⟩,⟨Z470,(R (R Z1868 u108 108) u116 116),(R Z3934 u124 124),Z470⟩,⟨Z761,Z2394,(R Z4009 u86 86),Z761⟩,⟨(R Z1020 u116 116),(R u121 Z3039 121),(R Z4097 u124 124),(R Z1020 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1517,Z3780,(R u71 (R u65 Z115 65) 71)⟩,⟨Z503,(R u121 Z2093 121),(R Z3953 u112 112),Z503⟩,⟨(R u65 Z843 65),Z2601,(R Z4028 u114 114),(R u65 Z843 65)⟩,⟨Z1193,Z3325,(R Z4119 u112 112),Z1193⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z1591,Z3862,(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨Z575,Z2196,Z3971,Z575⟩,⟨Z882,Z2662,(R Z4049 u127 127),Z882⟩,⟨(R u121 Z1276 121),Z3443,(R Z4141 u114 114),(R u121 Z1276 121)⟩⟩,⟨⟨(R u1 Z392 1),Z1712,Z3904,(R u1 Z392 1)⟩,⟨Z676,(R u44 Z2236 44),Z3990,Z676⟩,⟨Z952,(R u121 Z2937 121),(R Z4068 u96 96),Z952⟩,⟨(R Z1362 u28 28),Z3570,(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1473,Z3663,(R u1 Z38 1)⟩,⟨Z478,(R u101 Z1898 101),Z3940,Z478⟩,⟨Z774,(R u44 Z2448 44),(R (R Z4014 u86 86) u124 124),Z774⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),(R u57 Z3116 57),Z4103,(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨Z141,Z1556,Z3789,Z141⟩,⟨Z522,(R u121 Z2106 121),(R Z3959 u127 127),Z522⟩,⟨(R u65 Z856 65),Z2636,Z4034,(R u65 Z856 65)⟩,⟨(R u57 Z1239 57),Z3335,Z4123,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1629 u28 28) u64 64),Z3875,(R u71 Z321 71)⟩,⟨(R Z596 u108 108),(R Z2219 u108 108),Z3975,(R Z596 u108 108)⟩,⟨Z904,Z2817,Z4053,Z904⟩,⟨Z1288,Z3469,(R (R Z4147 u112 112) u114 114),Z1288⟩⟩,⟨⟨(R u65 Z428 65),Z1736,Z3908,(R u65 Z428 65)⟩,⟨(R u7 Z707 7),(R u44 Z2241 44),Z3994,(R u7 Z707 7)⟩,⟨Z961,(R u121 Z2944 121),(R (R Z4072 u96 96) u112 112),Z961⟩,⟨Z1373,Z3577,Z1373,Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1389,Z3610,(R u65 Z19 65)⟩,⟨Z452,Z1787,Z3922,Z452⟩,⟨(R u71 Z742 71),(R u101 Z2313 101),(R Z4001 u86 86),(R u71 Z742 71)⟩,⟨(R Z991 u28 28),(R u57 Z3002 57),Z4085,(R Z991 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1502,Z3713,(R u65 Z69 65)⟩,⟨Z485,(R u37 (R u7 Z1974 7) 37),(R Z3945 u96 96),Z485⟩,⟨Z795,(R (R Z2537 u114 114) u117 117),Z4021,Z795⟩,⟨(R u7 Z1145 7),(R Z3235 u64 64),(R Z4108 u114 114),(R u7 Z1145 7)⟩⟩,⟨⟨Z184,Z1562,Z3833,Z184⟩,⟨Z535,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3964,Z535⟩,⟨Z873,(R (R Z2645 u116 116) u119 119),Z4039,Z873⟩,⟨(R u57 Z1250 57),Z3384,Z4132,(R u57 Z1250 57)⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1672 1) 37),Z3886,Z334⟩,⟨Z628,(R u44 Z2228 44),Z3982,Z628⟩,⟨Z922,(R u57 Z2922 57),(R Z4058 u112 112),Z922⟩,⟨(R (R Z1314 u28 28) u58 58),Z3524,(R (R Z4155 u114 114) u124 124),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1393,Z3616,(R u65 Z26 65)⟩,⟨Z462,Z1818,(R Z3926 u112 112),Z462⟩,⟨(R u71 Z749 71),Z2382,(R Z4006 u86 86),(R u71 Z749 71)⟩,⟨(R Z996 u28 28),(R u57 Z3012 57),(R Z4089 u112 112),(R Z996 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1511,Z3763,(R u7 (R u1 Z99 1) 7)⟩,⟨Z493,(R u57 Z2067 57),Z3950,Z493⟩,⟨(R u1 Z817 1),(R (R Z2566 u54 54) u58 58),Z4025,(R u1 Z817 1)⟩,⟨(R u71 Z1172 71),Z3321,Z4115,(R u71 Z1172 71)⟩⟩,⟨⟨Z190,Z1569,Z3859,Z190⟩,⟨Z545,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3968,Z545⟩,⟨Z879,Z2651,(R Z4044 u114 114),Z879⟩,⟨(R u121 Z1270 121),Z3412,(R Z4137 u124 124),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u65 Z1698 65) 101),Z3900,(R u71 Z365 71)⟩,⟨Z653,(R u44 Z2233 44),Z3987,Z653⟩,⟨Z945,(R u57 Z2928 57),(R Z4064 u127 127),Z945⟩,⟨(R (R Z1339 u94 94) u122 122),Z3566,(R (R Z4166 u124 124) u127 127),(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1434,Z3644,(R (R u65 Z34 65) u69 69)⟩,⟨Z473,(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z3937 u127 127),Z473⟩,⟨Z768,(R (R Z2432 u112 112) u127 127),(R (R Z4010 u86 86) u112 112),Z768⟩,⟨(R (R Z1021 u88 88) u116 116),(R u121 Z3040 121),(R Z4098 u124 124),(R (R Z1021 u88 88) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1525 u62 62),Z3784,(R u71 (R u65 Z125 65) 71)⟩,⟨Z509,(R u121 Z2096 121),(R Z3954 u114 114),Z509⟩,⟨(R u65 Z847 65),Z2615,Z4029,(R u65 Z847 65)⟩,⟨Z1196,Z3327,(R Z4120 u114 114),Z1196⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1603 u96 96) u127 127),Z3864,(R u7 (R Z317 u5 5) 7)⟩,⟨Z580,Z2211,Z3972,Z580⟩,⟨Z883,Z2663,(R Z4050 u96 96),Z883⟩,⟨(R u121 Z1277 121),Z3445,Z4142,(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z398 1),Z1726,Z3905,(R u1 Z398 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R u44 Z2237 44),Z3991,(R (R Z701 u94 94) u110 110)⟩,⟨Z954,(R u121 Z2938 121),(R Z4069 u96 96),Z954⟩,⟨(R Z1363 u28 28),Z3572,(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1495 u94 94) u125 125),Z3665,(R u1 Z43 1)⟩,⟨Z479,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R Z3941 u86 86),Z479⟩,⟨Z777,(R u44 Z2453 44),(R (R Z4016 u86 86) u127 127),Z777⟩,⟨Z1088,(R u57 Z3117 57),Z4104,Z1088⟩⟩,⟨⟨Z161,Z1557,Z3792,Z161⟩,⟨Z523,Z2117,Z3960,Z523⟩,⟨Z859,(R (R Z2641 u116 116) u119 119),(R Z4035 u96 96),Z859⟩,⟨(R u57 Z1242 57),Z3337,(R Z4126 u124 124),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1630 u64 64),Z3880,(R u71 Z327 71)⟩,⟨(R Z597 u108 108),(R Z2220 u108 108),(R Z3977 u124 124),(R Z597 u108 108)⟩,⟨(R (R Z913 u86 86) u114 114),Z2824,Z4054,(R (R Z913 u86 86) u114 114)⟩,⟨Z1305,Z3501,(R Z4148 u112 112),Z1305⟩⟩,⟨⟨Z436,Z1753,(R Z3910 u96 96),Z436⟩,⟨(R u7 Z710 7),(R u44 Z2242 44),(R Z3996 u124 124),(R u7 Z710 7)⟩,⟨Z966,(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R Z4073 u96 96) u114 114),Z966⟩,⟨Z1375,Z3579,Z1375,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1390,Z3613,(R u65 Z22 65)⟩,⟨Z457,Z1799,Z3923,Z457⟩,⟨(R u71 Z745 71),(R u101 Z2317 101),(R (R Z4002 u86 86) u96 96),(R u71 Z745 71)⟩,⟨(R Z992 u28 28),(R u57 Z3003 57),Z4086,(R Z992 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),Z1503,Z3716,(R u65 Z70 65)⟩,⟨Z486,(R u101 (R u71 Z1997 71) 101),Z3947,Z486⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z2562 u54 54) u58 58),Z4022,(R (R Z808 u96 96) u112 112)⟩,⟨(R u7 Z1148 7),(R Z3236 u64 64),(R Z4111 u124 124),(R u7 Z1148 7)⟩⟩,⟨⟨Z185,Z1563,Z3837,Z185⟩,⟨Z538,(R (R (R Z2166 u108 108) u110 110) u122 122),(R Z3965 u96 96),Z538⟩,⟨Z875,(R Z2646 u119 119),Z4041,Z875⟩,⟨(R u57 Z1251 57),Z3385,(R Z4133 u112 112),(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u1 Z1677 1) 37),Z3896,(R u7 Z339 7)⟩,⟨Z635,(R u44 Z2229 44),Z3983,Z635⟩,⟨Z924,(R u57 Z2923 57),(R Z4059 u114 114),Z924⟩,⟨(R (R Z1336 u94 94) u122 122),Z3528,(R (R Z4157 u114 114) u127 127),(R (R Z1336 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1422,Z3619,(R u65 Z31 65)⟩,⟨Z467,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3929,Z467⟩,⟨(R u71 Z751 71),Z2388,(R Z4007 u86 86),(R u71 Z751 71)⟩,⟨(R (R Z1018 u88 88) u116 116),(R u57 Z3014 57),(R Z4090 u112 112),(R (R Z1018 u88 88) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1512,Z3775,(R u7 (R u1 Z100 1) 7)⟩,⟨Z496,(R u57 Z2074 57),Z3951,Z496⟩,⟨(R u1 Z823 1),(R (R Z2567 u54 54) u58 58),Z4026,(R u1 Z823 1)⟩,⟨Z1184,Z3322,Z4116,Z1184⟩⟩,⟨⟨Z261,Z1579,Z3860,Z261⟩,⟨Z546,Z2170,Z3969,Z546⟩,⟨Z880,Z2656,Z4045,Z880⟩,⟨(R u121 Z1271 121),Z3424,(R Z4139 u127 127),(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z386 u88 88) u104 104),(R u101 (R u65 Z1703 65) 101),(R Z3901 u86 86),(R (R Z386 u88 88) u104 104)⟩,⟨Z673,(R u44 Z2234 44),Z3988,Z673⟩,⟨Z947,(R (R u57 Z2929 57) u58 58),(R Z4066 u96 96),Z947⟩,⟨(R (R Z1340 u94 94) u122 122),Z3568,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1469,Z3645,Z35⟩,⟨Z476,(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z3938 u127 127),Z476⟩,⟨Z770,(R (R Z2433 u112 112) u127 127),(R (R Z4011 u86 86) u114 114),Z770⟩,⟨(R (R Z1022 u88 88) u116 116),(R u121 Z3041 121),(R Z4101 u127 127),(R (R Z1022 u88 88) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1553,Z3786,(R u71 (R u65 Z126 65) 71)⟩,⟨Z512,(R u121 Z2100 121),Z3955,Z512⟩,⟨(R u65 Z849 65),Z2616,(R Z4031 u124 124),(R u65 Z849 65)⟩,⟨Z1199,Z3328,(R Z4121 u114 114),Z1199⟩⟩,⟨⟨(R u71 Z319 71),Z1614,Z3866,(R u71 Z319 71)⟩,⟨(R Z594 u108 108),(R Z2217 u108 108),(R Z3973 u112 112),(R Z594 u108 108)⟩,⟨Z884,Z2667,Z4051,Z884⟩,⟨(R u121 Z1279 121),Z3446,(R Z4144 u124 124),(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z415 65),Z1729,Z3906,(R u65 Z415 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R u44 Z2239 44),(R Z3992 u112 112),(R (R Z703 u94 94) u110 110)⟩,⟨Z956,(R u121 Z2942 121),(R Z4070 u96 96),Z956⟩,⟨(R Z1364 u28 28),Z3574,(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1496 u94 94) u125 125),Z3670,(R u65 Z64 65)⟩,⟨Z480,(R Z1931 u54 54),Z3942,Z480⟩,⟨Z778,Z2488,Z4017,Z778⟩,⟨(R Z1102 u54 54),(R u57 Z3118 57),Z4105,(R Z1102 u54 54)⟩⟩,⟨⟨Z178,Z1558,Z3823,Z178⟩,⟨Z525,(R u44 Z2119 44),(R Z3961 u86 86),Z525⟩,⟨Z864,(R (R Z2642 u116 116) u119 119),Z4036,Z864⟩,⟨(R u57 Z1244 57),Z3339,(R Z4127 u124 124),(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1631 u28 28) u64 64),Z3881,(R u71 Z328 71)⟩,⟨(R Z598 u108 108),(R Z2221 u108 108),(R Z3979 u127 127),(R Z598 u108 108)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z2829 u56 56),Z4055,(R (R Z915 u86 86) u114 114)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3506,(R (R Z4150 u112 112) u124 124),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z440,(R (R Z1761 u102 102) u114 114),Z3914,Z440⟩,⟨(R u7 Z723 7),(R u44 Z2243 44),(R Z3998 u127 127),(R u7 Z723 7)⟩,⟨Z970,Z2999,(R Z4074 u96 96),Z970⟩,⟨Z1378,Z3589,Z1378,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1391,Z3614,(R u65 Z23 65)⟩,⟨Z459,Z1814,Z3924,Z459⟩,⟨(R u71 Z746 71),(R (R Z2325 u110 110) u125 125),(R Z4003 u86 86),(R u71 Z746 71)⟩,⟨Z993,(R u57 Z3010 57),Z4087,Z993⟩⟩,⟨⟨(R u65 Z71 65),Z1505,Z3722,(R u65 Z71 65)⟩,⟨Z487,(R u101 (R u71 Z1999 71) 101),Z3948,Z487⟩,⟨Z811,(R (R Z2563 u54 54) u58 58),Z4023,Z811⟩,⟨(R u71 Z1167 71),Z3317,(R Z4113 u127 127),(R u71 Z1167 71)⟩⟩,⟨⟨Z186,Z1566,Z3854,Z186⟩,⟨Z540,(R (R Z2167 u108 108) u122 122),Z3966,Z540⟩,⟨Z877,Z2649,Z4042,Z877⟩,⟨(R u121 Z1265 121),Z3386,(R Z4134 u114 114),(R u121 Z1265 121)⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R u1 Z1678 1) 37),Z3897,(R u7 Z342 7)⟩,⟨(R Z647 u69 69),(R u44 Z2230 44),(R Z3984 u96 96),(R Z647 u69 69)⟩,⟨Z926,(R u57 Z2925 57),Z4060,Z926⟩,⟨(R (R Z1337 u94 94) u122 122),Z3563,(R Z4159 u124 124),(R (R Z1337 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1423,Z3620,(R u65 Z32 65)⟩,⟨Z469,(R (R Z1867 u104 104) u116 116),(R Z3933 u124 124),Z469⟩,⟨Z758,Z2392,(R Z4008 u86 86),Z758⟩,⟨(R (R Z1019 u88 88) u116 116),(R u57 Z3015 57),Z4093,(R (R Z1019 u88 88) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1514,Z3776,(R u7 (R u1 Z101 1) 7)⟩,⟨Z499,Z2086,Z3952,Z499⟩,⟨(R u65 Z840 65),Z2594,(R Z4027 u112 112),(R u65 Z840 65)⟩,⟨Z1187,Z3323,(R Z4118 u112 112),Z1187⟩⟩,⟨⟨Z262,Z1590,Z3861,Z262⟩,⟨Z574,Z2188,Z3970,Z574⟩,⟨Z881,Z2661,(R Z4047 u124 124),Z881⟩,⟨(R u121 Z1274 121),Z3427,(R Z4140 u112 112),(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z389 1),(R u101 (R u65 Z1704 65) 101),(R Z3902 u86 86),(R u1 Z389 1)⟩,⟨Z675,(R u44 Z2235 44),Z3989,Z675⟩,⟨Z948,(R u121 Z2936 121),(R Z4067 u96 96),Z948⟩,⟨Z1341,Z3569,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1470,Z3651,(R u1 Z37 1)⟩,⟨Z477,(R u37 (R Z1888 u5 5) 37),Z3939,Z477⟩,⟨Z772,(R u44 Z2442 44),(R Z4012 u86 86),Z772⟩,⟨(R Z1046 u5 5),(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z4102 u127 127),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1555,Z3787,(R u71 (R u65 Z127 65) 71)⟩,⟨Z515,(R u121 Z2102 121),(R Z3957 u124 124),Z515⟩,⟨(R u65 Z853 65),Z2618,(R Z4033 u127 127),(R u65 Z853 65)⟩,⟨Z1235,Z3333,Z4122,Z1235⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1628 u28 28) u64 64),Z3868,(R u71 Z320 71)⟩,⟨(R Z595 u108 108),(R Z2218 u108 108),(R Z3974 u114 114),(R Z595 u108 108)⟩,⟨Z892,(R u37 Z2716 37),Z4052,Z892⟩,⟨(R u121 Z1280 121),Z3452,(R Z4146 u127 127),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z424 65),Z1732,Z3907,(R u65 Z424 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R u44 Z2240 44),(R Z3993 u114 114),(R (R Z704 u94 94) u110 110)⟩,⟨Z958,(R u121 Z2943 121),(R Z4071 u96 96),Z958⟩,⟨(R Z1366 u28 28),Z3575,(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1498 u94 94) u125 125),Z3675,(R u65 Z65 65)⟩,⟨Z481,(R u37 (R u7 Z1971 7) 37),Z3943,Z481⟩,⟨Z780,(R u57 Z2490 57),Z4018,Z780⟩,⟨(R u7 Z1132 7),(R Z3233 u64 64),Z4106,(R u7 Z1132 7)⟩⟩,⟨⟨Z181,Z1559,Z3825,Z181⟩,⟨Z526,(R u44 Z2130 44),Z3962,Z526⟩,⟨Z866,(R (R Z2643 u116 116) u119 119),Z4037,Z866⟩,⟨(R u57 Z1245 57),Z3341,(R Z4130 u127 127),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1632 u28 28) u64 64),Z3883,(R u71 Z330 71)⟩,⟨(R Z621 u5 5),(R u44 Z2224 44),(R Z3980 u86 86),(R Z621 u5 5)⟩,⟨Z917,(R u57 Z2919 57),Z4056,Z917⟩,⟨(R (R Z1311 u28 28) u58 58),Z3510,(R (R Z4152 u112 112) u127 127),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z446,(R (R Z1763 u102 102) u114 114),Z3920,Z446⟩,⟨(R u71 Z736 71),Z2276,(R Z3999 u86 86),(R u71 Z736 71)⟩,⟨Z971,(R u57 Z3000 57),(R (R Z4076 u96 96) u124 124),Z971⟩,⟨Z1387,Z3596,Z1387,Z1387⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2202838 ok2202838)
