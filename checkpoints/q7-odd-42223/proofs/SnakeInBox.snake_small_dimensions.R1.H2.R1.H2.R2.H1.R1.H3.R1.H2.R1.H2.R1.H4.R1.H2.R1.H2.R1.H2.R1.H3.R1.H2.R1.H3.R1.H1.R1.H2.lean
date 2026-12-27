import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478404 : Store4 := (node (node (node (node (node (lf 155653) (lf 12953559197) (lf 115457138711704186634747966) (lf 155653)) (node (lf 47832447000599) (lf 6107603027) (lf 3482023) (lf 47832447000599)) (node (lf 11611185315) (lf 1859683) (lf 125356808634426) (lf 11611185315)) (node (lf 12282388643) (lf 1957999) (lf 12282388643) (lf 12282388643))) (node (node (lf 1122313) (lf 9371806279240076607646) (lf 3318163) (lf 1122313)) (node (lf 828750302635278484) (lf 1761367) (lf 105563317338136) (lf 828750302635278484)) (node (lf 127004935774371) (lf 1062977070778040516) (lf 117661971955796) (lf 127004935774371)) (node (lf 93696104730989123407757334) (lf 2056371) (lf 93696104730989123407757334) (lf 93696104730989123407757334))) (node (node (lf 253969) (lf 117111478853765) (lf 3408169) (lf 253969)) (node (lf 85837127663781805736280076) (lf 696345) (lf 136349911810076) (lf 85837127663781805736280076)) (node (lf 32438613270563) (lf 66527500754985) (lf 139653412798566) (lf 32438613270563)) (node (lf 136902151184567) (lf 16712130791) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10134659219) (lf 128106595147913) (lf 3195205) (lf 10134659219)) (node (lf 106113677910169) (lf 6241869909) (lf 126455380754476) (lf 106113677910169)) (node (lf 1450033) (lf 1117020816129196200) (lf 1450033) (lf 1450033)) (node (lf 94905178124558541550665754) (lf 140754200363192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 1335429) (lf 35738356244535) (lf 9445881521099733975230) (lf 1335429)) (node (lf 100615582834835) (lf 14698602707) (lf 3424633) (lf 100615582834835)) (node (lf 15369314469) (lf 15772459235) (lf 139650460008506) (lf 15369314469)) (node (lf 12684927125) (lf 958563) (lf 12684927125) (lf 12684927125))) (node (node (lf 40134926082057) (lf 96718788228421268288241696) (lf 3383707) (lf 40134926082057)) (node (lf 1269787) (lf 1108007568553951382) (lf 1245208) (lf 1269787)) (node (lf 1035923583082487970) (lf 1062977070777794724) (lf 136353669906516) (lf 1035923583082487970)) (node (lf 9076626847213796245654) (lf 1126035161941164210) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 1433745) (lf 1026932878649892996) (lf 3359031) (lf 1433745)) (node (lf 12819112095) (lf 991257) (lf 109962437656616) (lf 12819112095)) (node (lf 1417261) (lf 57731139051561) (lf 1417261) (lf 1417261)) (node (lf 12953526441) (lf 17114783959) (lf 12953526441) (lf 12953526441))) (node (node (lf 10268876947) (lf 181426532859980) (lf 3244363) (lf 10268876947)) (node (lf 11208532131) (lf 14832804045) (lf 105565330604086) (lf 11208532131)) (node (lf 35737416572945) (lf 16040943787) (lf 35737416572945) (lf 35737416572945)) (node (lf 9224227823600260169882) (lf 2056427) (lf 9224227823600260169882) (lf 9224227823600260169882)))) (node (node (node (lf 872488965) (lf 69823350956063) (lf 8658034753) (lf 872488965)) (node (lf 118209782210711) (lf 102762974726246480931749908) (lf 3416479) (lf 118209782210711)) (node (lf 125905692565637) (lf 1053968771944571042) (lf 1572928) (lf 125905692565637)) (node (lf 103366039732372) (lf 1007667) (lf 103366039732372) (lf 103366039732372))) (node (node (lf 92919001391241) (lf 141300197728417) (lf 3457297) (lf 92919001391241)) (node (lf 10404368998033204142098) (lf 8120885333) (lf 100066027552796) (lf 10404368998033204142098)) (node (lf 89464347790445215167578120) (lf 128108608413863) (lf 1753174) (lf 89464347790445215167578120)) (node (lf 35737953558553) (lf 8121147495) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 2214731785) (lf 127008023060679) (lf 3359035) (lf 2214731785)) (node (lf 14966579355) (lf 6107586587) (lf 126455112319016) (lf 14966579355)) (node (lf 130303739076749) (lf 128108608659625) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711622825) (lf 16577650871) (lf 16711622825) (lf 16711622825))) (node (node (lf 10537345173) (lf 5167947789) (lf 3490145) (lf 10537345173)) (node (lf 12013854883) (lf 1826911) (lf 125356540198966) (lf 12013854883)) (node (lf 3959873587) (lf 59930565189677) (lf 3959873587) (lf 3959873587)) (node (lf 33539064438813) (lf 17249034461) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 11074084997) (lf 140200686117039) (lf 17249018049) (lf 11074084997)) (node (lf 84122774184073) (lf 120960574963860) (lf 3539327) (lf 84122774184073)) (node (lf 56628540153895) (lf 107598678058756990325784612) (lf 125357748158536) (lf 56628540153895)) (node (lf 65424633159703) (lf 2023635) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 24740957921293) (lf 1613893) (lf 3195163) (lf 24740957921293)) (node (lf 120409073868947) (lf 712729) (lf 116558702215196) (lf 120409073868947)) (node (lf 8560118005452542083208) (lf 1908841) (lf 1867876) (lf 8560118005452542083208)) (node (lf 66524816023593) (lf 8523800631) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 10805715081) (lf 1646665) (lf 3473729) (lf 10805715081)) (node (lf 1318945) (lf 14832853147) (lf 102266124582956) (lf 1318945)) (node (lf 11745452199) (lf 136904835899593) (lf 11745452199) (lf 11745452199)) (node (lf 136901614182553) (lf 140754200477928) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 14295441557) (lf 15906611405) (lf 3424615) (lf 14295441557)) (node (lf 1351717) (lf 122610177982622) (lf 139650191573046) (lf 1351717)) (node (lf 1532083) (lf 15906676941) (lf 1532083) (lf 1532083)) (node (lf 1548475) (lf 140754267373756) (lf 1548475) (lf 1548475))))) (node (node (node (node (lf 286725) (lf 1548461) (lf 115457138711704186634616894) (lf 286725)) (node (lf 10256632915856673923090) (lf 14430150867) (lf 3252619) (lf 10256632915856673923090)) (node (lf 15369281699) (lf 6913040483) (lf 126456320278586) (lf 15369281699)) (node (lf 12282388627) (lf 69826438291503) (lf 12282388627) (lf 12282388627))) (node (node (lf 13745036271621) (lf 1581121) (lf 3416479) (lf 13745036271621)) (node (lf 828746454143238280) (lf 52232641372183) (lf 109961363914776) (lf 828746454143238280)) (node (lf 127005875314855) (lf 1062977070778040484) (lf 125358553464916) (lf 127005875314855)) (node (lf 7010591510958326464662) (lf 1859795) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 385041) (lf 125907571875973) (lf 3424553) (lf 385041)) (node (lf 121508719763613) (lf 8120868889) (lf 100066832859176) (lf 121508719763613)) (node (lf 58827831877675) (lf 57731273269289) (lf 2031736) (lf 58827831877675)) (node (lf 101717107875993) (lf 16712130775) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10403094675) (lf 128106595131529) (lf 3227973) (lf 10403094675)) (node (lf 106113677893785) (lf 6241869853) (lf 1409068) (lf 106113677893785)) (node (lf 35737416622121) (lf 1117020815994978472) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224227824150620029098) (lf 8523833403) (lf 9224227824150620029098) (lf 9224227824150620029098)))) (node (node (node (lf 1335443) (lf 69823350956091) (lf 8658083961) (lf 1335443)) (node (lf 118207768879251) (lf 14430134419) (lf 3449251) (lf 118207768879251)) (node (lf 125905424130181) (lf 15369789603) (lf 109964048269376) (lf 125905424130181)) (node (lf 103366442500260) (lf 958515) (lf 103366442500260) (lf 103366442500260))) (node (node (lf 9740205143287027277828) (lf 96718788228421268288176160) (lf 3211529) (lf 9740205143287027277828)) (node (lf 32437539397651) (lf 1108003719927611542) (lf 136349643374616) (lf 32437539397651)) (node (lf 1035927981531652258) (lf 1892455) (lf 139652204838996) (lf 1035927981531652258)) (node (lf 9076653868811560468630) (lf 8121131109) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1433759) (lf 1026937276964839556) (lf 3424567) (lf 1433759)) (node (lf 14966595743) (lf 8120770585) (lf 116559507521576) (lf 14966595743)) (node (lf 90673421238059478307602444) (lf 66527500509225) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12953526425) (lf 17114783927) (lf 12953526425) (lf 12953526425))) (node (node (lf 117108257235091) (lf 1794253) (lf 3391829) (lf 117108257235091)) (node (lf 11476967587) (lf 14832803997) (lf 109963377180726) (lf 11476967587)) (node (lf 797232803100295312) (lf 15772442795) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1548349) (lf 2056411) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 69823216705591) (lf 17249067257) (lf 1409359877)) (node (lf 819742003801809042) (lf 117112149942421) (lf 3359103) (lf 819742003801809042)) (node (lf 15369281669) (lf 1876069) (lf 136352327729216) (lf 15369281669)) (node (lf 103366442385556) (lf 811059) (lf 103366442385556) (lf 103366442385556))) (node (node (lf 110511187435657) (lf 9445602264933595545776) (lf 3211543) (lf 110511187435657)) (node (lf 102814874558611) (lf 5839167513) (lf 102265050841116) (lf 102814874558611)) (node (lf 89464347826477860678582280) (lf 9076870068535266394278) (lf 136353804124246) (lf 89464347826477860678582280)) (node (lf 66524816023607) (lf 8121147447) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 3288473609) (lf 14362935495) (lf 3375425) (lf 3288473609)) (node (lf 12819095703) (lf 104576584825608357357961242) (lf 1376296) (lf 12819095703)) (node (lf 8707709976289488486540) (lf 136904835915977) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711622809) (lf 2039929) (lf 16711622809) (lf 16711622809))) (node (node (lf 117108525703317) (lf 14027432133) (lf 3514795) (lf 117108525703317)) (node (lf 15235080355) (lf 8523604059) (lf 126456051843126) (lf 15235080355)) (node (lf 3691405347) (lf 59930162339885) (lf 3691405347) (lf 3691405347)) (node (lf 35738221912093) (lf 17248919773) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 11074183301) (lf 140200686117023) (lf 141304291852480) (lf 11074183301)) (node (lf 88520954929289) (lf 117112082825364) (lf 85772107743256) (lf 88520954929289)) (node (lf 10846928735012546469922) (lf 107598678076773038304034852) (lf 126457259802696) (lf 10846928735012546469922)) (node (lf 93694038668630720082395158) (lf 2023603) (lf 93694038668630720082395158) (lf 93694038668630720082395158))) (node (node (lf 42334217805837) (lf 11953868503918762827780) (lf 3391773) (lf 42334217805837)) (node (lf 981871590655615122) (lf 5839069209) (lf 117658213859356) (lf 981871590655615122)) (node (lf 8560118009301034123400) (lf 66527500755045) (lf 136354743648356) (lf 8560118009301034123400)) (node (lf 12953526455) (lf 7986798647) (lf 12953526455) (lf 12953526455))) (node (node (lf 14026940553) (lf 4899512329) (lf 3506497) (lf 14026940553)) (node (lf 35736342732817) (lf 14967070931) (lf 105564659515436) (lf 35736342732817)) (node (lf 12819226795) (lf 136904835899561) (lf 12819226795) (lf 12819226795)) (node (lf 9150449853405433495704) (lf 1153058410315186360) (lf 9150449853405433495704) (lf 9150449853405433495704))) (node (node (lf 14295474325) (lf 14832738445) (lf 3457383) (lf 14295474325)) (node (lf 55528357437477) (lf 139652943790238) (lf 109963645616186) (lf 55528357437477)) (node (lf 1466531) (lf 15906676909) (lf 1466531) (lf 1466531)) (node (lf 12685107357) (lf 137454792966332) (lf 12685107357) (lf 12685107357))))) (node (node (node (node (lf 141839281831940) (lf 1548445) (lf 9445881521099734106334) (lf 141839281831940)) (node (lf 10256777031044749778962) (lf 14698586323) (lf 3375481) (lf 10256777031044749778962)) (node (lf 11611218085) (lf 7181475939) (lf 1523770) (lf 11611218085)) (node (lf 12550824083) (lf 131407344877742) (lf 12550824083) (lf 12550824083))) (node (node (lf 22541129293829) (lf 96716463925156082222497824) (lf 3449251) (lf 22541129293829)) (node (lf 828750302635278472) (lf 1108007568553951430) (lf 116558433779736) (lf 828750302635278472)) (node (lf 127005875298467) (lf 1044961022799544484) (lf 126458065109076) (lf 127005875298467)) (node (lf 9076653869361651925158) (lf 1859763) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 148437157003280) (lf 125908377247941) (lf 3522857) (lf 148437157003280)) (node (lf 8117414155484147122316) (lf 991305) (lf 102265856147496) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 66527500738633) (lf 2080894) (lf 129205167038635)) (node (lf 136901614297257) (lf 16712130743) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 10403111059) (lf 1044945627757707400) (lf 3227975) (lf 10403111059)) (node (lf 106113677861009) (lf 14832853205) (lf 136350985551916) (lf 106113677861009)) (node (lf 35737416605737) (lf 16040960235) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224227824150620029082) (lf 8255135803) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 10872832132) (lf 69823350956087) (lf 70927023808577) (lf 10872832132)) (node (lf 118208171548823) (lf 981902380739747986) (lf 3539321) (lf 118208171548823)) (node (lf 11611185285) (lf 15772475619) (lf 116561118134336) (lf 11611185285)) (node (lf 103366442500244) (lf 974947) (lf 103366442500244) (lf 103366442500244))) (node (node (lf 92919001325701) (lf 96718788228421268019740704) (lf 3244303) (lf 92919001325701)) (node (lf 50031738724379) (lf 1108007568553853078) (lf 92369446043676) (lf 50031738724379)) (node (lf 1384489) (lf 108203214782563847118798886) (lf 125358687682646) (lf 1384489)) (node (lf 1515577) (lf 8121131093) (lf 1515577) (lf 1515577))) (node (node (lf 11678236816) (lf 1630279) (lf 3473719) (lf 11678236816)) (node (lf 10671579287) (lf 6241869851) (lf 117659019165736) (lf 10671579287)) (node (lf 130303739125925) (lf 136904835916005) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711688377) (lf 16577781975) (lf 16711688377) (lf 16711688377))) (node (node (lf 10537312403) (lf 1925339) (lf 3359067) (lf 10537312403)) (node (lf 15235063971) (lf 14832738461) (lf 116560447045686) (lf 15235063971)) (node (lf 864788446912544912) (lf 9224444023324234498218) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 35738222026797) (lf 2056379) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 2483101701) (lf 69823216705567) (lf 17249067201) (lf 2483101701)) (node (lf 963857191877664914) (lf 121510330671253) (lf 3383707) (lf 963857191877664914)) (node (lf 8412490009117514285188) (lf 107598678076773038304280612) (lf 116561655005256) (lf 8412490009117514285188)) (node (lf 31339772698647) (lf 2056439) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 110512261243017) (lf 9445602264933595545760) (lf 3277079) (lf 110512261243017)) (node (lf 120407060603027) (lf 712777) (lf 105563585773596) (lf 120407060603027)) (node (lf 89464347826477860678565896) (lf 9076843046387410583718) (lf 139652339056726) (lf 89464347826477860678565896)) (node (lf 66524279136297) (lf 8523800679) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 5435957257) (lf 15436677319) (lf 3408193) (lf 5435957257)) (node (lf 14966579351) (lf 14967087323) (lf 136350717116456) (lf 14966579351)) (node (lf 11879702695) (lf 136904835915945) (lf 11879702695) (lf 11879702695)) (node (lf 136902151184553) (lf 113643749955258445950943288) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 10268876933) (lf 14832738501) (lf 3391845) (lf 10268876933)) (node (lf 15235113123) (lf 8523604055) (lf 1490998) (lf 15235113123)) (node (lf 3691405331) (lf 15906726117) (lf 3691405331) (lf 3691405331)) (node (lf 12685107373) (lf 17248788669) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 13221666949) (lf 9371810785588751483038) (lf 3195139) (lf 13221666949)) (node (lf 6789122479188201341064) (lf 990909030104334484) (lf 92369177608216) (lf 6789122479188201341064)) (node (lf 10847144907794660253730) (lf 128108474425509) (lf 1638472) (lf 10847144907794660253730)) (node (lf 93696104730989123407855654) (lf 2056419) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 918820095555379332) (lf 117111747322053) (lf 3260711) (lf 918820095555379332)) (node (lf 1286173) (lf 696393) (lf 126454307012636) (lf 1286173)) (node (lf 8560118009301034107016) (lf 57731273498665) (lf 1884262) (lf 8560118009301034107016)) (node (lf 12416639129) (lf 7986667575) (lf 12416639129) (lf 12416639129))) (node (node (lf 11879587985) (lf 128106595147973) (lf 3522881) (lf 11879587985)) (node (lf 4362346525) (lf 14967070875) (lf 116559775957036) (lf 4362346525)) (node (lf 12819226791) (lf 128108474212521) (lf 12819226791) (lf 12819226791)) (node (lf 34638710399003) (lf 140754200477880) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 14295408773) (lf 5436448785) (lf 3539303) (lf 14295408773)) (node (lf 11342749859) (lf 778273) (lf 116560715481146) (lf 11342749859)) (node (lf 1466515) (lf 15906480301) (lf 1466515) (lf 1466515)) (node (lf 1581245) (lf 140753327849660) (lf 1581245) (lf 1581245))))) (node (node (node (node (lf 1204357) (lf 1564735) (lf 9445881521099734106302) (lf 1204357)) (node (lf 87421443301523) (lf 14295916691) (lf 3408249) (lf 87421443301523)) (node (lf 11342749829) (lf 15504023779) (lf 136351925076026) (lf 11342749829)) (node (lf 12416491669) (lf 1007733) (lf 12416491669) (lf 12416491669))) (node (node (lf 40133315338245) (lf 96718788228421268288241712) (lf 3547567) (lf 40133315338245)) (node (lf 828750302635262088) (lf 999917328870719638) (lf 117657945423896) (lf 828750302635262088)) (node (lf 819750800968704162) (lf 1062975421309026468) (lf 1736788) (lf 819750800968704162)) (node (lf 9076653869361651925142) (lf 1728691) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1302673) (lf 125908377182341) (lf 3391789) (lf 1302673)) (node (lf 10805829783) (lf 598041) (lf 105564391079976) (lf 10805829783)) (node (lf 1053937981860438178) (lf 66527500738601) (lf 139654620758136) (lf 1053937981860438178)) (node (lf 136901614297241) (lf 17114783975) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 7748434236364146507923) (lf 1044949476249747592) (lf 3195211) (lf 7748434236364146507923)) (node (lf 864779649745649808) (lf 14832853149) (lf 102266795671606) (lf 864779649745649808)) (node (lf 35737416605713) (lf 15906726059) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224218816401005428890) (lf 2089211) (lf 9224218816401005428890) (lf 9224218816401005428890)))) (node (node (node (lf 1089541) (lf 69823350956079) (lf 8658083905) (lf 1089541)) (node (lf 118209782161559) (lf 1744981) (lf 3219847) (lf 118209782161559)) (node (lf 15369347237) (lf 15504007331) (lf 117660629778496) (lf 15369347237)) (node (lf 101167016476820) (lf 974899) (lf 101167016476820) (lf 101167016476820))) (node (node (lf 110511187370117) (lf 96718788228420168508112928) (lf 3260687) (lf 110511187370117)) (node (lf 10404224882845128286226) (lf 712789) (lf 94568469331996) (lf 10404224882845128286226)) (node (lf 89464347826477860678582308) (lf 108203214755541699262988326) (lf 126458199326806) (lf 89464347826477860678582308)) (node (lf 35737953558569) (lf 8523817079) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 1187857) (lf 179226167279687) (lf 3522871) (lf 1187857)) (node (lf 12819095707) (lf 6376087579) (lf 125355600674856) (lf 12819095707)) (node (lf 130304812916909) (lf 128108608659657) (lf 130304812916909) (lf 130304812916909)) (node (lf 12416524441) (lf 16577781943) (lf 12416524441) (lf 12416524441))) (node (node (lf 14295408787) (lf 15705260236) (lf 3408225) (lf 14295408787)) (node (lf 11476983971) (lf 995415378645057692) (lf 117659958689846) (lf 11476983971)) (node (lf 1466419) (lf 1941613) (lf 1466419) (lf 1466419)) (node (lf 35738222026781) (lf 16846250171) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 4630585349) (lf 140200686117047) (lf 141304358969537) (lf 4630585349)) (node (lf 1253401) (lf 120960574963908) (lf 3441023) (lf 1253401)) (node (lf 1368103) (lf 107598382910851810972958756) (lf 117661166649416) (lf 1368103)) (node (lf 34638307581975) (lf 2023651) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 900812294115631236) (lf 9445602263833815416992) (lf 3293463) (lf 900812294115631236)) (node (lf 102815008776339) (lf 991319) (lf 109961632350236) (lf 102815008776339)) (node (lf 6789194545579406164104) (lf 9076870067985174806694) (lf 126459138850916) (lf 6789194545579406164104)) (node (lf 35737953443865) (lf 8523800663) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 82209907429036952849055752) (lf 15436792007) (lf 3440961) (lf 82209907429036952849055752)) (node (lf 14966841503) (lf 14832853203) (lf 100067101294636) (lf 14966841503)) (node (lf 12819243183) (lf 128108608430249) (lf 12819243183) (lf 12819243183)) (node (lf 136902151184537) (lf 141303956299961) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 117108257235077) (lf 15906480325) (lf 3359079) (lf 117108257235077)) (node (lf 8338730055520019054755) (lf 8523603999) (lf 136351656640566) (lf 8338730055520019054755)) (node (lf 1499315) (lf 15906726061) (lf 1499315) (lf 1499315)) (node (lf 12685107357) (lf 140754267504828) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 13221798021) (lf 9371810785588483047582) (lf 3219847) (lf 13221798021)) (node (lf 720660063086346376) (lf 120960574849172) (lf 100065759117336) (lf 720660063086346376)) (node (lf 100616656707747) (lf 128108474179749) (lf 136352864600136) (lf 100616656707747)) (node (lf 93696104730989123407855638) (lf 2056403) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 918828891648401540) (lf 125908377215173) (lf 3309863) (lf 918828891648401540)) (node (lf 85835946946058649289785356) (lf 991317) (lf 1277980) (lf 85835946946058649289785356)) (node (lf 32438747504683) (lf 66527500755017) (lf 136354877866086) (lf 32438747504683)) (node (lf 16711622839) (lf 17114800375) (lf 16711622839) (lf 16711622839))) (node (node (lf 14027202705) (lf 110514274869385) (lf 3547567) (lf 14027202705)) (node (lf 4362346521) (lf 14698569883) (lf 117659287601196) (lf 4362346521)) (node (lf 16040583343) (lf 136904835670185) (lf 16040583343) (lf 16040583343)) (node (lf 94905178124558541550665770) (lf 136905708339384) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1237015) (lf 14027423888) (lf 3285391) (lf 1237015)) (node (lf 125905424130211) (lf 12987084340327048937504) (lf 117660227125306) (lf 125905424130211)) (node (lf 12550856883) (lf 1067481769849749676) (lf 12550856883) (lf 12550856883)) (node (lf 12953559213) (lf 2089087) (lf 12953559213) (lf 12953559213))))))
set_option maxRecDepth 65536 in
private def p2478404 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d42a4c0fd0019 0x152e0c5818d00d2 0xcec29e454d8736 0x8fc14b454f8a72) (w 0x154e15b85208aa3 0x129e15b82c9094d 0x155615b82c50a2d 0x322abc0690019)) (q (w 0x41c006455981d6 0xfda2aec0fd0ab7 0xba4137455f83fa 0x109c22e456185ca) (w 0x159624584568ac7 0x1e003800b0229 0x114c08ac4950891 0x464112819d0acf))) (q (q (w 0x15a61dd81af02ca 0xf6a23bc49508ed 0x124422a43db837e 0x15b6213848c8ad7) (w 0xa92070c0e10099 0x1254229456f8506 0x15ce14283a88ae3 0x112a2bac37904dd)) (q (w 0x15de24b844b8916 0x320c1c1830019 0x322bcc06f00fa 0x322bdc1030226) (w 0x15fe0be857d82f6 0x12222c0c2870019 0xfb41d445838916 0x161e0bb81a68b0b)))) (q (q (q (w 0x113a2c4c4950925 0x122c23c4427884e 0x11e62b88492889f 0x124e0be806f0319) (w 0xf7a2b8c2830555 0xc7c14d458b83a6 0x11c62398470863f 0x1582239c2eb07f1)) (q (w 0xfdc1fc858d86ee 0x16461e183dc8b1f 0x15a22c9c01f0491 0x11e411545698412) (w 0x6fc1e283dc8b2b 0x15d61ba85748b2f 0x46c21a847f0879 0x46e00180010106))) (q (q (w 0xd740e781090271 0x74c0e784d4887b 0x72c0e784c68b33 0x167603c80a28b37) (w 0xf822cfc28700cd 0x10441ea45a18832 0x150a2d1c3ab0676 0x15ac21d45a586be)) (q (w 0x169e2ce850c8ad7 0x5f42d4c0690319 0x28a2d6c00d0b57 0x111a2d7c55d00d2) (w 0x123c21c44478922 0x15b41ea45b18866 0xfa42b0445d88ba 0x92a2b6c3f707fa))))) (q (q (q (q (w 0x92e133826504e6 0x10fc0428421086d 0x12242d1811d056e 0x10441168457084a) (w 0x6640cb80030002 0x1532001c11b032a 0xf841ef80a50462 0x62a08dc1cf06be)) (q (w 0x3f40c5411d82f6 0x65e0e7854a832b 0x65a0ccc1fd0a21 0x6660cc82318afe) (w 0x662139c49108e9 0x7f40cb4199801e 0x142c212c57f0843 0x10fe064804c886f))) (q (q (w 0x68e08f81810345 0x62a23ac5b10109 0xcec18c448982ee 0x80c0c5450b8606) (w 0x1536082857f0a97 0x47e08f81810351 0x12a22d8c23f0649 0x4f20ccc0230332)) (q (w 0x5b22d7c1cf0b5e 0x39a2d9c13902aa 0x62404e816d0096 0x2f42bf81970b66) (w 0x6642d781cf0446 0x3c010804f00fe 0xf041e182568313 0x3c2a681888333)))) (q (q (q (w 0x169428e4189839e 0x149a0c4c0270312 0x73c2ce8257857e 0x9441e682aa8a9b) (w 0x1fc010854c8b4b 0x1a40c741898312 0x16be0cc83de8a9b 0x5b22b5c56b045d)) (q (w 0xc8c0c58155029e 0x92c0848139027a 0x15fc1ef83970332 0x48c09c414f83a2) (w 0x8c0c484a88273 0x626248843a82db 0x6420ccc1010a95 0x1246101824b8202))) (q (q (w 0x5b6012816d09a5 0x152e09d80e90279 0x2c416882cd0521 0x214219841f0872) (w 0x4c00b80010562 0xa460b680230082 0x8241588475015d 0x108c22a8001045a)) (q (w 0x1041d6829108d6 0x5b402980510046 0xa461d682908563 0xb3616782cd05fd) (w 0x107c21982b70109 0x416680b10872 0xfa41f5826e859f 0x167408d814e85a3)))))) (q (q (q (q (q (w 0x12dc260811b86be 0x8140cb42ff839e 0xbfe17f81978afe 0x1440118041059d) (w 0x108c237816d00aa 0x12d2167c29108d6 0xb3c2bf84110842 0xbfc0e7859d0972)) (q (w 0x13c013807f02da 0x65a167c00f0042 0x1572167c2cf001e 0x7440c6818b00da) (w 0x2ba17fc57f040a 0x8bc116843903ba 0x108c2198455083e 0xa44158846b0106))) (q (q (w 0x14401180410002 0x62a057c16d00a6 0xac62bf81dd8aba 0xac4036c06d0319) (w 0x5b424d82050afe 0xac601182cf001e 0x167c2ae82050321 0x15fc05784a500f6)) (q (w 0xac40e484a1035a 0x5b424d82ff0956 0xb3c007807f0152 0x72425084110046) (w 0x126c17f84ab0562 0x5b4011800f059e 0xac6039809e8393 0x2c4211846f0599)))) (q (q (q (w 0x107c148843908d6 0xa462cc80a28163 0x31414f823d007d 0x340c8810105d6) (w 0x1274038857f0b3e 0x3c03f80a9095a 0x1124001819c807f 0x5c411f8429099e)) (q (w 0x131414f84530412 0x7ac0fb80c3045e 0x6f426183b3007e 0x2bc265859d0562) (w 0x14402780430082 0x12b4038829100a6 0x1324011849d02da 0x9403f81c9004e))) (q (q (w 0x2c421940038042 0x6cc2ce80830996 0x1040008003035a 0x1c4148805500a2) (w 0x8c24e816d095a 0x84012807f0392 0x166c071809c8003 0x2001c071098e)) (q (w 0x1c414880030822 0x5b40e484ad093a 0x1fc01280230042 0xe2b580be8003) (w 0x73c2ce835f029d 0x1474111807f0a86 0x1060e7811a807f 0x10dc02084250a25))))) (q (q (q (q (w 0x84007807f007e 0x100a013c027009e 0xa0c14c403f85ea 0x10e03982eb0083) (w 0x9a027c1810305 0x68c2764083857e 0xc11581b3040e 0x2fc21d842308aa)) (q (w 0x20c25c800d0822 0x14c02880130022 0x28c03480270002 0x8403f81cf0b3a) (w 0x7ac1184001801e 0x3c0cb800f0002 0xafc21285a68003 0x3c0138001039e))) (q (q (w 0x8c254807f0042 0xe23382688003 0x134a007c23f0641 0x67a000c0250002) (w 0x100a008c3b90426 0x77a009c38f0722 0xb7417d402387c6 0x944155402581a2)) (q (w 0x9041324027811e 0x1dc14d4051805e 0x42c123832480a7 0x20e122826e80ef) (w 0xa7204ec1fd07f1 0x9bc2b080a9850a 0x132057c37506f2 0xd9c13740b180ba)))) (q (q (q (w 0x2a617280a8817f 0x30e19e8119025d 0x3461dd81190339 0x46e1cf823d052d) (w 0xf620a7c1ed044d 0x23c155416d86b2 0x15120c1c39f072a 0x9cc220419787ce)) (q (w 0x72623482688347 0x6420efc5650885 0x122c2214231821e 0x77e0ef8134848b) (w 0x632134c35307b1 0x632148c20500f6 0xf72158c1fd00f2 0xef40cf42cf83b2))) (q (q (w 0xd413240818102 0xe9c14d426586be 0x5dc0c742dd831e 0xc8616a82fa85ff) (w 0x6a40d3815d087d 0x107e1758298875b 0x1682210c1d107bd 0x68c18a4423839a)) (q (w 0x68e181833d0186 0x161a0f4c14703d1 0x7d40c84425837e 0x15740c741f582f2) (w 0xf613d803c8853 0x9ee29a83bd09f1 0xef62a083bb09f1 0xaac156828905f5))))))) (q (q (q (q (q (q (w 0x10e62418462886f 0x146a21dc07f0551 0x134221fc4c90682 0xcfe21f834b067e) (w 0xb5e16b82d50549 0x13fa21fc08b0551 0xcba220c50905ea 0x11fc21742a38546)) (q (w 0xf3412882ac885f 0xa9c1cc82ac8887 0x1240238220854f 0x3c607883a8808f) (w 0x8861f7814503c5 0x2461e88091034d 0x3da156c3ef03c5 0x125422840f78616))) (q (q (w 0x1620e800487df 0x154a20ec42f0089 0x5ec0cc442f857e 0x10961e284248333) (w 0x10f2224c3ab0a15 0x5c4008443d806a 0x11460bd84908023 0x15a2231c3b10b45)) (q (w 0x104c2a2446783da 0x116216804488d3 0xb4a02bc43100ad 0x11ea169c49508da) (w 0x120402b442d8902 0x10c622f844480af 0x12222c48f08c1 0x123c0014005891e)))) (q (q (q (w 0x117e24184648007 0x32230c17108cd 0xe9c14e40b98172 0x21c05b806688cb) (w 0xa72033c185050e 0xea2043c27904ee 0xf3412a40b78612 0x9ba13bc2a70552)) (q (w 0x6720c2c1850442 0x3ec09a42218772 0x7bc0f984d8826b 0xf041e1852e88cf) (w 0x12bc0f684b288d7 0x734288446788ce 0x11be20c851088db 0xfa41f5837d04dd))) (q (q (w 0x12a223ac3f907fa 0x11fe293847b8582 0xa920a7c165029d 0x110400944818746) (w 0x120e16085268883 0x62a036c17d00d9 0x9ba245c17b0202 0x12461be848f86ee)) (q (w 0x46419e8303065d 0xd4c1ef44958776 0xfe1db803e8937 0xf7a244c1bf0911) (w 0x6fc1ef449d86b2 0x12b61f1803e8943 0xc52094c15d0251 0x82c01f415d81f6))))) (q (q (q (q (w 0x165c27a403f87c6 0x83c1088044862b 0x8461db8532841f 0xf8c17b82150805) (w 0xb8417982d2842b 0xffc20d42818502 0xb8620a854485a7 0xbce271837b0a71)) (q (w 0xdee1018205095d 0x6440c9817703b5 0x5dc0dd818c83b7 0x53e105814e882b) (w 0x5609780150265 0x4ce0f780dd0451 0x136a097c0f9025d 0x81425f44b388ea))) (q (q (w 0xf52263c3f9096b 0x37c11444db871a 0x13fe178840289f3 0x572284c30b0019) (w 0x2b4140415d860a 0x12b42bb8080815b 0xbfa040c21302e2 0xf142504281837e)) (q (w 0xc161e1849c85ff 0x7d21edc3c507b5 0x1114215449d80f2 0xb2415f802b0476) (w 0x12015c25b002e 0x6a20b9c17302ea 0x57212dc177037a 0x7041ee415d86e2)))) (q (q (q (w 0x103c27c41c1878a 0x564077814686e3 0x51e1e1856e81df 0x320acc35f0841) (w 0xe9c14c4421848e 0x77e0ef822e8857 0x111603f82f104ed 0x64a250c3070669)) (q (w 0x5ec21044ad83fa 0xb760c782dd02fa 0x6fc0c683f507b9 0x64a210c3c502ee) (w 0x13e60be817b0ab6 0x8b2285c4570449 0x11d229ac0d10ace 0x155a2a0c56d0b1a))) (q (q (w 0xfac2ba455380ea 0x10560fe84148ab7 0x9a22b2c26d06fd 0xb941fc42698782) (w 0x904029456987d6 0x15b617282988ad7 0x6322c3c30d0751 0xa0c14b458d80e2)) (q (w 0x166e102818c8b33 0x10dc1d380d70121 0x32048c2a70556 0x18404942a780ea) (w 0x18615582a501aa 0x32049c1b307a9 0xd7c1ef4437821a 0xefc20b83dc8b3f)))))) (q (q (q (q (q (w 0xd6e1ad83de882f 0xa622cfc3c30b3d 0x15c403080d50642 0x168614183c3028e) (w 0x126a20bc1cd082d 0x11e41b8449b8782 0x4641c9832c8b47 0xd041ea432d81a2)) (q (w 0x31c05143b18762 0x70c09c45a7814e 0x15062a084d88273 0x16a20f0c1f103c1) (w 0x4720f8c17d0396 0x157409c411d8206 0x15761aa83de8273 0x3fe08580ff0019))) (q (q (w 0x42e26582af0999 0x6060c081250351 0x144a066c0cd0129 0x7e40fe85070416) (w 0x16a60fc818a8a0f 0x16ce16082b90a41 0x4aa2dac1b109e9 0xbfc27a412b8a96)) (q (w 0x11bc254835f0362 0x152e1df85448363 0x6c40d6835f07c1 0x5e40fc81e4835b) (w 0x5ec0ca41b187da 0x19603280cc832b 0xa6c14c82750491 0x104c1df83dc819b)))) (q (q (q (w 0x6a406981a4877f 0xf861d382a481a7 0xbb610082ed07f9 0x12821fec37507ed) (w 0x48e09183cf06a2 0x35e06b82db05f5 0xfda16dc2e5091d 0x8fc14d448f86ee)) (q (w 0x166e0e9859a8943 0x63a039c073083d 0x141220fc075020e 0x57c1b645b783f2) (w 0x56e1ca839702b6 0x5b2033c06b00cd 0x1244271406b8786 0xfe207803e82db))) (q (q (w 0x2b20e2c1c50ab9 0xecc04940ad87ca 0xdb60d785348127 0x712196c3bb0659) (w 0xf4401341c5879e 0x4d61a48134804f 0x125c1a4c01301a1 0xcbc23e844f084e)) (q (w 0xc0c1dc8119067a 0xeee122850a872f 0x83410583ed09cd 0x10fe145843e87cb) (w 0x1192156c3670559 0x5e40c64367848e 0x8861098220889f 0x9e61fb827907f1))))) (q (q (q (q (w 0x672285c41307ce 0x66a0cec393071a 0x8820cdc1a1071e 0x4640cd41a182e2) (w 0xe3624083368443 0x4ca1c7c1f90319 0x6f40c643938412 0x1d40c9448182ee)) (q (w 0x40c08985808a6b 0x74c2c582dd063e 0x1c4240431f80f2 0x7641ef455d840a) (w 0x6a22dcc3550782 0xd4c28e41a982fe 0x16c02f813a8b77 0xa5c00e829880b7))) (q (q (w 0x4ee1418550803b 0xea214bc34b0a39 0xd1c28c45518616 0xa2c1d4434b8696) (w 0xb9e17383f88b7b 0xc1c11f80af001d 0x14e41a2851c801f 0x1dc02783a8815f)) (q (w 0xc9a1a2c351060e 0xd7c12a45bf86ea 0xedc277435586aa 0x13ca13dc27b0772) (w 0xef61de83b50772 0xad629082b50a29 0xad415782bd0a2d 0x13be02480e6856b)))) (q (q (q (w 0xc9a070c0e501c1 0x14a072c2470222 0x8442a34053848e 0x14ac1db85208223) (w 0x14ae1f485868423 0x151e0c781070199 0xfa2c3c101086d 0xfa2e0c13308f2)) (q (w 0x139428281650b2a 0x103c283820303f2 0x154c1c7450783d6 0x6061e781808b2b) (w 0x136626f803f09b1 0x8b226fc52b04dd 0x116022820f02c6 0x12020b1c20b0265))) (q (q (w 0x8ba107c1f90aa6 0x69a2e1c1b902ca 0x4a60bf81a90252 0x12e40cc81f309b9) (w 0x1a403a8079001a 0x12022e2c1eb031a 0x157425f45c783f2 0x324277821c8b93)) (q (w 0x100c17e82288193 0x121424685890ac6 0x7cc2e142fd881e 0x27a2e5c0dd09df) (w 0xb5412f82fb0196 0x95415482990536 0x23c1e885710506 0x28402c83ac813f)))))))) (q (q (q (q (q (q (q (w 0x1661e8808f0146 0x10ba017c02f009d 0x141a027c17700b2 0x634260853301ba) (w 0x13540bb855d00b2 0x16a2027c1bd009e 0x23c09481a901d2 0x10bc094c17f07a2)) (q (w 0x14a20d4c32b037a 0x17362998571855e 0x6f419581290352 0x118c19285228353) (w 0x29417e826104be 0x3407980e90192 0x1d412d81a70b8a 0x82c0bb855d00d2))) (q (q (w 0x132c27e81b907c6 0x23c0488255057e 0x1716217832b07a2 0x91419e80fb0261) (w 0x8ac19284570a76 0x594010826104be 0x139423380dd014a 0x45c07980e90192)) (q (w 0x96c0d381990982 0x9540bb85530aba 0xcac1e8808f0122 0x141410584d5081e) (w 0x6a40de804f0b8a 0x8415785328043 0x13c0de85c50a52 0xadc29840218352)))) (q (q (q (w 0x3ce15b84cc809f 0x84195809f009d 0x1302098c02100f2 0x6342ae850701ba) (w 0x27c29981770353 0x4c426a80790656 0x952010c1bd0042 0x24402c80a3005e)) (q (w 0x143a017c3d1011e 0x6f4195802f056e 0x143204fc0210a26 0x842898079057e) (w 0x35c0f24021813e 0x5fc0138443004a 0x3c2964025811e 0x9440c18024804f))) (q (q (w 0x3742e184d8804b 0x63425f81eb0406 0x6f40bb840f0aba 0x158c0bb81bd00b2) (w 0x171c242848d0b12 0xce41a38026813f 0x11e40a740278a2e 0x13f429084dd007e)) (q (w 0x9c29740d7881e 0xb140dc82b707aa 0x14b41a7800e804f 0x162401f852f0a2e) (w 0x1414105813308a6 0x80c06b80270756 0x6e415f85c9031a 0x6f40bb840f058a))))) (q (q (q (q (w 0x27c0bb81bd00b2 0x3ca007c0210b8e 0x3c0bb81bd00b2 0x1454012842e801f) (w 0x7e415f82c50a4a 0x12f40b18502804b 0x6040064027881e 0x66406b809f811e)) (q (w 0x9415f800d0a4a 0x1d403c81bd0372 0x96007802100d2 0x1d403c809f0215) (w 0x9426881bd00d2 0xa32007c021001e 0x961d481e705be 0x2418780eb013e))) (q (q (w 0x7e41f6818b0016 0x6f40bb83cf041e 0x1640c085528013 0x6f40bb8059811e) (w 0x6a206bc5cd013f 0x27c29980d700f2 0x14fc26a8177037a 0x3e2888021001e)) (q (w 0xf140e3808f0121 0x3b407580248043 0xfb4094800b0912 0x71c004820f03f2) (w 0xad2004c177078a 0x154a005c2550042 0x27c15a40258332 0x292048c00f0016)))) (q (q (q (w 0x8421282610192 0x8617f81c7011e 0x8429882af0a4d 0x3c2ae80090122) (w 0x29c13180368013 0x69410e80c90092 0xa1c00680e901a6 0x63c14f8299003e)) (q (w 0xbfc03c8421071e 0x15741e281c702ee 0x2600780090043 0x3e03480890145) (w 0x23c017811f054d 0xadc2b8402f8386 0x3c01780378a62 0xda017c0090386))) (q (q (w 0x1522017c02f07a2 0xde03c818f083e 0x5dc04f800f056a 0xd5c09c408f8386) (w 0x3c01b802f011e 0xbe0bb80090386 0x3408f80990851 0xbc01681770386)) (q (w 0xeb4050408f8012 0x70c04780690112 0x24017803102ee 0xf4401a82b48063) (w 0xc6004802f0062 0x3f408485810199 0xd40168079031e 0x70c01780310113)))))) (q (q (q (q (q (w 0xda017c1770012 0x5dc0e18089001e 0x5640e2800a801f 0x24007802f078a) (w 0x7c14d40098a8a 0x4bc0c8400b819a 0xdb422b816f048a 0x52017c119045a)) (q (w 0x10d40b9841d02d2 0xe0c17b80850866 0x88419681750026 0x454207811901a2) (w 0x10c4242858908ee 0x82c2734015891a 0x80c1184031841a 0xd041068014811f))) (q (q (w 0x4542c48348802b 0x2660bc85848123 0x64418080f90631 0xa8a052c1790132) (w 0xd040488221033a 0x32623b81150232 0xcfc29f83430a3d 0x103c2058512819b)) (q (w 0x1c40fb844e81a7 0x3a60bc838e81af 0x3ce0d781b909ed 0x3cc27481b50a25) (w 0x3f60d784f481e7 0x1562085c1d301d1 0x62c0f1806900ea 0x5940f98226823f)))) (q (q (q (w 0x5a406d822c8253 0x4be2b381a081b7 0xf82098c1790b29 0x2427a41398736) (w 0xbc41c0838c82c7 0x45c1c880130802 0x4e1e6819b033e 0x10da00ac0150761)) (q (w 0x1fc009416988a2 0x67a009c2510886 0x5be0b783a70876 0x4e2c481150025) (w 0x113a0b9c2570a85 0x5cc0fd807103a6 0x5ec00c800c82eb 0x64c036818d0146))) (q (q (w 0x1fc102807103a6 0x100c24c84270022 0x103c0ba850507c6 0x5cc0b181af041a) (w 0x1c40e9818c8033 0x606038859a80db 0x138a0c1c3c302de 0x5ec0068199821a)) (q (w 0x1c40e9806d0326 0x454229814f040a 0x8341e1843f0306 0x5d42828531035e) (w 0x103c00c82f105ea 0x100a00cc17302c6 0x1b61f181a10aee 0x12fa0bac1d307b9))))) (q (q (q (q (w 0x33c05d40198032 0xea40f181e70512 0x4c40c580ed01d6 0x2ee1f6817903f2) (w 0x5e42718025071d 0x114c282812903a6 0x83408c809100da 0x16ec1ef4025835e)) (q (w 0x14f40e982bd0782 0x96293840f004a 0x1b6282812f0265 0x74c1e1843f0176) (w 0x2f420781190a62 0xbd417881af041a 0x14f415e85ba8123 0x24423581d307be))) (q (q (w 0x58c293802505ea 0x144426981730032 0x961a383d48033 0x541d880c90909) (w 0x13aa00ac20d081e 0x1e414d823f058a 0xc409984e68123 0x112427940bb881e)) (q (w 0x127405280f9079a 0x13bc26b82030176 0x1234243856304e6 0x244278834707aa) (w 0x1e406e829b0472 0x10c141840f0962 0x32602184be8177 0x138404183cd0a55)))) (q (q (q (w 0xa6414d823105ca 0x8a40f580790afe 0x103c24685630252 0x33e141805301ba) (w 0x1e414d823f052d 0x32414180cf07aa 0x2ec1068097002a 0x56c10f40cf881e)) (q (w 0x340c2826f00ce 0x114424e80a5021a 0x138401383470922 0x137a013c0790a6e) (w 0x9c1e6850502f2 0xa6c17282e90472 0x8a40f580790532 0x158c13981330252))) (q (q (w 0xa0c207848d090e 0x9e06e80f30086 0x2342b782e505f5 0xf342d282510532) (w 0xd2c1a3853700f2 0x324067802707aa 0x25c05d820d002a 0x3cc00c8283081e)) (q (w 0x16dc01740158012 0x1392013c16508c2 0x14fc0668027011e 0x8fc2bf80b7079a) (w 0x15841f4829b00a6 0x23614180790532 0x19c01e8049043d 0x5a408681e302a6))))))) (q (q (q (q (q (q (w 0x1e424e8179028a 0x1b4101856107d2 0x80c248802f02c2 0x46419e802709ca) (w 0x13dc10680f3081e 0xb9426080dd00f2 0x162427f816e804f 0xf8c0998453022a)) (q (w 0xc3429580990a0a 0x14ec013853f079a 0x37414c8561011a 0x13dc260820d00f2) (w 0x3cc0218283081e 0xa0c04884f0804f 0xbdc22f8044805f 0xcbc06d8403049e))) (q (q (w 0x3742168453092e 0x12fc22681150896 0x4641a080d1058a 0x2da01ec20d081e) (w 0xfa428d83cd0afe 0xa6c1728083047e 0x14c16280790532 0xb1428c40458506)) (q (w 0x5ec006824100a7 0xba4137852b02fa 0xf3414c829b05ca 0xf4022853700f2) (w 0xe241c583ab005e 0x3cc0138015070e 0x10c14182a10012 0x3200ac4d30032)))) (q (q (q (w 0x540274027803e 0xbe20785c0802b 0x15f200ac0150a85 0x64c249818d003e) (w 0x5d4020829b07ea 0xf0c141807903a6 0xf600a8019003f 0x602022c0790215)) (q (w 0x53a033c073074e 0xbc24c84af0ac6 0x1b62078531007e 0x11440c98493086d) (w 0x1b403c81d30406 0x114282803100ce 0xf400a80190012 0x56269800901fa))) (q (q (w 0x144200cc4450805 0xe2418d4015802a 0x354190403d862e 0x8fc12a81470556) (w 0x1161e180410536 0x19e06e81f30451 0x6541c7841f0aad 0x1b60e781f902f2)) (q (w 0x9da046c5350afd 0xa2c04580a3006a 0x1632034c1cf00d2 0x73c27c808f839e) (w 0x62a038c20500e2 0x41c2d6408d811a 0x2360e78195011a 0x15a048c1b30a85))))) (q (q (q (q (w 0xec13e800102ce 0x10d40018005083a 0x5040a180850866 0x8c10a80ab027e) (w 0x1624056801103c2 0x114c22c811507de 0xf8c0b8802f0266 0x130428284e501ba)) (q (w 0x8140fc8203057e 0x5404b808d03d6 0x58c048820d01a6 0x118c29240018a22) (w 0xbc421e80130a46 0x16240d08403022e 0x4cc17e8453022a 0x7e425c84fd07c6))) (q (q (w 0x145404681eb040a 0x8340d982c5085e 0x34c000850d0a52 0x12ea000c163002a) (w 0x1472001c4b70b3e 0xabc15e85310b3e 0x6000801503b2 0x12402f812b00b5)) (q (w 0xd542d7400584fe 0x600085268027 0x29c2d3805d01cd 0x99c11e80048047) (w 0x76401a835f04ca 0x11cc1d0808e800b 0x119a01dc2050836 0x4141d3817900e6)))) (q (q (q (w 0x1e40e78193031a 0x22c2be405783d6 0x29c050802d0112 0x151a016c1cf00f2) (w 0xbea02dc18f0212 0x73c01b405d8196 0x954198813c80bf 0x41c2b58023026e)) (q (w 0x4e4154800d0136 0x1a402f839b02f6 0xa64172802d00ba 0x73c03c82830086) (w 0x14cc01785048047 0x83401d84bf0aaa 0x3a4011800909ea 0x403c8015039e))) (q (q (w 0x67c0088440805b 0x8a422981150b12 0x1674053807f01b2 0x834207802d006a) (w 0x8c004805709ea 0x1e400a81cf01d2 0x2427a80910002 0xb601785308047)) (q (w 0x1e401b828700b5 0x2c1fa8192806b 0xe9c167835b0532 0x1403c80350736) (w 0x8c0ec85b90026 0x600080150012 0x1442002c2850ad9 0xc242df40018002)))))) (q (q (q (q (q (w 0x8e0be854c8027 0x32000c0010a89 0x44c0c940358a6a 0x3201bc00d00ea) (w 0xe9c0bd800b0ad6 0x1e42d58193031a 0xc8c12185088077 0xfea021c3590652)) (q (w 0x6fc0c6405786fa 0x4254405b82ee 0x17e08784e280bb 0x172034c10109c5) (w 0x1761ff82230582 0x150a039c1790b51 0x1fc1104075857e 0x4340fa4085884e))) (q (q (w 0x9e416c80be8113 0x6c40f183f907ee 0x81c01883ed02f2 0x6f408f8480811f) (w 0x2460bf83ed03f2 0xba04dc31305e5 0xf3c1a2402f8416 0xb6105802c8143)) (q (w 0x78c00d80630ab1 0xfb40fc807301d2 0x81c01881b102f2 0xdac07a831080c7) (w 0x14c402c853c80e7 0x127a02cc1770952 0x13d2051c1d3037e 0xedc1da80a300b2)))) (q (q (q (w 0x13da02cc05d0772 0x12ac088853f013e 0x1741da83b900b2 0xed4000405987fe) (w 0x842051c3ff0446 0x540108525013e 0x1641ff82230146 0x2052c4a9025a)) (q (w 0x28c29f809f0222 0xffc11184a9014a 0x14941da8008813f 0x261ff84cb038a) (w 0x88c004800f0041 0x12a404f805907fe 0x14a400784d48013 0x16404f84a90012))) (q (q (w 0x861dc80008013 0x241ff822309da 0x9ea02cc0590952 0x88c0968015003e) (w 0x12a402c800907fe 0xef42dc84c2802b 0x88c00a80010772 0x56254800907fe)) (q (w 0x12a400a802109ed 0x261ff82230012 0x4541f180190021 0xee427a40158b12) (w 0xae428b401980ba 0xeec09a401f858e 0x5dc148402182ca 0x168c01f4059837e))))) (q (q (q (q (w 0x12fc02c84f4807f 0x103c298802f0102 0x166163851c805f 0x7b401040818012) (w 0xfe105803e8043 0x14c2010c0290041 0x16cc00440298572 0x240db84d2813f)) (q (w 0x7e401785048147 0xbe051809f0012 0x141401f802d0005 0x9640fc820503a2) (w 0x25c01781ad03d6 0x100a001c0810012 0x114c29e8589076a 0xbc426981b706e2))) (q (q (w 0x11fc2cc825d028e 0xbfc2cb835307ea 0x25c040800303d6 0x14141f1820b0012) (w 0x149a016c40f03f2 0xbe01680198032 0xaa403f801109e9 0x9441de840305e2)) (q (w 0x162401782830b42 0x16d41b88453022a 0x82c1f1840f005a 0x25c1ff81f90a0a) (w 0xc1e181eb0012 0xc1e181590102 0x21415440038102 0xe5c24a82f108fa)))) (q (q (q (w 0x1741da853c8023 0x2040df849b0a4e 0x1cc04c40198032 0x23c0bc81e307ae) (w 0x81c031803107ca 0xa4004402d8006 0xfc408d826e805f 0x3b41d483e907d6)) (q (w 0x5dc02d85790506 0xf0c04085970912 0xfe0018019005e 0x14e427a80110a79) (w 0x103c14183c3005a 0x1684128824d0b6a 0xbc01f809707fe 0x4600480190102))) (q (q (w 0x61c1f9806f0085 0xc14035813b008a 0x168412882830022 0x25c00c83ff007e) (w 0x134c040802f0012 0x5641cd81dc8013 0x27c00481d10926 0x562001c0810006)) (q (w 0x20400480030786 0xfea004c5430007 0x1292008c3ed03f2 0xffc111800100ba) (w 0x172000c009075e 0x150a00cc009075e 0x15d429c402d856e 0xfe10184e2805f))))))))) (q (q (q (q (q (q (q (w 0x150c021c1d1077d 0xb6c1fc404589a6 0x104c1f3850b07ee 0x5dc0dd81a480b7) (w 0x18e1f683f880bb 0x8ba035c26b0ac9 0x92a039c0dd03e6 0x9c401e407f82f6)) (q (w 0xac201ec3730296 0x75c20c83dd0736 0xa2c04582aa8103 0x41c03e8192810b) (w 0x22e2498195001a 0xd2047c41907b9 0x5b201ac48b0b0e 0x7fc247409985ca))) (q (q (w 0x7e00f84a8813f 0xd82000c2c10001 0xcac12a40a38656 0x2ae183853c814b) (w 0x153a056c30d0a79 0xcd429e40b78656 0x2fe199853c8177 0xe12064c3370a79)) (q (w 0xf3c29e40cb8656 0x33e1ab853c819b 0x14f2069c3510a79 0xf3429e40d98782) (w 0x39e1e3853c81b7 0x14f2074c34d0a79 0x94429e40ed861e 0x3d6092853c81e7)))) (q (q (q (w 0x14f207ec1210a79 0x9a429e41018b4a 0x286050853c820b 0x18a083c1230a79) (w 0xb242a1410b83f2 0xa0c06d83a8821b 0x4460e582b0821f 0x3208bc2c90951)) (q (w 0x31c058411983e2 0x102058c23502aa 0x1142a2404180f2 0xf4c0ea85110012) (w 0x3cc0424045825a 0x36c0798060810b 0x22603e8088818f 0x2ee06d80f30175))) (q (q (w 0x52010c1b70041 0x82401040158772 0x46e07982a48043 0xa7208fc06f0539) (w 0xe7c00d826f05d2 0xc9a00dc3eb07d2 0xfa41f580830206 0x47a090c55b073a)) (q (w 0x484006826f05d2 0xe742ad83270036 0xfa41f58083073e 0x47e00085108037) (w 0x62c0fe801b032e 0x48600d85270742 0x47a091c01b0a4d 0x47e0cb81230036))))) (q (q (q (q (w 0x48408f81cb08fd 0x4293411f8036 0x48600485108003 0x44c08c82c30951) (w 0x150c0fe811f0206 0x40cb41198246 0x464288401b8036 0x7341ee401b8036)) (q (w 0x6c1ca84190233 0xf4c0cb80030a22 0x136c18c40038036 0x160c22a82730756) (w 0x1e403f401b88ae 0x8ec21c81c8823f 0x36c141811a8247 0x5dc06683a88237))) (q (q (w 0x4962a583a8819b 0xd8a046c1fd0119 0x16ac01b412b81e6 0x7f40454037823a) (w 0x4be1ae85b08117 0xf7201ac5ab0069 0x384053413183ae 0x3860be85bc814f)) (q (w 0x2ee07680fd0175 0x151207ec45d0451 0x2641fb41338012 0x4be185812e8133) (w 0x7a205dc0cf0175 0x12e04a80650096 0x642032c0b10465 0x21e14e80870b26)))) (q (q (q (w 0xa6a04ac3690191 0x29a058c24100fa 0xce0e580790066 0x29e16382c50955) (w 0x3da09ac3e907f9 0x94c05180f5012a 0x20c11f8247001a 0xa142bd8323064e)) (q (w 0xe8c1cc8283050e 0x7f401b408382ee 0x4cc28840378396 0x32409580be812b) (w 0x28e05680db06ca 0x160412980ff025d 0xbba056c283050e 0xea05fc09d04f2))) (q (q (w 0x3201dc1cb03fa 0x3cc06780bb00a2 0xfda028c0db010a 0x21610082ed05a2) (w 0x11629380450115 0x14c2045c3eb05cd 0x11ea05dc2b30b22 0xa2022c045012e)) (q (w 0x23425440c98b22 0x252022c045011b 0x10e02283d30086 0x1c42548045821a) (w 0x22c0b6808480e3 0xeac07e40858402 0xb72045c539016e 0x11425481cf00f2)))))) (q (q (q (q (q (w 0x10c03a40b78212 0x2de05b80758a4e 0x10c2a1800f022d 0x12a40288530819f) (w 0x22c16482b7015e 0xecc0d9820901fa 0xeac03a80cf09ea 0x14140f780b70a72)) (q (w 0x37402185430822 0x10e2888071097e 0x232028c15f0195 0x12a40368043008a) (w 0x5240b54043808a 0x1b60a4837e808b 0x138a038c14d09c5 0x544271407586ee))) (q (q (w 0x2360a284e28117 0x138a05bc45109c5 0x127427140cb88ea 0x3be0a480ee819f) (w 0x138a079c23109c5 0x163c271405b80b6 0x1fe03f84e281eb 0x138a003c149000d)) (q (w 0x224271409f813e 0x3de08f84e28113 0x138a072c0e509c5 0x15c2714035806a) (w 0x1ae0a4806a80af 0x11ea025c1490095 0x95c1ff8095006e 0x1ac05f40ff851e)))) (q (q (q (w 0xd4098839507ee 0x6423680bb0952 0x25405e81fd01fe 0xa3c12b854307fe) (w 0x64236808e806b 0x95c2a183ff012a 0xf0c014406b851e 0xa3c12b854300d6)) (q (w 0x11c0ab80448053 0x38c06b8235046e 0x2140e080290952 0x11bc0fe8035097e) (w 0xffc00c809508da 0xa3c12b85430086 0x1e00380228033 0xa3c12b81750a85))) (q (q (w 0x150c00c854b08d2 0x6623d828f04ae 0x27a011c069004d 0x6642c0402987d2) (w 0x11601f805a806b 0xd603f80350321 0x1161e980450265 0x106401485610195)) (q (w 0x1160228511007e 0x11e23280350539 0x11402dc0190a4d 0x17c04d8326808b) (w 0x1a602184d280bf 0x1ae0be806f01e5 0x1f407283a501e5 0x1fe141810080fb))))) (q (q (q (q (w 0x1542019c0490065 0x1dc056404982f6 0x41c06980ab0142 0x149c040851080ef) (w 0x642a283d30012 0xa0c2504081882e 0x1ee03d84be810b 0x23e19d8341099d)) (q (w 0x33200ac2130029 0x1a04ac28507d6 0x10ac01a40078396 0xe9c01a409f8532) (w 0xbe01783f6806b 0x5dc02e8065034d 0xba402b405d8376 0xe8c149832680af))) (q (q (w 0x286206800880cb 0x150a056c1b900d1 0x2840a740bb808a 0x28e1ba80a2817b) (w 0x151205fc3cb0a89 0x39c2a240cb8792 0x35e10b854481a7 0x1512071c2190a89)) (q (w 0x101c2a240e78436 0x3fe204854481e7 0xbea080c4050a89 0x2cc25f410787fe) (w 0x2d605a84be8167 0x12fa084c2eb097d 0x14407f40c5818a 0x35408340518202)))) (q (q (q (w 0x12ca07fc2ab01ab 0x35408d40998132 0x3b4078407f80fe 0x33605580cc81ab) (w 0x13607380e30099 0x3b603a82d307ed 0x27c174826f07d2 0x241e98223007e)) (q (w 0x3c60008079000a 0xe2c1d580d1099d 0x7cc22980fd022a 0x42404780dd00ce) (w 0xadc298804100fe 0x1400483af0142 0x834078800100f2 0x139c1698062800b))) (q (q (w 0x158c03980bd0212 0xeac1a383d5091a 0x120426184f102ca 0xebc1e980a10446) (w 0x3c400080790012 0xeac0124005800a 0x115c2c18539004b 0x12d403480dd09de)) (q (w 0xebc05080f1000a 0xb2400440058012 0xfe2002c0050952 0x10c002406385a6) (w 0xc4169810a800b 0x42400483d30446 0xa0c02581aa80e7 0xab404380ef0732))))))) (q (q (q (q (q (q (w 0x44059807101d6 0x4241f681b103c6 0x1ec0bb81910902 0x40398505096a) (w 0x45a008c20b040e 0x12a2025c0090902 0x1c600480790596 0x1c402585cb007d)) (q (w 0x1404012848d0ac6 0xebc05084fb098a 0x4410580010012 0x1ce05c826e8097) (w 0x240258091022d 0x234039404b840e 0x374277819900ae 0x158c038819101d6))) (q (q (w 0x6c40f18025091a 0x13c41f681f902f2 0x12c27584c30062 0x81c10680430022) (w 0x400483af0142 0x3b41374011800a 0x241e985790152 0x7e402b80050492)) (q (w 0x88c000808907da 0xc407b81168063 0xc600481f90002 0x115c2c1802500a5) (w 0xebc05080310252 0x1a400880050012 0x3f41d58052804b 0x374169854103de)))) (q (q (q (w 0x40508223015e 0xfc00483af07a6 0xa0c00a84ea8063 0x13ec2648517001e) (w 0xb2416282b70952 0x19c22980010012 0x3f2007c0a10062 0x146427d83ab03de)) (q (w 0xebc05080dd058a 0x9400780090696 0xa62002c011000a 0xe7c031400f80f6) (w 0x241e98223001e 0x1425a80010212 0x1b2000c009015a 0xe9c00e400586ca))) (q (q (w 0x5f400682c10a4e 0x10c0ed400f82f6 0x11a42a14011807e 0x147401084f4802b) (w 0x141406f817700d2 0x341d380b102f2 0xb04293817b02fa 0x1140cc8010803b)) (q (w 0x5ec0be800d0af2 0x88c1608527012e 0x91c08980128023 0x9bc008801d0a72) (w 0xb0429382e905ca 0x3c0bd817d001a 0x4610380f2801f 0x17200ec0b50189))))) (q (q (q (q (w 0xba010c0d7017e 0x9e400240258ad2 0x34c1d4400587ee 0x27a017c3010606) (w 0x2ea018c37b00f2 0x9ba025c28f04ae 0x1d40458023003a 0xc402383fb03b6)) (q (w 0x15c022810900f6 0x8e414d401d807e 0x33c01780f90632 0x9cc1c9850502f2) (w 0x24c24684870ac6 0x1e4240803509ea 0x10441a3801d0952 0x2ec01f80ad0756))) (q (q (w 0x65c29c804b0a4e 0x42402d401d8a22 0x8e0cb8015098e 0x4242548041009d) (w 0x5d2017c02304ae 0x5425485430a96 0xb8c16680c08063 0xac091803900aa)) (q (w 0x11c400b803d02ba 0x6c0c4844704e6 0x13bc0ef845508b6 0x10441a382c5057e) (w 0x7cc01880ad0756 0x59407d802f01ba 0x5e29c8511003a 0x16200dc03f01e9)))) (q (q (q (w 0x44112401d820a 0x9140fc8457000a 0x7423080c30a0a 0x3ec0b281b701be) (w 0x14e40cb80150036 0x150c00a83150a96 0x54011801b03e6 0x65c28882c10a4e)) (q (w 0x1a400b82c9002e 0x2042a140118086 0x13200dc011002f 0x58429382330066) (w 0x72c0da81a3057e 0x157c1b781fd0756 0x8427a82e1032e 0x1a407d82e103fa))) (q (q (w 0x6e00885390036 0x44425683a70015 0x16c00881cb00f2 0x152c1ee400b8036) (w 0x44111854308da 0x45c00dc01105c2 0x4642a1400b8016 0x2c069801105c2)) (q (w 0x28c06a8126803b 0x39c07182f90506 0x158401080f30202 0x2740fe8569000a) (w 0x95c17081970abe 0x4b400580d30022 0x1600e83d300d2 0x1582005c2d500a1)))))) (q (q (q (q (q (w 0xb84002809d0052 0x6c12b81970022 0x2400b8510800b 0x11bc0644011800a) (w 0x242888543039a 0x2600884a9000a 0x5ec25680270535 0x4440038079074e)) (q (w 0x2412b80430396 0x45c00280010a22 0x3fc15240078012 0x95c004401185ae) (w 0xec08b4017851e 0xb4416980988037 0x10414d8275007e 0x1e415b850f0506))) (q (q (w 0x141e980070036 0x1e00b8527022e 0x2400380010009 0x2002c3130003) (w 0x8fc000400786b2 0x5e18580008013 0x200dc31d0001 0xde4000401d848e)) (q (w 0x8e08180008043 0x2013c1130001 0x15d4000402986ea 0xbe08e80008057) (w 0x2018c09b0001 0x4c00040338276 0xd62bd80008027 0x201cc0e90001)))) (q (q (q (w 0x2ac000403b863e 0xe0018000807b 0x2020c0830001 0x3940004043826a) (w 0xde01b8000808b 0x2023c05f0001 0x21400040498092 0x13603b80008097)) (q (w 0x2027c06b0001 0xd9c000405180fa 0x156032800080a7 0x2002c0050049) (w 0x14240004025819a 0xb2405384a28003 0xa0c063804a80af 0x2da02cc4a700ae))) (q (q (w 0x13c1fd800d052a 0x1760188003007e 0x7402980130ac1 0x384024800d0af2) (w 0x14c406d8283021e 0x3615b8003007a 0xf406d80e10069 0x3415b85310006)) (q (w 0x174023400d8a86 0x1200ec031008a 0x11600182e103fa 0x92023c0590a85) (w 0x11c001804d0082 0xf404a826e804b 0x11c01280290042 0xe420c83d88043))))) (q (q (q (q (w 0xf62012c02101b2 0x364012812108d2 0x8601083d30072 0x3401c80d90b15) (w 0x14c2006c05b0042 0x1440004021805a 0x6018801d009e 0x158403780350025)) (q (w 0x2401080330096 0x11412b400984ae 0x2600485428027 0x2e006826d0015) (w 0x1e00480070845 0xa0c00880610531 0x1c02b40098786 0x24293401187a6))) (q (q (w 0x4400f85430032 0xdc0068007014a 0x2a008c0130013 0x274299802b0196) (w 0x147c15d80030abe 0x2417080070956 0x2c13740078022 0x7f404e804304f2)) (q (w 0xb84003854b0006 0x95a003c0370012 0x6ec0fe802f0af2 0x262a18007082a) (w 0x1c00481c10832 0x601f8000800f 0x120a004c0070a21 0x482000c4a90002)))) (q (q (q (w 0x150a005c007022e 0x16040924011822e 0xf6c01180270036 0x141423084f50502) (w 0x54001800503f2 0x1a400080090016 0x3c06f800d022e 0x152000c0110012)) (q (w 0xc02485730056 0x42bc8023002e 0x3c00580110a96 0x623f84a90012) (w 0xf4c090854b0075 0x14c2001c0070002 0xb1415b851d0096 0xc2a1800100f2))) (w 0x190a4e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2478404 : (runProg 5 (evenMask 217) (s2478404,get4 s2478404 0) p2478404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h56 h62 h90 h120
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2979 90) 121) 126)
  have good : Claims4 f s2478404 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z1542 126),Z3233,(R u1 Z5 1)⟩,⟨Z503,(R u57 Z2070 57),Z3830,Z503⟩,⟨(R u90 Z895 90),Z2488,Z4059,(R u90 Z895 90)⟩,⟨(R u121 Z1276 121),Z2806,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z141,Z1605,Z3326,Z141⟩,⟨(R Z595 u108 108),Z2170,Z3945,(R Z595 u108 108)⟩,⟨Z947,(R Z2588 u122 122),Z4132,Z947⟩,⟨Z1366,(R u121 Z2941 121),Z1366,Z1366⟩⟩,⟨⟨(R u7 Z304 7),Z1753,Z3509,(R u7 Z304 7)⟩,⟨Z676,(R u48 (R u44 Z2236 44) 48),Z3977,Z676⟩,⟨Z1028,Z2656,Z4161,Z1028⟩,⟨Z1427,(R u121 Z3027 121),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z415 65),Z1854,Z3633,(R u65 Z415 65)⟩,⟨Z790,(R u48 Z2330 48),Z4012,Z790⟩,⟨Z1182,(R Z2698 u120 120),Z1182,Z1182⟩,⟨Z1470,(R (R Z3104 u108 108) u122 122),Z1470,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1554,Z3260,(R u65 Z22 65)⟩,⟨Z522,(R u121 Z2102 121),Z3860,Z522⟩,⟨(R u90 Z905 90),(R u121 Z2519 121),Z4064,(R u90 Z905 90)⟩,⟨(R u90 Z1331 90),(R u57 Z2916 57),(R u90 Z1331 90),(R u90 Z1331 90)⟩⟩,⟨⟨Z161,Z1629,Z3341,Z161⟩,⟨Z599,(R Z2219 u108 108),(R (R Z3956 u56 56) u120 120),Z599⟩,⟨(R Z966 u67 67),(R Z2593 u122 122),Z4137,(R Z966 u67 67)⟩,⟨Z1391,(R (R u121 Z2945 121) u122 122),Z1391,Z1391⟩⟩,⟨⟨(R u71 Z321 71),(R Z1761 u97 97),Z3572,(R u71 Z321 71)⟩,⟨(R u71 Z739 71),(R u48 (R u44 Z2242 44) 48),Z3987,(R u71 Z739 71)⟩,⟨Z1076,Z2663,Z1076,Z1076⟩,⟨(R u90 Z1431 90),(R u121 Z3037 121),(R u90 Z1431 90),(R u90 Z1431 90)⟩⟩,⟨⟨(R u90 Z469 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3665,(R u90 Z469 90)⟩,⟨(R u65 Z840 65),(R u126 Z2372 126),Z4035,(R u65 Z840 65)⟩,⟨Z1199,(R u101 Z2742 101),Z1199,Z1199⟩,⟨Z1499,(R u126 (R u121 Z3136 121) 126),Z1499,Z1499⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1563,(R u48 Z3283 48),(R u1 Z36 1)⟩,⟨Z538,Z2142,Z3875,Z538⟩,⟨Z909,(R Z2537 u97 97),(R (R Z4075 u56 56) u120 120),Z909⟩,⟨(R (R u90 Z1339 90) u122 122),(R u57 Z2925 57),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩⟩,⟨⟨Z184,Z1648,Z3395,Z184⟩,⟨(R Z621 u5 5),(R u44 Z2226 44),Z3963,(R Z621 u5 5)⟩,⟨Z993,Z2630,(R (R Z4143 u56 56) u120 120),Z993⟩,⟨Z1400,(R u57 Z3001 57),Z1400,Z1400⟩⟩,⟨⟨(R u7 Z339 7),Z1799,Z3589,(R u7 Z339 7)⟩,⟨(R u71 Z746 71),(R u37 Z2294 37),Z3994,(R u71 Z746 71)⟩,⟨Z1121,Z2677,Z1121,Z1121⟩,⟨(R u90 Z1435 90),(R u121 Z3041 121),(R u90 Z1435 90),(R u90 Z1435 90)⟩⟩,⟨⟨(R u90 Z478 90),(R u37 Z1912 37),Z3762,(R u90 Z478 90)⟩,⟨(R u65 Z851 65),Z2382,Z4044,(R u65 Z851 65)⟩,⟨(R u57 Z1248 57),Z2760,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1508,(R u126 Z3187 126),Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1588,(R u126 Z3303 126),(R u65 Z64 65)⟩,⟨Z574,(R (R Z2166 u108 108) u122 122),Z3886,Z574⟩,⟨Z926,Z2565,Z4108,Z926⟩,⟨Z1361,(R u121 Z2937 121),Z1361,Z1361⟩⟩,⟨⟨Z261,Z1712,Z3443,Z261⟩,⟨Z644,(R u48 (R u44 Z2230 44) 48),Z3971,Z644⟩,⟨Z1020,Z2647,(R (R Z4154 u56 56) u120 120),Z1020⟩,⟨Z1412,(R u57 Z3012 57),Z1412,Z1412⟩⟩,⟨⟨(R u71 Z365 71),Z1818,Z3617,(R u71 Z365 71)⟩,⟨Z758,(R u101 Z2311 101),Z4001,Z758⟩,⟨(R u71 Z1167 71),Z2687,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1440,(R (R Z3099 u108 108) u122 122),Z1440,Z1440⟩⟩,⟨⟨(R u90 Z482 90),(R u101 Z1939 101),Z3787,(R u90 Z482 90)⟩,⟨Z864,(R (R Z2430 u103 103) u112 112),Z4049,Z864⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u126 Z2796 126),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u126 (R u90 Z1533 90) 126),(R u126 (R Z3207 u122 122) 126),(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u126 (R u90 Z1544 90) 126),Z3234,(R u1 Z6 1)⟩,⟨(R Z514 u3 3),(R u121 Z2093 121),Z3854,(R Z514 u3 3)⟩,⟨(R u90 Z899 90),(R u57 Z2490 57),Z4060,(R u90 Z899 90)⟩,⟨(R u121 Z1277 121),Z2824,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z152,Z1606,Z3331,Z152⟩,⟨(R Z596 u108 108),Z2188,Z3948,(R Z596 u108 108)⟩,⟨Z952,(R Z2589 u122 122),Z4134,Z952⟩,⟨Z1388,(R u121 Z2942 121),Z1388,Z1388⟩⟩,⟨⟨(R u7 Z305 7),Z1754,Z3510,(R u7 Z305 7)⟩,⟨Z694,(R u44 Z2239 44),Z3982,Z694⟩,⟨Z1032,Z2657,(R (R Z4162 u56 56) u120 120),Z1032⟩,⟨Z1428,(R u121 Z3028 121),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z418 65),Z1860,Z3635,(R u65 Z418 65)⟩,⟨Z796,(R u48 Z2333 48),(R (R Z4013 u56 56) u120 120),Z796⟩,⟨Z1187,(R Z2699 u120 120),Z1187,Z1187⟩,⟨Z1495,(R u57 Z3118 57),Z1495,Z1495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1557,(R u48 Z3270 48),(R u65 Z31 65)⟩,⟨Z523,(R u121 Z2106 121),Z3861,Z523⟩,⟨Z906,(R u121 Z2523 121),Z4067,Z906⟩,⟨(R (R u90 Z1336 90) u122 122),(R u57 Z2918 57),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩⟩,⟨⟨(R Z163 u3 3),Z1630,Z3352,(R Z163 u3 3)⟩,⟨Z605,(R Z2220 u108 108),Z3957,Z605⟩,⟨(R Z969 u67 67),Z2594,Z4139,(R Z969 u67 67)⟩,⟨Z1393,(R u57 Z2948 57),Z1393,Z1393⟩⟩,⟨⟨(R u71 Z330 71),(R Z1763 u97 97),Z3575,(R u71 Z330 71)⟩,⟨(R u71 Z740 71),(R u44 Z2243 44),Z3990,(R u71 Z740 71)⟩,⟨Z1102,Z2667,Z1102,Z1102⟩,⟨(R u90 Z1432 90),(R u121 Z3038 121),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨Z470,(R u101 Z1891 101),Z3708,Z470⟩,⟨(R u65 Z843 65),(R u126 Z2374 126),Z4038,(R u65 Z843 65)⟩,⟨(R Z1231 u120 120),(R u101 Z2745 101),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1500,(R u126 (R u121 Z3137 121) 126),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1566,(R u126 Z3291 126),(R u1 Z37 1)⟩,⟨(R Z540 u67 67),Z2152,Z3880,(R Z540 u67 67)⟩,⟨(R u90 Z910 90),Z2541,Z4076,(R u90 Z910 90)⟩,⟨(R (R u90 Z1340 90) u122 122),(R u57 Z2927 57),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩⟩,⟨⟨Z185,Z1654,Z3424,Z185⟩,⟨Z631,(R u44 Z2227 44),Z3964,Z631⟩,⟨Z995,Z2642,Z4144,Z995⟩,⟨Z1401,(R u57 Z3003 57),Z1401,Z1401⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3614,(R u7 Z340 7)⟩,⟨(R u71 Z748 71),Z2299,(R (R Z3995 u56 56) u120 120),(R u71 Z748 71)⟩,⟨Z1126,Z2681,Z1126,Z1126⟩,⟨(R u90 Z1436 90),Z3052,(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨Z479,(R u101 Z1932 101),Z3763,Z479⟩,⟨(R u65 Z853 65),(R u48 Z2385 48),Z4045,(R u65 Z853 65)⟩,⟨(R u57 Z1250 57),Z2772,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1514,(R u126 Z3198 126),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1589,(R (R Z3315 u112 112) u120 120),(R u65 Z69 65)⟩,⟨Z577,(R (R Z2167 u108 108) u122 122),Z3939,Z577⟩,⟨(R Z938 u3 3),Z2567,Z4109,(R Z938 u3 3)⟩,⟨Z1362,(R u121 Z2938 121),Z1362,Z1362⟩⟩,⟨⟨Z267,(R Z1734 u33 33),Z3452,Z267⟩,⟨(R Z647 u69 69),(R u44 Z2232 44),Z3972,(R Z647 u69 69)⟩,⟨Z1021,Z2649,Z4155,Z1021⟩,⟨(R u90 Z1421 90),(R u57 Z3014 57),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u71 Z367 71),(R u44 Z1833 44),Z3618,(R u71 Z367 71)⟩,⟨Z772,(R u101 Z2313 101),Z4002,Z772⟩,⟨(R u71 Z1169 71),Z2688,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1445,(R Z3100 u122 122),Z1445,Z1445⟩⟩,⟨⟨(R u90 Z485 90),(R u101 Z1940 101),Z3789,(R u90 Z485 90)⟩,⟨Z877,(R (R Z2432 u103 103) u112 112),Z4053,Z877⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u126 Z2797 126),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u126 Z1536 126),(R u126 (R Z3209 u122 122) 126),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u126 (R u90 Z1545 90) 126),Z3258,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z515 u3 3),(R u121 Z2096 121),Z3858,(R Z515 u3 3)⟩,⟨(R u90 Z901 90),(R u57 Z2493 57),(R (R Z4061 u56 56) u120 120),(R u90 Z901 90)⟩,⟨(R u121 Z1280 121),(R (R Z2855 u103 103) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z153,Z1627,Z3333,Z153⟩,⟨(R Z597 u108 108),(R Z2217 u108 108),Z3951,(R Z597 u108 108)⟩,⟨Z958,(R Z2591 u122 122),Z4135,Z958⟩,⟨Z1389,(R u121 Z2943 121),Z1389,Z1389⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1755,Z3515,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z703,(R u48 (R u44 Z2240 44) 48),Z3983,Z703⟩,⟨Z1058,Z2661,(R (R Z4164 u56 56) u120 120),Z1058⟩,⟨Z1429,(R u121 Z3029 121),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z424 65),(R Z1868 u108 108),Z3645,(R u65 Z424 65)⟩,⟨Z801,(R u126 Z2361 126),Z4014,Z801⟩,⟨Z1193,(R u101 Z2729 101),Z1193,Z1193⟩,⟨Z1496,(R u57 Z3124 57),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1560,Z3271,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z526,(R Z2112 u97 97),Z3864,Z526⟩,⟨(R u90 Z907 90),(R u121 Z2525 121),Z4070,(R u90 Z907 90)⟩,⟨(R (R u90 Z1337 90) u122 122),(R u57 Z2920 57),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩⟩,⟨⟨Z181,Z1631,Z3385,Z181⟩,⟨Z609,(R Z2221 u108 108),Z3960,Z609⟩,⟨Z970,Z2616,Z4141,Z970⟩,⟨Z1394,(R u57 Z2949 57),Z1394,Z1394⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1765,Z3577,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z742 71),(R u37 Z2285 37),Z3991,(R u71 Z742 71)⟩,⟨Z1109,Z2675,Z1109,Z1109⟩,⟨(R u90 Z1433 90),(R u121 Z3039 121),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R u90 Z472 90),(R u101 Z1901 101),Z3733,(R u90 Z472 90)⟩,⟨(R u65 Z847 65),(R u126 Z2375 126),Z4041,(R u65 Z847 65)⟩,⟨(R Z1232 u120 120),Z2748,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z1502,(R u126 (R u121 Z3138 121) 126),Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1569,(R u126 Z3294 126),(R u1 Z38 1)⟩,⟨(R Z541 u67 67),Z2161,Z3881,(R Z541 u67 67)⟩,⟨Z913,Z2563,Z4105,Z913⟩,⟨Z1349,(R u121 Z2935 121),Z1349,Z1349⟩⟩,⟨⟨Z187,Z1655,Z3427,Z187⟩,⟨Z632,(R u48 (R u44 Z2228 44) 48),Z3965,Z632⟩,⟨Z996,Z2644,Z4146,Z996⟩,⟨Z1403,(R u57 Z3010 57),Z1403,Z1403⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3615,(R u7 Z341 7)⟩,⟨(R u71 Z749 71),(R u101 Z2304 101),Z3996,(R u71 Z749 71)⟩,⟨(R u71 Z1161 71),Z2682,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1438,Z3074,Z1438,Z1438⟩⟩,⟨⟨(R u90 Z480 90),(R u101 Z1936 101),Z3776,(R u90 Z480 90)⟩,⟨(R u65 Z856 65),(R u48 Z2388 48),(R (R Z4046 u56 56) u120 120),(R u65 Z856 65)⟩,⟨(R u57 Z1251 57),(R u126 Z2784 126),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u90 Z1531 90),(R u126 Z3200 126),(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1603,Z3319,(R u65 Z70 65)⟩,⟨Z593,(R Z2168 u122 122),Z3940,Z593⟩,⟨(R Z940 u3 3),Z2571,(R (R Z4110 u56 56) u120 120),(R Z940 u3 3)⟩,⟨Z1363,(R u121 Z2939 121),Z1363,Z1363⟩⟩,⟨⟨(R Z295 u69 69),Z1749,Z3503,(R Z295 u69 69)⟩,⟨Z652,(R u48 (R u44 Z2234 44) 48),Z3975,Z652⟩,⟨Z1022,Z2651,(R (R Z4158 u56 56) u120 120),Z1022⟩,⟨(R u90 Z1423 90),(R u57 Z3015 57),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨(R u71 Z368 71),Z1847,Z3619,(R u71 Z368 71)⟩,⟨(R u48 Z774 48),(R u101 Z2317 101),Z4008,(R u48 Z774 48)⟩,⟨(R u71 Z1172 71),Z2689,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1450,(R (R Z3101 u108 108) u122 122),Z1450,Z1450⟩⟩,⟨⟨(R u90 Z486 90),(R u48 Z2026 48),Z3792,(R u90 Z486 90)⟩,⟨(R u90 Z892 90),(R u48 (R u44 Z2442 44) 48),Z4056,(R u90 Z892 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u126 Z2799 126),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u126 (R u90 Z1539 90) 126),(R u126 (R Z3210 u122 122) 126),(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1553,Z3259,(R u65 Z21 65)⟩,⟨Z520,(R u121 Z2100 121),Z3859,Z520⟩,⟨(R u90 Z904 90),(R u121 Z2516 121),Z4062,(R u90 Z904 90)⟩,⟨(R u90 Z1328 90),(R u57 Z2915 57),(R u90 Z1328 90),(R u90 Z1328 90)⟩⟩,⟨⟨Z154,Z1628,Z3339,Z154⟩,⟨(R Z598 u108 108),(R Z2218 u108 108),Z3952,(R Z598 u108 108)⟩,⟨(R Z964 u67 67),(R Z2592 u122 122),(R (R Z4136 u56 56) u120 120),(R Z964 u67 67)⟩,⟨Z1390,(R u121 Z2944 121),Z1390,Z1390⟩⟩,⟨⟨(R u71 Z320 71),Z1758,Z3528,(R u71 Z320 71)⟩,⟨(R u71 Z736 71),(R u48 (R u44 Z2241 44) 48),Z3984,(R u71 Z736 71)⟩,⟨(R Z1072 u69 69),Z2662,Z4166,(R Z1072 u69 69)⟩,⟨Z1430,(R u121 Z3036 121),Z1430,Z1430⟩⟩,⟨⟨Z436,(R Z1869 u108 108),Z3663,Z436⟩,⟨(R Z808 u112 112),(R u126 Z2365 126),Z4034,(R Z808 u112 112)⟩,⟨Z1196,(R u101 Z2736 101),Z1196,Z1196⟩,⟨Z1498,(R u126 (R u121 Z3132 121) 126),Z1498,Z1498⟩⟩⟩,⟨⟨⟨Z35,Z1562,(R u48 Z3274 48),Z35⟩,⟨Z529,Z2117,Z3868,Z529⟩,⟨(R u90 Z908 90),(R u121 Z2529 121),Z4071,(R u90 Z908 90)⟩,⟨(R (R u90 Z1338 90) u122 122),(R u57 Z2922 57),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩⟩,⟨⟨Z182,Z1632,Z3386,Z182⟩,⟨(R Z620 u5 5),(R u48 (R u44 Z2224 44) 48),Z3961,(R Z620 u5 5)⟩,⟨Z992,Z2618,Z4142,Z992⟩,⟨Z1399,(R u57 Z3000 57),Z1399,Z1399⟩⟩,⟨⟨Z334,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3579,Z334⟩,⟨(R u71 Z745 71),(R u37 Z2291 37),Z3993,(R u71 Z745 71)⟩,⟨Z1117,Z2676,Z1117,Z1117⟩,⟨(R u90 Z1434 90),(R u121 Z3040 121),(R u90 Z1434 90),(R u90 Z1434 90)⟩⟩,⟨⟨(R u90 Z476 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3759,(R u90 Z476 90)⟩,⟨(R u65 Z849 65),(R Z2377 u112 112),Z4042,(R u65 Z849 65)⟩,⟨Z1235,Z2753,Z1235,Z1235⟩,⟨Z1503,(R u121 Z3149 121),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1586,Z3297,(R u1 Z39 1)⟩,⟨Z546,(R (R Z2164 u108 108) u122 122),Z3883,Z546⟩,⟨Z917,Z2564,Z4106,Z917⟩,⟨Z1358,(R u121 Z2936 121),Z1358,Z1358⟩⟩,⟨⟨(R Z190 u67 67),Z1658,Z3428,(R Z190 u67 67)⟩,⟨Z637,(R u48 (R u44 Z2229 44) 48),Z3968,Z637⟩,⟨Z1017,Z2646,Z4153,Z1017⟩,⟨Z1411,(R u57 Z3011 57),Z1411,Z1411⟩⟩,⟨⟨Z360,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3616,Z360⟩,⟨(R u71 Z751 71),(R u101 Z2307 101),Z4000,(R u71 Z751 71)⟩,⟨(R u71 Z1163 71),Z2683,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1439,Z3085,Z1439,Z1439⟩⟩,⟨⟨Z481,(R u101 Z1937 101),Z3784,Z481⟩,⟨Z859,(R u48 Z2392 48),Z4047,Z859⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u126 Z2788 126),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u90 Z1532 90),(R u126 (R Z3206 u122 122) 126),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1604,Z3320,(R u65 Z71 65)⟩,⟨(R Z594 u108 108),(R (R Z2169 u108 108) u122 122),Z3943,(R Z594 u108 108)⟩,⟨Z945,Z2583,Z4111,Z945⟩,⟨Z1364,(R u121 Z2940 121),Z1364,Z1364⟩⟩,⟨⟨(R Z296 u69 69),Z1752,Z3505,(R Z296 u69 69)⟩,⟨Z673,(R u48 (R u44 Z2235 44) 48),(R (R Z3976 u56 56) u120 120),Z673⟩,⟨Z1025,Z2655,Z4159,Z1025⟩,⟨(R u90 Z1424 90),(R u121 Z3026 121),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R u71 Z370 71),Z1848,Z3620,(R u71 Z370 71)⟩,⟨(R u48 Z777 48),(R u101 Z2320 101),Z4009,(R u48 Z777 48)⟩,⟨(R u71 Z1175 71),Z2693,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1469,(R (R Z3102 u108 108) u122 122),Z1469,Z1469⟩⟩,⟨⟨Z493,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3823,Z493⟩,⟨Z894,(R u48 Z2459 48),Z4057,Z894⟩,⟨(R u121 Z1274 121),(R Z2802 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z1541 126),Z3211,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478404 ok2478404)
