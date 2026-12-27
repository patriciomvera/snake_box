import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s26930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900806791725080606) (lf 57349) (lf 57349)) (node (lf 15771984011) (lf 9372062974519473537064) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 1130534358420930582) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663150) (lf 1044925281423130660) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11342520455) (lf 16643981379) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 8265006135112823734324) (lf 16308920467) (lf 16308920467)) (node (lf 122060220809366) (lf 1130531063107223622) (lf 122060220809366) (lf 122060220809366)) (lf 1024123)) (node (node (lf 7748434236364146507923) (lf 1117002666804314128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 139650862661696) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 1062924286769856520) (lf 8523603999) (lf 8523603999)) (lf 3408145)) (node (node (lf 15033958558) (lf 9150593953745941037086) (lf 15033958558) (lf 15033958558)) (node (lf 97926681079912863791333380) (lf 1130511267736879112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 882786895388786708) (lf 7986798631) (lf 7986798631)) (lf 3162439))) (node (node (node (lf 1089541) (lf 954857684640227372) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 8265060173910305767468) (lf 130304007577765) (lf 130304007577765)) (node (lf 581647) (lf 1071946881670430756) (lf 581647) (lf 581647)) (node (lf 68727329300565) (lf 140750642249766) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13624500363) (lf 819747494782369808) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460773) (lf 7822284278442500816950) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549304248285167688) (lf 1130537662727225452) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 9445872513899808129212)) (node (node (lf 30238650327047) (lf 16643981328) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953559221) (lf 9372062992111659581512) (lf 12953559221) (lf 12953559221)) (node (lf 876647) (lf 76973733101580) (lf 876647) (lf 876647)) (lf 3408159)) (node (node (lf 125905692598437) (lf 7084360464600666636328) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 96766419492876) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 8560027923010472411158) (lf 136904835899593) (lf 136904835899593)) (lf 3228003))) (node (node (node (lf 11074117765) (lf 1144021519950659638) (lf 11074117765) (lf 11074117765)) (node (lf 34637770711055) (lf 138550008840236) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 138005084799014) (lf 14430150867) (lf 14430150867)) (node (lf 136905641074869) (lf 134152230715508) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112161729912964) (lf 819750793317302288) (lf 112161729912964) (lf 112161729912964)) (node (lf 12752183474) (lf 9150548930943806783542) (lf 12752183474) (lf 12752183474)) (node (lf 1728715) (lf 639585916427550728) (lf 1728715) (lf 1728715)) (lf 141304358969537)) (node (node (lf 100615985488019) (lf 94568603549726) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 9371954912317672259668) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 7305586271203111387150) (lf 1990819) (lf 1990819)) (lf 3375405)) (node (node (lf 88859811084653856798556166) (lf 7527136365566029725736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 1130511268139532302) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 9002902903167637831702) (lf 16040943819) (lf 16040943819)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 13690830915) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 116559910174766) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 138005085290612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113038991888536552793096246) (lf 140753327013996) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 783713206178758790) (lf 954863182198259728) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1405189058732671016) (lf 7896161332227578953792) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 15101305045) (lf 882780298319020040) (lf 15101305045) (lf 15101305045)) (lf 3260675)) (node (node (lf 156136825651220) (lf 7527136360068471586846) (lf 156136825651220) (lf 156136825651220)) (node (lf 17248559293) (lf 9372081019704308629600) (lf 17248559293) (lf 17248559293)) (node (lf 15638241477) (lf 96766553669646) (lf 15638241477) (lf 15638241477)) (lf 3473723)) (node (node (lf 128104447385737) (lf 8265060171711282511912) (lf 128104447385737) (lf 128104447385737)) (node (lf 127556839325892) (lf 1130533258775068692) (lf 127556839325892) (lf 127556839325892)) (node (lf 1135037413930598604) (lf 1098975077108449316) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 1134996726899245086) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 90170355662884) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 107763951239206) (lf 7986913395) (lf 7986913395))) (node (node (lf 110512261111941) (lf 1144050657881211000) (lf 110512261111941) (lf 110512261111941)) (node (lf 3557187605) (lf 7822320306140008218676) (lf 3557187605) (lf 3557187605)) (node (lf 6510272597) (lf 1130534361642156102) (lf 6510272597) (lf 6510272597)) (lf 2056435)) (node (node (lf 5704687637) (lf 13690830864) (lf 5704687637) (lf 5704687637)) (node (lf 2056363) (lf 7822338331533634011208) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 792714907673067532) (lf 17114587351) (lf 17114587351)) (lf 3162391)) (node (node (lf 417827) (lf 138549069316126) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 1130531058946473992) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 1098975076034707476) (lf 16040911047) (lf 16040911047)) (lf 3178841))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449665551) (lf 11812429862) (lf 7449665551) (lf 7449665551)) (node (lf 112434528969722038816768052) (lf 140753058463782) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3020005387) (lf 963862685005709328) (lf 3020005387) (lf 3020005387)) (node (lf 1098981675319574676) (lf 9298023804341949300790) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007709) (lf 138004682162286) (lf 1007709) (lf 1007709)) (lf 14093884496544365527102)) (node (node (lf 10256777044239291965458) (lf 1144050653250650128) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16980091061) (lf 123158993305676) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1062946278478807052) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 125906229502117) (lf 8264952085320225423400) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 1130531059214909452) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129425608) (lf 891795194289373206) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 1008913531800387648) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155279) (lf 98967723868206) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 17181925414) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 891820486278299716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 25840603766799) (lf 1144009971319816208) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362526773) (lf 9371954895824997842998) (lf 4362526773) (lf 4362526773)) (node (lf 1663131) (lf 639585921796259848) (lf 1663131) (lf 1663131)) (lf 141304224555201)) (node (node (lf 1237141) (lf 9371729702649489375262) (lf 1237141) (lf 1237141)) (node (lf 17114341567) (lf 9372062998708729348180) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 7231862345302922264590) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 2751782949) (lf 9150449844055423057960) (lf 2751782949) (lf 2751782949)) (node (lf 4899512329) (lf 1130533258372415502) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478765) (lf 1098960780370280470) (lf 68726792478765) (lf 68726792478765)) (lf 3309943))) (node (node (node (lf 13355835527) (lf 1008922877850550356) (lf 13355835527) (lf 13355835527)) (node (lf 105564995961004) (lf 9371954891426951331886) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653250196) (lf 17181925552) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8121147497)) (node (node (lf 1140957193) (lf 1116992771199516688) (lf 1140957193) (lf 1140957193)) (node (lf 516139) (lf 9298113881832055013440) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 140746615472136) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 1288063580368977934) (lf 9371810767442782191646) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 581699) (lf 1130480481410842632) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1062927585304739854) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 1044931881915941000) (lf 8265096200508301541416) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 127556839309448) (lf 738675561106538518) (lf 127556839309448) (lf 127556839309448)) (node (lf 1135037413527748780) (lf 8560172045895129923620) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 918826693899681832) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059404) (lf 8264961094718503436332) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 990904631520952460) (lf 882795697320525860) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1126034063570387122) (lf 11812126758) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1006739467) (lf 918821190502694928) (lf 1006739467) (lf 1006739467)) (node (lf 7852171301) (lf 112162266251316) (lf 7852171301) (lf 7852171301)) (node (lf 8120967255) (lf 1062977065811017832) (lf 8120967255) (lf 8120967255)) (lf 14020088513050138345532)) (node (node (lf 117110136283283) (lf 14227767312) (lf 117110136283283) (lf 117110136283283)) (node (lf 532541) (lf 9150548940839411433544) (lf 532541) (lf 532541)) (node (lf 794717) (lf 738667307253137420) (lf 794717) (lf 794717)) (lf 3326231)) (node (node (lf 1351717) (lf 7527046293573482151976) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1130537656016338952) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757368004648) (lf 1153030366190682132) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342681))) (node (node (node (lf 2483200005) (lf 900827140072210486) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 8265105209906579554348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 598033) (lf 108862053597222) (lf 598033) (lf 598033)) (node (lf 139104664576213) (lf 1044942877501489220) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 81000834017446539126980612) (lf 810742494416699408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405351) (lf 9150485880549023481910) (lf 3691405351) (lf 3691405351)) (node (lf 1810643) (lf 17181925494) (lf 1810643) (lf 1810643)) (lf 1153061709118554302)) (node (node (lf 12282159251) (lf 7084306415907579953182) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 136353133035596) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1044912087283597324) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 8412490009117514285188) (lf 7527091329569755938856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 1130537656284774412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129196200) (lf 891809493309505558) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1135012667535679552) (lf 2617319431) (lf 2617319431)) (node (lf 131404458745999) (lf 100067235512366) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933397) (lf 138001998282822) (lf 5704933397) (lf 5704933397)) (node (lf 9150688575524852891828) (lf 1062957272118689860) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3154370575) (lf 918833285130780688) (lf 3154370575) (lf 3154370575)) (node (lf 8120705079) (lf 7896107289032050409536) (lf 8120705079) (lf 8120705079)) (node (lf 8389402717) (lf 738665108229881864) (lf 8389402717) (lf 8389402717)) (lf 9482770506747171569856)) (node (node (lf 10067542152) (lf 7084369466302363254814) (lf 10067542152) (lf 10067542152)) (node (lf 12819226783) (lf 138552827412566) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 96766553014286) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 7046766631) (lf 7822320299542938452008) (lf 7046766631) (lf 7046766631)) (node (lf 860233) (lf 1130493676355878932) (lf 860233) (lf 860233)) (node (lf 13429720636300764741676) (lf 1044925280483065892) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 1117010368419266646) (lf 22541129293831) (lf 22541129293831)) (node (lf 3691421747) (lf 7084369478396991160372) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 1130531062973005892) (lf 5839052823) (lf 5839052823)) (lf 991349)) (node (node (lf 3422724115) (lf 12885426192) (lf 3422724115) (lf 3422724115)) (node (lf 1548467) (lf 9150548936441364922432) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 1098975075229401096) (lf 6510338135) (lf 6510338135)) (lf 3211529)) (node (node (lf 12819095695) (lf 7896161313535881281566) (lf 12819095695) (lf 12819095695)) (node (lf 1630403) (lf 1130485978969063432) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8559964871516177481748) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 1400875) (lf 9150548923247225389096) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 96767426347030) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 8560181053094384680996) (lf 7449960495) (lf 7449960495)) (lf 112155286855696)))) (node (node (node (node (lf 1597575) (lf 11275624488) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 7822320301741961707564) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 1044925283906158628) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727329415221) (lf 1062957271447273510) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476770955) (lf 1134993975837704208) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 9371954894725486215220) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120868937) (lf 138004279509096) (lf 8120868937) (lf 8120868937)) (lf 141304224653501)) (node (node (lf 117110136283269) (lf 14362001424) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 136352864600136) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 9002749775282748817420) (lf 843877) (lf 843877)) (lf 3473693)) (node (node (lf 88255274414891845003001860) (lf 8264925063722461151272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 1130484879725854732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757233557544) (lf 738672804811276310) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 12215148598) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510190609) (lf 129752774836262) (lf 6510190609) (lf 6510190609)) (node (lf 139104933028053) (lf 1062977067220303976) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112159649513604) (lf 11543085072) (lf 112159649513604) (lf 112159649513604)) (node (lf 30239992635415) (lf 8265096208204882935862) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827027) (lf 8559919828922833928200) (lf 1827027) (lf 1827027)) (lf 141304359002361)) (node (node (lf 14429708439) (lf 9150341752166807830558) (lf 14429708439) (lf 14429708439)) (node (lf 4228309039) (lf 9298122900026426048596) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 666610818095415310) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 30239724199943) (lf 100066832859176) (lf 30239724199943) (lf 30239724199943)) (node (lf 598087) (lf 85221680922638) (lf 598087) (lf 598087)) (node (lf 7315742763) (lf 8560172038198548529174) (lf 7315742763) (lf 7315742763)) (lf 3342701))) (node (node (node (lf 4764852231) (lf 13423370312) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 9371810776238875213870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7852433429) (lf 138004548419692) (lf 7852433429) (lf 7852433429)) (node (lf 69827109511223) (lf 1062977063327989864) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86871016292486) (lf 1135006070465789968) (lf 86871016292486) (lf 86871016292486)) (node (lf 8120606761) (lf 9371846814931498893376) (lf 8120606761) (lf 8120606761)) (node (lf 761941) (lf 8560027915313891016712) (lf 761941) (lf 761941)) (lf 3162371)) (node (node (lf 4093812749) (lf 9150404802561591132190) (lf 4093812749) (lf 4093812749)) (node (lf 1581121) (lf 138553498501216) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 78073244729358) (lf 7852564517) (lf 7852564517)) (lf 3309881)) (node (node (lf 57727112224777) (lf 9298059825442386935848) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 96766956363796) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590605) (lf 882802294994272292) (lf 139104127590605) (lf 139104127590605)) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 15033983072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12148170899) (lf 9150404814656219037748) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1130537660042870852) (lf 118211661586583) (lf 118211661586583)) (lf 17181909236)) (node (node (lf 14161191059) (lf 918844280247222288) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 9298167925027583557696) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 8560172030501967134728) (lf 8523604055) (lf 8523604055)) (lf 3358987)) (node (node (lf 1581215) (lf 117658348077086) (lf 1581215) (lf 1581215)) (node (lf 55531042086981) (lf 137997836402696) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 7305649324896429572116) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 11611234443) (lf 136350717116456) (lf 11611234443) (lf 11611234443)) (node (lf 7315497029) (lf 891797948437413910) (lf 7315497029) (lf 7315497029)) (node (lf 140203773485231) (lf 891802894092255268) (lf 140203773485231) (lf 140203773485231)) (lf 1335312))))) (node (node (node (node (node (lf 155653) (lf 10940039198) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 9372080988917983051816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 85222218448918) (lf 130305886871749) (lf 130305886871749)) (node (lf 139654017630382) (lf 1153049058962374692) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13490004103) (lf 16913031292) (lf 13490004103) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 105565196386356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211594469526) (lf 1062958374113345606) (lf 118211594469526) (lf 118211594469526)) (lf 1040507)) (node (node (lf 1220629) (lf 1135017065582231568) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 9298276011418640646208) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 792711609138135052) (lf 15101321431) (lf 15101321431)) (lf 3457297)) (node (node (lf 303139) (lf 9298167906335885885470) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 891797947497889800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1044916484390043668) (lf 6912794663) (lf 6912794663)) (lf 3260743))) (node (node (node (lf 872488965) (lf 11677491246) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 112161729380396) (lf 103915728511117) (lf 103915728511117)) (node (lf 778255) (lf 1130537657895387172) (lf 778255) (lf 778255)) (node (lf 68727329300533) (lf 1044943972181000230) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7453250302387237781643) (lf 864783491727163408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 7896071254737473241142) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549304248956272712) (lf 129752774918252) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 9335178535360133824700)) (node (node (lf 47832447049751) (lf 16912449552) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 8265096220299510841420) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 140746883907596) (lf 843811) (lf 843811)) (lf 3473695)) (node (node (lf 99517145063557) (lf 7379508369780556333096) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 138000521592844) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899561) (lf 738672810179985430) (lf 136904835899561) (lf 136904835899561)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 954868679756505152) (lf 13221601413) (lf 13221601413)) (node (lf 61026049777679) (lf 139649520484396) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 10402840614) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 17181311094) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1171471) (lf 954858784151683088) (lf 1171471) (lf 1171471)) (node (lf 104465887019158) (lf 123157516910646) (lf 104465887019158) (lf 104465887019158)) (node (lf 2056403) (lf 792711608869699592) (lf 2056403) (lf 2056403)) (lf 141304358772929)) (node (node (lf 100615985488007) (lf 8264925058224903012382) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 136353669906516) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 675618017350172686) (lf 1597603) (lf 1597603)) (lf 3391789)) (node (node (lf 88859811120682653817520134) (lf 7822284270745919422504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 1130512367651176462) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1153030366324899862) (lf 16040943787) (lf 16040943787)) (lf 3162487))) (node (node (node (lf 10134560903) (lf 13691805772) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 123156980039726) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364884) (lf 11812429942) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2039929)) (node (node (lf 9346855575561) (lf 963870381587218448) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405189058732654632) (lf 8265096213702441074752) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101305037) (lf 891787497707978760) (lf 15101305037) (lf 15101305037)) (lf 3285391)) (node (node (lf 156136825651212) (lf 105563719991326) (lf 156136825651212) (lf 156136825651212)) (node (lf 17248559281) (lf 138555109113976) (lf 17248559281) (lf 17248559281)) (node (lf 15638241445) (lf 140749300678670) (lf 15638241445) (lf 15638241445)) (lf 3506491)) (node (node (lf 128104984289417) (lf 112161460944936) (lf 128104984289417) (lf 128104984289417)) (node (lf 110514207752328) (lf 1130537656821645332) (lf 110514207752328) (lf 110514207752328)) (node (lf 1135037413930598572) (lf 96768030064676) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 774711505823563816) (lf 1138821) (lf 1138821)) (node (lf 11068316684945203691532) (lf 7084360466799689891884) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121509793800333) (lf 137999715450916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 108863462883366) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490266249) (lf 1144052854756982908) (lf 13490266249) (lf 13490266249)) (node (lf 29140480991253) (lf 7896107282434980642868) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167561) (lf 1130537660177088582) (lf 5839167561) (lf 5839167561)) (lf 2056427)) (node (node (lf 10182981059645083369476) (lf 1117004865827602448) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150015983770) (lf 112163608428616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 666609718583787532) (lf 14967038111) (lf 14967038111)) (lf 3211543)) (node (node (lf 1351843) (lf 139648580960286) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1062934733338279944) (lf 112713432342661) (lf 112713432342661)) (node (lf 130857454854342) (lf 8560172037099036901396) (lf 130857454854342) (lf 130857454854342)) (lf 3211609))) (node (node (node (lf 1409392645) (lf 12080144436) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 9150539918246993887276) (lf 130304812884133) (lf 130304812884133)) (node (lf 794701) (lf 16845766694) (lf 794701) (lf 794701)) (node (lf 139104933028083) (lf 129750291808294) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3020038157) (lf 1008898681950502928) (lf 3020038157) (lf 3020038157)) (node (lf 1098977826827436180) (lf 9371810780636921724982) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007711) (lf 140754334629998) (lf 1007711) (lf 1007711)) (lf 141304358887647)) (node (node (lf 10256777044238822162438) (lf 1144052852273938448) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091053) (lf 9150593979034708475980) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 1098975075497836556) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 125906229436549) (lf 9150395800859894513704) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 1062934733606715404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020816129425576) (lf 1044917583901671446) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260777))) (node (node (node (lf 7231862348606289805445) (lf 12885426211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458762415) (lf 7084369475098456277038) (lf 131404458762415) (lf 131404458762415)) (node (lf 16309182611) (lf 107763951951940) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040563618513108) (lf 1153030369411907652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2080514063) (lf 819754091852234768) (lf 2080514063) (lf 2080514063)) (node (lf 3691421737) (lf 136351656640566) (lf 3691421737) (lf 3691421737)) (node (lf 9224371956932425629850) (lf 792714907404632072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956119745)) (node (node (lf 10134659209) (lf 7822230222052832739358) (lf 10134659209) (lf 10134659209)) (node (lf 12819292335) (lf 123159664394326) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 7305649321597894688782) (lf 7852597349) (lf 7852597349)) (lf 3408175)) (node (node (lf 22542605918217) (lf 9298023796645367906344) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028805) (lf 137998239711246) (lf 7047028805) (lf 7047028805)) (node (lf 68726792429613) (lf 96768029409316) (lf 68726792429613) (lf 68726792429613)) (lf 3342711))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (node (lf 105564995961000) (lf 136351119769646) (lf 105564995961000) (lf 105564995961000)) (node (lf 1761367) (lf 891820488761327684) (lf 1761367) (lf 1761367)) (lf 991351)) (node (node (lf 1224988445433233416) (lf 1144014369366392848) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 417835) (lf 9371900858127027437632) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 882802293115224072) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 1288081174635470870) (lf 109961766567966) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 614467) (lf 1130481580922486792) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1071934784559497230) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 127554691563656) (lf 9150539916047970631720) (lf 127554691563656) (lf 127554691563656)) (node (lf 1663051) (lf 1130493676490096662) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8781532974780047196196) (lf 1957999) (lf 1957999)) (lf 92369915805712)))) (node (node (node (node (lf 1138823) (lf 918841537642201128) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856010252) (lf 100067101294636) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062962225558880396) (lf 1130511269615927332) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007157) (lf 17181311014) (lf 2007157) (lf 2007157))) (node (node (lf 2885787659) (lf 954849988058529808) (lf 2885787659) (lf 2885787659)) (node (lf 7852171285) (lf 116560312827956) (lf 7852171285) (lf 7852171285)) (node (lf 8120885321) (lf 1130533264412213352) (lf 8120885321) (lf 8120885321)) (lf 114852565098911132447113276)) (node (node (lf 12147925125) (lf 1117009263874179088) (lf 12147925125) (lf 12147925125)) (node (lf 8389140541) (lf 9298122893429356281928) (lf 8389140541) (lf 8389140541)) (node (lf 17248821471) (lf 792723703766220812) (lf 17248821471) (lf 17248821471)) (lf 3375389)) (node (node (lf 29140078370853) (lf 8264916056523206393896) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 85221278924808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282128667113555558440) (lf 8707908119275567382548) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067))) (node (node (node (lf 4630683653) (lf 963870386754863158) (lf 4630683653) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794641) (lf 138001997414438) (lf 794641) (lf 794641)) (node (lf 139104664576181) (lf 1044943977013116998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552835723) (lf 900814488306286608) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691307031) (lf 9371846809433940754486) (lf 3691307031) (lf 3691307031)) (node (lf 1810635) (lf 6051162634893771505672) (lf 1810635) (lf 1810635)) (lf 1153061709118423230)) (node (node (lf 14429642899) (lf 7895963155152276619294) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 138552156323916) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1062926485793112076) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 8412526037914533249156) (lf 7822239234749645635624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 137998105493516) (lf 1646665) (lf 1646665)) (node (lf 1117020815994978472) (lf 96767090540566) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 918844280247222307) (lf 4764803079) (lf 4764803079)) (node (lf 855780697969082510) (lf 9371765740242601426990) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 6241820693) (lf 127555161251944) (lf 6241820693) (lf 6241820693)) (node (lf 9298262528114529304756) (lf 1153049061244076102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 96217938911371) (lf 954862082686615568) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120623145) (lf 8265042170506912530496) (lf 8120623145) (lf 8120623145)) (node (lf 794717) (lf 792723703497785352) (lf 794717) (lf 794717)) (lf 1157564759124213952)) (node (node (lf 1302683) (lf 7896026205547059920926) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 139652339056726) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 882783596853903374) (lf 7315693637) (lf 7315693637)) (lf 3178809)) (node (node (lf 57727112241161) (lf 7896107275837910876200) (lf 57727112241161) (lf 57727112241161)) (node (lf 598025) (lf 85222083575828) (lf 598025) (lf 598025)) (node (lf 139104127639757) (lf 1098968476816818212) (lf 139104127639757) (lf 139104127639757)) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691405331) (lf 7822239241346715402292) (lf 3691405331) (lf 3691405331)) (node (lf 7986667543) (lf 1062957274601717828) (lf 7986667543) (lf 7986667543)) (lf 991337)) (node (node (lf 5570207763) (lf 1116998268757737488) (lf 5570207763) (lf 5570207763)) (node (lf 1548459) (lf 9371909865326282195008) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 96766151016456) (lf 794719) (lf 794719)) (lf 3260681)) (node (node (lf 14966579343) (lf 8265096195010743402526) (lf 14966579343) (lf 14966579343)) (node (lf 1663171) (lf 738675560167014408) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 738671705299648532) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 3154485291) (lf 9371909852132142661672) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 138000521674774) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 8707755005684329529380) (lf 8523735143) (lf 8523735143)) (lf 112163272884240)))) (node (node (node (node (lf 1204363) (lf 13087604776) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 109962706092076) (lf 130303739125925) (lf 130303739125925)) (node (lf 909387) (lf 1130531060825522212) (lf 909387) (lf 909387)) (node (lf 68727597867093) (lf 1071964470836232230) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624254603) (lf 1144001175226662928) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 136351522422836) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120967241) (lf 140754334580840) (lf 8120967241) (lf 8120967241)) (lf 9445872513900345131228)) (node (node (lf 954862087049461892) (lf 1117010363385823248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499757) (lf 138551887888456) (lf 499757) (lf 499757)) (node (lf 942181) (lf 738667312621846540) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 88255274414894044026257412) (lf 95668786282536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 85221546704908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 792723704437309462) (lf 136904835915977) (lf 136904835915977)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (node (lf 6510157841) (lf 138004547862566) (lf 6510157841) (lf 6510157841)) (node (lf 139104933028021) (lf 127555160948840) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 918828891447050372) (lf 1116987273641295888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258007) (lf 116560447045686) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 630578722541502472) (lf 1827019) (lf 1827019)) (lf 141304359002337)) (node (node (lf 12282159239) (lf 9297915704756752678942) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 9371909876321398472788) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 6051207674188580175886) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 56628540203047) (lf 9150404808059149271080) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028807) (lf 137998239055886) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 8707745990788493377558) (lf 16040960235) (lf 16040960235)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 1144024269602144328) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176731410574) (lf 109962840309806) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135043605) (lf 130853696135278) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 1099005860347019368) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95667109314694) (lf 1144013269854748688) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120705065) (lf 8265060184905422045248) (lf 8120705065) (lf 8120705065)) (node (lf 8389369933) (lf 9002749773083725561864) (lf 8389369933) (lf 8389369933)) (lf 3187075)) (node (node (lf 6241296397) (lf 9297978755151535980574) (lf 6241296397) (lf 6241296397)) (node (lf 175926223028284) (lf 139653010145376) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 140747018125326) (lf 6778560549) (lf 6778560549)) (lf 3326265)) (node (node (lf 7046766601) (lf 9371846801737359360040) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 1130511268542185492) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590573) (lf 891809494249029668) (lf 139104127590573) (lf 139104127590573)) (lf 3506557))) (node (node (node (lf 9740205152082650513412) (lf 1117015865977405536) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 9297978767246163886132) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 138001863589956) (lf 122609976533143) (lf 122609976533143)) (lf 16712106216)) (node (node (lf 12013723795) (lf 954873077803057168) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 9371954901322555981888) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 8560181037701221892104) (lf 6376054815) (lf 6376054815)) (lf 3195149)) (node (node (lf 1843359) (lf 9150548917749667250206) (lf 1843359) (lf 1843359)) (node (lf 46734412128261) (lf 96767426232328) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986864231) (lf 8560027921910960783380) (lf 7986864231) (lf 7986864231)) (lf 3260741)) (node (node (lf 15772000427) (lf 138549740404776) (lf 15772000427) (lf 15772000427)) (node (lf 5167947789) (lf 1130512368188047382) (lf 5167947789) (lf 5167947789)) (node (lf 140203773452463) (lf 1153030367264423972) (lf 140203773452463) (lf 140203773452463)) (lf 548880))))) (node (node (node (node (node (lf 155655) (lf 10603749406) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 7822203208151649861676) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 137998776582166) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983726) (lf 1062939679932645412) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11342520453) (lf 17046683715) (lf 11342520453) (lf 11342520453)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 122060220711062) (lf 1130533262130511942) (lf 122060220711062) (lf 122060220711062)) (lf 2072827)) (node (node (lf 5704425491) (lf 1144024264971190288) (lf 5704425491) (lf 5704425491)) (node (lf 2056371) (lf 9372062987713613070400) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 639588120819515404) (lf 17114603743) (lf 17114603743)) (lf 3195157)) (node (node (lf 319523) (lf 9371954882630858309662) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1130512367248523272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1062930883167961108) (lf 16040927463) (lf 16040927463)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 819754099167117364) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 9150503889449974857772) (lf 130304812916909) (lf 130304812916909)) (node (lf 909327) (lf 137999716106276) (lf 909327) (lf 909327)) (node (lf 68727329169461) (lf 108859570569254) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 918826688060915728) (lf 1155085) (lf 1155085)) (node (lf 846776247694688404) (lf 8265006136212335362102) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1549304248956256328) (lf 129750627434604) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 2089087)) (node (node (lf 10256632915856606773254) (lf 17046683664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980123837) (lf 116561923440716) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 882802293383659532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 125906229469349) (lf 7822230227550390878248) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 1130511268005314572) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474212521) (lf 96767089885206) (lf 128108474212521) (lf 128108474212521)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 1008911876090232867) (lf 11074183301) (lf 11074183301)) (node (lf 11142112669538808283150) (lf 9298276000423524368428) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14295916691) (lf 16845291558) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461493) (lf 8560181070686570725444) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 17043571204107) (lf 11677319184) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282380438) (lf 9150593966940080570422) (lf 12282380438) (lf 12282380438)) (node (lf 1728667) (lf 8559928836122088685576) (lf 1728667) (lf 1728667)) (lf 141304224751841)) (node (node (lf 118209782210711) (lf 95668115193886) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575607) (lf 138552693194836) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 738668406764765198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325)) (node (node (lf 88859811120685952352403462) (lf 8265006128515753967656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 598085) (lf 1130531059349127182) (lf 598085) (lf 598085)) (node (lf 9224444023324234301610) (lf 8707908120375079010326) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 963886879429279828) (lf 13355786375) (lf 13355786375)) (node (lf 106114751766697) (lf 9150593962542034059310) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098995421161226388) (lf 16845766774) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121147509)) (node (node (lf 1140973581) (lf 1008906378532012048) (lf 1140973581) (lf 1140973581)) (node (lf 499755) (lf 116561118134336) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 1044909887320277000) (lf 16980386013) (lf 16980386013)) (lf 3293443)) (node (node (lf 1279072875734794252) (lf 9150449838557864919070) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1153027620231151792) (lf 139654620758136) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443613413) (lf 8560181040999756775438) (lf 16443613413) (lf 16443613413)) (lf 3522875)) (node (node (lf 96768365985928) (lf 9150503887250951602216) (lf 96768365985928) (lf 96768365985928)) (node (lf 1044945627757707400) (lf 137998642364436) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1067481769849749676) (lf 140749300858916) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 900812295390167080) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059428) (lf 7527082324569524437036) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886822541) (lf 96768030367780) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 127555160834086) (lf 16443662515) (lf 16443662515))) (node (node (lf 900812293645844612) (lf 810734797835190288) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412501) (lf 109963242962996) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120885333) (lf 138001997807686) (lf 8120885333) (lf 8120885333)) (lf 2072701)) (node (node (lf 12147925139) (lf 1135019264605519888) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 9150539933640156676168) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 7305586270103599759372) (lf 17114587295) (lf 17114587295)) (lf 3277079)) (node (node (lf 1400995) (lf 9372062969021915398174) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1130533257969762312) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 8707745989688981749780) (lf 1908841) (lf 1908841)) (lf 3277145))) (node (node (node (lf 2483134469) (lf 13087703092) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 9298113870836938735660) (lf 130303739076749) (lf 130303739076749)) (node (lf 630801) (lf 107762541953062) (lf 630801) (lf 630801)) (node (lf 136905641320661) (lf 17180835878) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5167521805) (lf 11274616848) (lf 5167521805) (lf 5167521805)) (node (lf 1098981675319459988) (lf 7822320307239519846454) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12765696389844770111562) (lf 138005084815476) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304358887615)) (node (node (lf 10256777044239291965446) (lf 6420223629252828135454) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1135012671898681516) (lf 9298167931624653324364) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 140749300662284) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 6641602578041397330052) (lf 7084369471799921393704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 1130533258238197772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1049465172316979368) (lf 82471291240470) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 7896026214343152943150) (lf 131403519221903) (lf 131403519221903)) (node (lf 8929188018558074372242) (lf 138001864065092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513076) (lf 9003056050843736145988) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154255887) (lf 864790088797028368) (lf 3154255887) (lf 3154255887)) (node (lf 8120623157) (lf 138550679928886) (lf 8120623157) (lf 8120623157)) (node (lf 1810525) (lf 675614713446580232) (lf 1810525) (lf 1810525)) (lf 1157564759124410592)) (node (node (lf 1237129) (lf 8264952079822667284510) (lf 1237129) (lf 1237129)) (node (lf 12819292319) (lf 9371954913417183887446) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 8560027918612425900046) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 57727112241189) (lf 9371810772940340330536) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899512329) (lf 1130485979774369812) (lf 4899512329) (lf 4899512329)) (node (lf 68726792233005) (lf 882795691481808932) (lf 68726792233005) (lf 68726792233005)) (lf 3449251))) (node (node (node (lf 891795199122014343) (lf 1008923977362178134) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 105564995944616) (lf 138550143057966) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376054807) (lf 1130512371275055172) (lf 6376054807) (lf 6376054807)) (lf 8121131113)) (node (node (lf 1204243) (lf 900825483422728208) (lf 1204243) (lf 1204243)) (node (lf 11585104751533025017898) (lf 8265105220901695832128) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1135030266232471756) (lf 891809492369981448) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3547567)) (node (node (lf 1288081174635470862) (lf 8265060166213724373022) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 680003) (lf 698139315229851656) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1098956382323769358) (lf 16443547813) (lf 16443547813)) (lf 3473729)) (node (node (lf 127555161366664) (lf 9298113868637915480104) (lf 127555161366664) (lf 127555161366664)) (node (lf 630859) (lf 85222217793558) (lf 630859) (lf 630859)) (node (lf 8523735147) (lf 882795694837497892) (lf 8523735147) (lf 8523735147)) (lf 109955995164688)))) (node (node (node (node (lf 1204359) (lf 954870334661230632) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464460) (lf 891802896575283236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727597867123) (lf 891820483057057830) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9814001136676590682123) (lf 10603446288) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510256201) (lf 1130534363923857512) (lf 6510256201) (lf 6510256201)) (lf 141304224719085)) (node (node (lf 14295408773) (lf 1135023662652096528) (lf 14295408773) (lf 14295408773)) (node (lf 4094074925) (lf 123158724870216) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 7231862344203410636812) (lf 17248821469) (lf 17248821469)) (lf 3391773)) (node (node (lf 88253503491431971867082756) (lf 9297933724652820332584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 137997837058056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 1044916485330108436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391835))) (node (node (node (lf 4630814725) (lf 963877534855512118) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 9371909854331165917228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510190665) (lf 127553751547942) (lf 6510190665) (lf 6510190665)) (node (lf 134706483601589) (lf 108863463276614) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112711552835717) (lf 918828887084204048) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986405415) (lf 8265060179407863906358) (lf 7986405415) (lf 7986405415)) (node (lf 2056413) (lf 630578717172793352) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 10671546503) (lf 8264898036627138740254) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 139651667968076) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 6051198666989325418510) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 8412526040113556504708) (lf 7896026211044618059816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 140754333827084) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 140749300744214) (lf 1925227) (lf 1925227)) (lf 3244397))) (node (node (node (lf 1543626759) (lf 954873077803057187) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176731410602) (lf 8265006131814288850990) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 7852433477) (lf 138004279984232) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040562678857908) (lf 1062958371630317638) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96217938911367) (lf 12080021520) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362510377) (lf 109964048269376) (lf 4362510377) (lf 4362510377)) (node (lf 6241820749) (lf 7231862342004387381256) (lf 6241820749) (lf 6241820749)) (lf 1157564758855778496)) (node (node (lf 1269907) (lf 8264961087021922041886) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 9372062999808240975958) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 1044913185855160334) (lf 7315693605) (lf 7315693605)) (lf 3211577)) (node (node (lf 2751766537) (lf 109962437656616) (lf 2751766537) (lf 2751766537)) (node (lf 7047028745) (lf 137998641709076) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 90167872634916) (lf 139104127639725) (lf 139104127639725)) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 15033720928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7717969971) (lf 7896026217641687826484) (lf 7717969971) (lf 7717969971)) (node (lf 65426781003799) (lf 1130533261996294212) (lf 65426781003799) (lf 65426781003799)) (lf 141303956283625)) (node (node (lf 10134659219) (lf 1135012667535654928) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 123158187999296) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 140749300629512) (lf 8523620447) (lf 8523620447)) (lf 3293449)) (node (node (lf 105014031999119) (lf 116558836432926) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 1130493675550572552) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 792723704303091732) (lf 7986815079) (lf 7986815079)) (lf 3178821)) (node (node (lf 90068884478223274941366282) (lf 123156577386536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996941) (lf 882790749182656534) (lf 5167996941) (lf 5167996941)) (node (lf 69826438291503) (lf 8781541981979301953572) (lf 69826438291503) (lf 69826438291503)) (lf 123158389325840)))) (node (node (node (node (lf 1597579) (lf 918828892922937388) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 9150485875051465343020) (lf 103915728511141) (lf 103915728511141)) (node (lf 778311) (lf 1062939682415673380) (lf 778311) (lf 778311)) (node (lf 68727597867061) (lf 1098986069003108390) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476787339) (lf 774711497837576208) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573461) (lf 138550545711156) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691900407449786155080) (lf 1071986464089030764) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 9445872513900345131196)) (node (node (lf 1237015) (lf 15033171984) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 139651399532616) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 96766418796556) (lf 827459) (lf 827459)) (lf 3522845)) (node (node (lf 99517413531813) (lf 9150368779262130241576) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 137998104838156) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 7231862349700968775702) (lf 136904835915945) (lf 136904835915945)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 13087719478) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 9371954890327439704108) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 130852286480422) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 129754184204396) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 112161729912970) (lf 1135001672419213328) (lf 112161729912970) (lf 112161729912970)) (node (lf 65424633159703) (lf 9150539923744552026166) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 1152998479547695112) (lf 2056415) (lf 2056415)) (lf 141304359002305)) (node (node (lf 14429642887) (lf 9371702681051725103134) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 123159530176596) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 675618011981463566) (lf 1925283) (lf 1925283)) (lf 3309867)) (node (node (lf 88858040197222780681601030) (lf 9297978760649094119464) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528713) (lf 96767426281486) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 882787998256103446) (lf 15906726091) (lf 15906726091)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 954875276826345507) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 8265060175009817395246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 138004682637422) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260759) (lf 1071986461606002796) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 95668115988618) (lf 864791188308672528) (lf 95668115988618) (lf 95668115988618)) (node (lf 1405158271735988264) (lf 112163071557696) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 761933) (lf 1153011673687425032) (lf 761933) (lf 761933)) (lf 3195139)) (node (node (lf 156134677839884) (lf 9371765731446508404766) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575601) (lf 9298276029010826690656) (lf 12953575601) (lf 12953575601)) (node (lf 15906709733) (lf 891809492772634638) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 97318121808009) (lf 7822338313941447966760) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 1130512368053829652) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497500845) (lf 1044931881579905060) (lf 130307497500845) (lf 130307497500845)) (lf 3539325))) (node (node (node (lf 9740205152083120300038) (lf 1135030262339436640) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 122060220809414) (lf 140754334285892) (lf 122060220809414) (lf 122060220809414)) (lf 17181909224)) (node (node (lf 14161207443) (lf 963880277192015888) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 136352327729216) (lf 1564827) (lf 1564827)) (node (lf 1040479) (lf 891787500929466376) (lf 1040479) (lf 1040479)) (lf 3244301)) (node (node (lf 15101075615) (lf 9298122870339612098590) (lf 15101075615) (lf 15101075615)) (node (lf 97926681115943860034904130) (lf 138000521560072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 738671710668357652) (lf 7449927719) (lf 7449927719)) (lf 3293509)) (node (node (lf 11745452171) (lf 139649252048936) (lf 11745452171) (lf 11745452171)) (node (lf 6241755149) (lf 1130531059885998102) (lf 6241755149) (lf 6241755149)) (node (lf 139654017663206) (lf 8707908128071660404772) (lf 139654017663206) (lf 139654017663206)) (lf 1597456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087522846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 8264925065921484406828) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 140754333909014) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 1071946879187402788) (lf 1990771) (lf 1990771))) (node (node (lf 13490004101) (lf 17047249022) (lf 13490004101) (lf 13490004101)) (node (lf 3557187621) (lf 9298023803242437673012) (lf 3557187621) (lf 3557187621)) (node (lf 999917328870719638) (lf 1071965573368102982) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089211)) (node (node (lf 3556941829) (lf 954875276826345488) (lf 3556941829) (lf 3556941829)) (node (lf 1400987) (lf 9372081002112122585152) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 666609713215078412) (lf 15101321375) (lf 15101321375)) (lf 3277077)) (node (node (lf 352291) (lf 136350046027806) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 1044920334828765192) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1044931880506163220) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 900818892459933748) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8265096202707324796972) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449698319) (lf 140754334023716) (lf 7449698319) (lf 7449698319)) (node (lf 112434676557187077582389332) (lf 140750776483878) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140957195) (lf 954855485616750608) (lf 1140957195) (lf 1140957195)) (node (lf 1098981675319574692) (lf 9150449851752004452406) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778333) (lf 138004547944556) (lf 778333) (lf 778333)) (lf 14093884496544902398014)) (node (node (lf 10256777031044682629126) (lf 1135043453861691408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058221) (lf 117661435084876) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1044931879969292300) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 99517413499013) (lf 7896017203845363302440) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 1130512367516958732) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835670185) (lf 882787994900414486) (lf 136904835670185) (lf 136904835670185)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 1008911876090257472) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 8264952088618760306734) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 17181138982) (lf 16309215443) (lf 16309215443)) (node (lf 139104664330421) (lf 9002902928456405270596) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 17043571204103) (lf 1116988373152940048) (lf 17043571204103) (lf 17043571204103)) (node (lf 12752183446) (lf 9298167919530025418806) (lf 12752183446) (lf 12752183446)) (node (lf 2056395) (lf 8781289765007005958152) (lf 2056395) (lf 2056395)) (lf 141304224751809)) (node (node (lf 7896026205551422750854) (lf 9150368773764572102686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 139652204838996) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 792723703900438542) (lf 1876069) (lf 1876069)) (lf 3506477)) (node (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1062934733740933134) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 1062931983351250966) (lf 1941613) (lf 1941613)) (lf 3277175))) (node (node (node (lf 10134610055) (lf 963886881576763476) (lf 10134610055) (lf 10134610055)) (node (lf 97318457409704) (lf 9298167915131978907694) (lf 97318457409704) (lf 97318457409704)) (node (lf 9003002017000365523092) (lf 17181311131) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147497)) (node (node (lf 1140973577) (lf 12214255632) (lf 1140973577) (lf 1140973577)) (node (lf 1007677) (lf 9150539929242110165056) (lf 1007677) (lf 1007677)) (node (lf 14832804045) (lf 1098953083654029320) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 1302559) (lf 9298023791147809767454) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 129752774959212) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 891790799464349710) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 127555161366692) (lf 9371864816135868874792) (lf 127555161366692) (lf 127555161366692)) (node (lf 127556839325832) (lf 140754333892628) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298226494919463764140) (lf 7305793448880598712356) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 900827139132686376) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 9297969755648862617644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472097464516) (lf 138000521789476) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16309182643) (lf 134152230699046) (lf 16309182643) (lf 16309182643))) (node (node (lf 1138699) (lf 864777994168942608) (lf 1138699) (lf 1138699)) (node (lf 3557072917) (lf 8265060178308352278580) (lf 3557072917) (lf 3557072917)) (node (lf 6510272585) (lf 140754334302278) (lf 6510272585) (lf 6510272585)) (lf 14020088513050675216444)) (node (node (lf 14295408787) (lf 1144026463994478608) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 9298113886230101524552) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 675616917838544908) (lf 1843297) (lf 1843297)) (lf 3293463)) (node (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1130534357481406472) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196222757368004680) (lf 1153029266679037972) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293529))) (node (node (node (lf 4630618117) (lf 900819991971561526) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 9371900847131911159852) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794697) (lf 138001863180326) (lf 794697) (lf 794697)) (node (lf 136905641320629) (lf 891820490170613828) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5167751181) (lf 1116985074618007568) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 140754334679156) (lf 1827037) (lf 1827037)) (lf 1153061709118554334)) (node (node (lf 10671546515) (lf 6715371534432717832222) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 9371954907919625748556) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 891789699952721932) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 8412526040113757855906) (lf 7379517376979811090472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 1130534357749841932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 140747554996246) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342697))) (node (node (node (lf 1543577607) (lf 12885450816) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 8264961095818015064110) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 108863463579718) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 1044942873609175108) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 2080497675) (lf 900818886352863248) (lf 2080497675) (lf 2080497675)) (node (lf 4362526761) (lf 139650191573046) (lf 4362526761) (lf 4362526761)) (node (lf 6510321749) (lf 7305586267904576503816) (lf 6510321749) (lf 6510321749)) (lf 1157564759124410560)) (node (node (lf 1220745) (lf 98966650126366) (lf 1220745) (lf 1220745)) (node (lf 17114325175) (lf 136353804124246) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 738668412133474318) (lf 7047258149) (lf 7047258149)) (lf 3506479)) (node (node (lf 2751782921) (lf 7527172394363048755240) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 738675560972320788) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 891802890870767652) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3187075))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 1044942876092203076) (lf 7986667591) (lf 7986667591)) (lf 8121131113)) (node (node (lf 1543675923) (lf 954868679756480528) (lf 1543675923) (lf 1543675923)) (node (lf 1564861) (lf 117660629778496) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1044931879700856840) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 10671546511) (lf 112160789856286) (lf 10671546511) (lf 10671546511)) (node (lf 1614019) (lf 1130484879457419272) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 7231799298206673846292) (lf 15369543845) (lf 15369543845)) (lf 3506497)) (node (node (lf 1044931881915941000) (lf 117659019165736) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772262603) (lf 137998775926806) (lf 15772262603) (lf 15772262603)) (node (lf 69826438324271) (lf 1153029267752779812) (lf 69826438324271) (lf 69826438324271)) (lf 112161125400592)))) (node (node (node (node (lf 1335431) (lf 963877533915988008) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1130512369127571492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415253) (lf 1044942872669356070) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9597722763) (lf 1116979577059786768) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 9298167918430513791028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8120967253) (lf 1130537662458789992) (lf 8120967253) (lf 8120967253)) (lf 141304224719037)) (node (node (lf 14295670933) (lf 1144030862041055248) (lf 14295670933) (lf 14295670933)) (node (lf 499765) (lf 9371954905720602493000) (lf 499765) (lf 499765)) (node (lf 140752589668572) (lf 7305649320498383061004) (lf 140752589668572) (lf 140752589668572)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 7084333443002902364200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 140754333794312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757367775272) (lf 1062930883839623188) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 1008913531129298998) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167980561) (lf 138004279394342) (lf 5167980561) (lf 5167980561)) (node (lf 139104933028069) (lf 140750777352262) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 94567463469188) (lf 954857684640038928) (lf 94567463469188) (lf 94567463469188)) (node (lf 7986405399) (lf 112162400469046) (lf 7986405399) (lf 7986405399)) (node (lf 1810587) (lf 792710509358055432) (lf 1810587) (lf 1810587)) (lf 1148555359906676926)) (node (node (lf 12282224791) (lf 92369580261406) (lf 12282224791) (lf 12282224791)) (node (lf 8523358271) (lf 117661971955796) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 792714907807285262) (lf 1892515) (lf 1892515)) (lf 3260711)) (node (node (lf 30239724216359) (lf 8264961092519480180776) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 738675560569667598) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 7305793441184017317910) (lf 7449976939) (lf 7449976939)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 963880284506996808) (lf 2617368583) (lf 2617368583)) (node (lf 1071953480082866318) (lf 105564793733166) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5704818709) (lf 129754184507500) (lf 5704818709) (lf 5704818709)) (node (lf 69827109511255) (lf 1098987168649347142) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 783713206178758790) (lf 1116991671687872528) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120705077) (lf 9150485886046581620800) (lf 8120705077) (lf 8120705077)) (node (lf 8389369941) (lf 7305649318299359805448) (lf 8389369941) (lf 8389369941)) (lf 1157563659344150720)) (node (node (lf 1269899) (lf 100066161770526) (lf 1269899) (lf 1269899)) (node (lf 9371810785588483047582) (lf 136354475212896) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 1071934784022036494) (lf 7852564549) (lf 7852564549)) (lf 3277113)) (node (node (lf 7046766629) (lf 9150485872852442087464) (lf 7046766629) (lf 7046766629)) (node (lf 7047028745) (lf 96767426330644) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 140748494520356) (lf 130307900154029) (lf 130307900154029)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 15033172035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1130534361507938372) (lf 65426780905495) (lf 65426780905495)) (lf 140754200461544)) (node (node (lf 12013707411) (lf 1144019866924613648) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 9150593972437638709312) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 7305793433487435923464) (lf 6510338079) (lf 6510338079)) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 9150539910550412492830) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 85221278269448) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 7231862348601457147924) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 11745468587) (lf 9150593959243499175976) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 1130511268676403222) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735087) (lf 9002902910864219226148) (lf 8523735087) (lf 8523735087)) (lf 286736)))) (node (node (node (node (lf 7158066364012550996100) (lf 918841537910636588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 909383) (lf 1130533259848810532) (lf 909383) (lf 909383)) (node (lf 66528305913909) (lf 107760058925094) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624270987) (lf 810740295393411088) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549291054145634376) (lf 1130534364192292972) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 9445872513900345000124)) (node (node (lf 30238650327059) (lf 1117015860944044048) (lf 30238650327059) (lf 30238650327059)) (node (lf 1024061) (lf 9298276015816687157320) (lf 1024061) (lf 1024061)) (node (lf 827427) (lf 882782497342275596) (lf 827427) (lf 827427)) (lf 3359007)) (node (node (lf 95119098552453) (lf 6715425583125804515368) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 96767426265100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608430249) (lf 7305649325995941199894) (lf 128108608430249) (lf 128108608430249)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 1116999922186387510) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 136350985551916) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 138004682096678) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205941) (lf 140753461706862) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 918828891447050372) (lf 1144008871808172048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465887019158) (lf 117659958689846) (lf 104465887019158) (lf 104465887019158)) (node (lf 1826971) (lf 6051171642093026263048) (lf 1826971) (lf 1826971)) (lf 141304358969569)) (node (node (lf 14429905047) (lf 8264916051025648255006) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 9298167936022699835476) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 792716007318929422) (lf 1990851) (lf 1990851)) (lf 3326251)) (node (node (lf 88859811120685952419553314) (lf 9371765736944066543656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7047028807) (lf 138000521609230) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 1153029266813255702) (lf 15906726059) (lf 15906726059)) (lf 3228021))) (node (node (node (lf 4765048839) (lf 954875284275494988) (lf 4765048839) (lf 4765048839)) (node (lf 97318524526761) (lf 112161863598126) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653364932) (lf 134152231018612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975031351) (lf 1099008059370274924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95668115988614) (lf 900819985864507408) (lf 95668115988614) (lf 95668115988614)) (node (lf 1405189058061565992) (lf 9150503900445091135552) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1024093) (lf 96766150361096) (lf 1024093) (lf 1024093)) (lf 3219847)) (node (node (lf 156136825323532) (lf 7379562407478526738462) (lf 156136825323532) (lf 156136825323532)) (node (lf 17248559295) (lf 9372063005305799114848) (lf 17248559295) (lf 17248559295)) (node (lf 16443580645) (lf 1098975075632054286) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 128104984289445) (lf 7896125290236420390952) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595131529) (lf 1130531059751780372) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127393965) (lf 1062946280089419812) (lf 139104127393965) (lf 139104127393965)) (lf 3359103))) (node (node (node (lf 9740205152083120300036) (lf 1135030264486920288) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308953267) (lf 7822284277342989189172) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 1044943975603830854) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754200461544)) (node (node (lf 14161436819) (lf 13422362640) (lf 14161436819) (lf 14161436819)) (node (lf 2056383) (lf 138551351017536) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 1153049057083326472) (lf 778271) (lf 778271)) (lf 3375377)) (node (node (lf 1843393) (lf 123155906297886) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 882790748243132424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 96766955667476) (lf 7986798663) (lf 7986798663)) (lf 3342661)) (node (node (lf 15772016811) (lf 9298275998224501112872) (lf 15772016811) (lf 15772016811)) (node (lf 7315496973) (lf 1062934734277804054) (lf 7315496973) (lf 7315496973)) (node (lf 131407344877742) (lf 8781695104366632828964) (lf 131407344877742) (lf 131407344877742)) (lf 138546787147792))))))
set_option maxRecDepth 524288 in
private def p26930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f161b780431f891df63c2877d0cc13f5e7cf8f971e953f563bb84570fa21e2c2524fd38b6e17427e8c0ef02553d2e2c081851e953f3e29a8537003d3f361b482bd1efa3e847cbcf970f093f2e0b78f4e9f931ddc3e886f100f53f1e1b8855d00860f647e2c40d072d102e205840509953eb62b08fac9f8708ec06d4fc1807e02e27dfc17301b13ef60298f9e9f771a543674fb9850a0d6416e4fb787b216b23e5c7670f951e7e3e8879f0a491df63cc87c88c4f00a422a8f8f0c4e1b9e373877c8f871f3c3e14fb58b0e0f642b085ae9f67025c06d4217807e026410b80b69f63000c0954faf830a01442c08f4a80ff16ec2f2407d80fa000403f4fad87b216a27d5c36700520e0a7d4c5bb0bfd3e9e38a87209f4b07fc1854f3f9e7e1dda7d1c0291f1d3e860c2858303851cce0c282b303861ccc3e786ef00f93e7e1b4857f08de0e7a7cec04702a13e0e7c1873a9eef15e415986731eee3cf47c94f9b8dde01ea3d7c6f70ece1ebc2c94f998446085c1854f978f321ce27cac4bb081d3e4e2a485949f23178c29c864a9f1f0d9c2ab845507053cd61b883db1e69121614286508907120c25c84849f1b11042404f8b88ae0e0a3b8c36f0ee13e26027812b000601ea7c3c03f1ea93e1615e8f769f071d9c3d785909f030da41cf81271eff1c343c14f7d8afe11dc1cf46f59ed2014c3d6807b058f1e6437a42c5858a0be41634f7b806e3d72792c1831e493de6325827b0c9d3dde0c28f709eeb061415a81d103863cf42cb4f73830a073c0e08f4500f53dc62bc805b03850ea61b883a89edf061407782b303863db60958f6b8e6e1c363dd870c855b01a41d642ab855a0bc41554ae99cee05aa507c1390a161202505ca0f150e0c745054a0f86260c341878a0e925b12d4257834f0d6506b60c580410359195606580cd1259193e32a852b0c9d1f663ec87458f7a1d1230fc61d0c3e2ba27b4c5770b293d9e2b781b49ecb025c05b4f6386960afa7b0c541003d17a62b3840d0bd11f9612386830fc9065e0c1802d0412065a7afc09701ad3d7604b80ba9eb712f41854f5981b607e404b82368ecb0bb43b987649eaf08c411c81f901713d5604b80b89ea7055c05c4f51888618427a7c09701b138ee3398e3a9e9b06340fc801e9e970ad40e14f49802e1512047c08f01b53d1e13b830a9e8b180437748d99e8a236430d88d29e8b187430f89149e87062c2a24f4180f21cae3958f3f8fa21bc279ec6010f493cee03c87818f021f3c3774f05802a3c1279cc1f704a53cde1478be29e6b00f41cc4f338b0a16aa1c0c36707013cc63e787809e5f12dc26484109e5b0ad44d74f2b8306065a794c5850b51182e344860a9e4f0d9c2a683c70701182e30584ca9e4b0a3c2a7803103313c8e2a683cb0b291d4e16f87330f9e1d4a790c1f7013a035a78fc6470d3d030609c850b02ed02f605e800b01813c76273838708213c6e34385090d653c6619f80d102d93bee1998efa8c63190c31885449e2f0c742e686909e2b1a1427486390d453c4e1a486b48dbf11640b046a189d61a8236ec0070dbe1b72788c6870d6612e43084e3b8cd638ea787c3530d6d0e4e2b083929e1b153c0cb4f0b86c609aa763c6951d8d3c2628781809e0f157c2d54f0580360362781c27f06153c0627384149dff190433d4efd84ee0b0277dc31306b51e3677687548dc71b8c3c684a08d6f1a1c35b4ef986b206023abc7bb0ead3bde1b7818b0092007a77ac29b05420c2a382c7d10e091f0619081808dcf1b9c3e04ef39dda1e9a778c56f00920e5a777c7990ef93bb63e8872a9dd705bc06e4ee98b0e3b82398c0f706151ba637487308147055c0514ee78f761e32766c09f01b11c7e766871e9dcb0dc41d54ee38f4e164a770c37107593b7e14d856d0c1a194a76ec19f003d3b6e2f582589db3043c08a801e8f8b139c23043b186e20ec237ec7c50df91c1e3dd87068f6b1f143da4ed796b2177c51b4ed589c61042769c6850d413b463e887769d9f1ed43e287788e871f5c3a14ecd8fc21f4a765c26306c93b263be87990e5d3b1e27584169d8b0c8c7544ec389423b063bb87d10f151ac634386b09d7f1ddc3e887a69d7b054c0ab80d89d7716ec2f14eb983ee09522d9c1f70bba068411845b18b62149c2d94eb78a6614e42fe4eb58a4e14a42fe4eb38dd61f6a758c0a50b8e3aa2757c7df0fa53a8618b8ea09d5b0c0412e4eab831a063c1854ea983ee08d2753c3f109953a96342832b0bbe1a8a3cec6810f393a8e03380d89d431a0426f861d0d1d3a7e3b587158fae1c5274ec19d064e08ba74dc37306ea132a74cc0b5034e08da74bc1030c26118a74ac2771d213a4e06584ff1d053a460fb832706153a3e26f81609d1b08d40ce826a8f3b137c34747718ad60e62301c7290c031f3c39940df8c0214c430140dd81ba004c06f46ed8dda1dc236dc6db0f3a14923f2c6a90fca1d363de874c9d170d4c1a386ce8e931f843a44e898882118a743c1a303d51f563eb87d49d0b018406c4e83866a3a061ad8e7f82da39f63b48e7b8fc21c7a73cc16d1cef1f9c392c79b0e491f7e3f087de9ceb0bc41604e73864e08c2738c35b1cdf1f7c3f087689cdb0ccc3b7c31106b602ac3b781630dd71bac38d4e6b8e2a1f5c3804e6989a60c440b04e6789ee0cd40b54e6587de103a731c42b1661) (q (ReplayFast.packedGroup 6 0x37fe21283b10b1237fa7b4c54d0ce6070a6fbc54b0cde16526fac02f1ed937ce2ab83829b4711cc7004d1b88e6378a429c5790b0637c23f0d00b0fc205344298d3b1a9611c402e814f1a6a351415985831fa23dfc1cf485390a61f84805814f0842376c68d87a31be9346e6bc85610abe379c23282ab1ed237da68bc6730b3121562378da290a7402c3f08853029a053c42a8d3b1a6a35346a28f6b1a95237e2388f6e90ab346c2108df11af2373c0e886730f7a37cc80f47e18fc23dda429d025029a3ddc81490251eee053446f8ff9029e346c02a84211bce345c6bc8367005e02441fd80ef08ae0dfc3ba86d910a62154815c4e7204f11847eec4c10821346e2108d9e9a2311c42398df891bf40947bb814d029e0b1481680551fba237c0728d151a3640ac6884fdd9c02374415e902691bf237c6e68d731baa0d9c2a682b708e63f7246fc2b311bd40b66d08d9d1b4636642a680570f9940ae2a687cc9eef3c3403283af1eed40960a690250fc240a669d8d4f1a8a0af423982c5155d409621090251ff21f840a68d9f1b9e0acc1628df9204f11cc5575025829e402c3f0814d0842367c6f88d171af20154048867301de00ac8118dce8b33166428c85969ed7074415984711ed5408e0c282b31fb207440e187350a3a1b7280cc45d0ee1402e0328ee49f2f2c440918ab08fa319a43e847e18fc23e5c7fc83b91a953fe603283ae9f2f3e5c03280810fc215846fa8ff78b0a16b27fac14f08c53e5e7cb87e1075e0ee46ed4fcd8a1a05da6fac421084a37d27cbc7e1007a3fd23f0cf9700ca1f827dec3f10145305e60a8c1709953e5e77287e09f030acc15a8da29efb0fec1c04ebf9d7e3dd27bbc3d1078a37a26f9ce951be53dd62a685929ee739d41b24f6d87f63c9a7b4c45705262a2278fc5850b6216b435f8eb49e2f37740e88dca9e1b0f141dc8de6800f1c1c00347e187a20ee46f843af8b0e0eba36fc4d30dbd182e74d860a8faf01747c04627879a189a3e8c5791ee91f3e0288f728deb0f0c37a4733839e1cca3e6c57920151d4e02887528f97017c7b647c780be3e5a3dec1d11eed1eee1df8f688f4716147fc4469856a11a23d0c0511fed147e02d851e8f33017c7e6436986d23df23cbc05f0f951e560c18f0c8f271a0478b47738d0a3c7a349c6810d25066e0c1819a832b060c0ca4199830606621bec36706f90dfe1b3837e870b0d9c1c241c5830a07120dec18503790e7e1b4839e838306140e041bf830a06fa353c6830d4d16ce12f85b28d1f1a0434746918d021a42354c6830d511d9e1e590188e4f1dcc393471d8ee61c72370c7670dc11d6e3b3875a8def1d9c37b46e58f321b923c7c7990f1d1e163cc87848e1f1e6438747038f7a1c0a3a8c7cd0ea11cfe3eb873e8df31f5c37c475f8fc21d7a04ac7e101291d8e3dd87c68df71f4437d46d98f9e1b62292c7a30a491d863d08524895b1e5c256475f8f2612b239fc79509590bb63b182ec8e7b1d8417646f98ebe0bb20fac73d03e91b8639f81f4812b1be404a40078dc2001a36cc6d9000d1b9637280069f231a542b28f909f43017c7d04f6787823ef2156c37105593d460c58f668aab1a247a841978aaa065a060c15301811a8634286a09e3313fc78c4f2583ae3c92789c6871e250e4e1b783928203055408046118d121842101c18d04051abe34386ae8d671a1c35946b58d0e1ad20dac18b036906ce0c581b2835f062c0d741b1831606c21cac36f07290e6e1b7839a8b8b1a2c2e2469f8d0a1a7a34ec6850d391a6e342869a875f0dc41d74283831e0a0a226c375089905de0a981768d471a14351479d863e1e721cbc36f072d40861a78f1a9de30dbc7784ea589d63a9280fcdcf1bce15e47b8405980b2017c6a2501d86020bec160500d888211f2804c12f003d3dc61e5900c84731b5431c86d2838715e40c29009038508ce11982f304713dae02d81851fa23dac7b84f8b87963e2a1d5c37108d60eaa80dc0651dc140660198f8aa02f16247704fc58b76178274ac5671f891e6e1a58e948e371c6c176879b0ec540560b780d68e771d9c39d4fd983a23f62809c3f10829404679e8592a01f1424787500d80663c8c75f8f8aa01707443348f4b20133cf42ca47118e2204aa7c5c3670a9a3e2a803c02900f53f7e1b48fde8c17182c26580fd089903e607c84caa00b116c1c1c3670705400e0c281c29fb306142bc8fd8a003038c03c4f698a9619b47b44fff804a01ea7fec09b09950eb61b883ac9edf016c7b74ffb89ce118a1d6c3b3075911a60e780510b0219942344ff983c616b27fbc2930cca1d4a3d9c7d10f653fd60f1808c9fe7155c22d86288ea7073c15a87531e953fc600d80e09edb0af423b8f6d1f411d763f0875d05d93fbe2d185449f5b161c7d64fed81de115c019810a9f2f11c47cb4feb8aba01fa7f4c5390bfd3e5e1b481cf0b063e5c3e5c2b31f411dde1b387768f930dc42c383dd075911a67a586090cc21f2c39d446588ca12c4234477788ae00cc250878b0f1e1f443cc87770f920e0c28d86609faf017c7eb4fe781de115c09584a10e231c443b3879087330dbc1cc4f979f2e0e7a7f2c5290bfd3f8e26084bb08f93f8618082528b5f157c2d74fdf88e20e7a7eec03308ae03bc1c1812b0eea1c263e787089fb711cc330451f8a3e14647ecc2b30385) (ReplayFast.packedGroup 6 0x11c80c45598522156282bc55f0cea16a2817d041205d410e0358ee8a05f3974715857d052a34048218d3300464124819903b1ad240bc7cd50538ab60e02817c601038240bc829503b8afa008c071903a8ab315640cc4f7d8ab63df282ac6011e6207046f6905384763bae7758dc6a0a3045c154504f87de1712826c2770585412e1fd88a48f1b1e3416f5049852a3404823c0511c55410e14a8d0107a639748218e2b0afa0a54680805103be38140139033207a35a404b904700f61bbc300902f1b8e019c80a5047852a340411d87cea08738ac72e9043084a35a2821ce5d0afa0a5468080512066025c82090432072395403483d91ca200a403d87cf0dde08ec30080d7205e05bc6e35043a08641160b780671e9d410e6e382c5056626ba820c29507a6340281fc5611ca140f62be805101ce40ee12180791e8a070281cc41f1cb940de7288295079a3402802d0051cbd40d62c385aca0670a5468081cf1c5540c6019828f033140be02d82b3200540b62b681b2a05312bc2405025864e3aa2811c1171d11407e09981009fcf158c0d84fdf806a156c7e8828f0efe1ba40cc4fd188ae0e0a14ac2951c793ece23883b9073d3e062b781b29de70bec11a4295852a38aa771c56f0361237e10f81b0852b05347718e591b8e0a5472a87c980ca1f2214ac14f1b2e0a5446f8d6900ae160c6f684710f061c341598fd09dc7074477146e38dc61e0a771c5791de60a5446f8d6900ae053c6cb8ee31c0a00ec3398f711ca215bc0d8821f1a660244015814d1b8e03bc8114ee38a9e3c942bc8eed1dc53bce14a814f1b2e071c0f181dd1cb238142bc8f251de63e027bbc1991c090a561d988df1ad2015c0a78d97052a39641df8579079639547288065007a02340e381dd1c0a3c9439486010382090c80b8e5c852b0ecc46f8d6900ae06140a78d9703c63ddc72883b51caa01942c3808d0b5a00ec01b855f1c0a34cc72f829501223ecc7e1c03306ce03bc0038fec9eef078c1d988df1ad215847ef87a300ca39742148e549eeb01947744e6186c6398248fc06507ba023246fc06111be071c48f8e511fbe3dda48fc8df123e38147ba8f779cb207447154f7591be071c01d8f7507660f742b18e2b1caa06c42c1821f1a660fec7bb814f1b2d3dde6bc8fc30ee93dd646f81c700c2023401d8e05123f072471548df91be078c72c891f1ca20f2c48f8e5111be077470281e31cb23ddc01c8f74923f237c045803d11be077470281e31cb2247c699802d0a9e38ac7f38d972032052c72f8dc70522016c0cc86031fb13f9e46f81e31cb207747028f7b1e4a3bb43d383d11f01237e030814f1b2e237c72c8fdf1ca200cc7f3803b1c0a156c14781990e5a1c1c7f68fb29fcf018404683b31eed3f7e01e83df0119237e7bd814f1b2e19cc7b88e5100c200f404683db1caa237c7154f7780c23ddc72c81e31c5602341ee8e5511bf160c0a6814f1b8e237c6cb4f779eee3dee2bc8e2a9eef247c7bb4f759b2e3c943978eef0ecd247e01b80971fbe3dd40ee8e2b1c0a15e448f8e51078e3dea48fc3d10a9e15e403085930f4e1e943d58eed123e1d5c7928e551b2e0f6c80c8e5f0ce6052c14882df0566371a7bacfdf012e00dc030808d07663f9c702854f1eea39441ed8e550aee164c3d2891f1c553dd60308037011a0ecc7ef8f749fcf018401b808d07663f7c04b821f017606c41c48e511eeb3dd47154fdf812e00dc0eb8e051fab087c05b4f7b806a153c2c987a71da23bb41c08f2b07e608147bd4fc39e6237b47d9c14d1b8d3e060ee8e050ce6153c2ca4f7f849a3eca7bac5791eea1e9c3d28ed10c021d9c6cb814b136a371a7bbce011a653afe2bc81d30381106602881d31ffd104e20984b30831381e238857f056e1dda6bcc0331af1247e2c1805f0c023f0c0e0491b9236247c244891290ab11c442a4e019d7e37d26ffc7a71da210b47934df986c606026f6c05d1fbd37a631585448eef19ac3bb4de78e8a1cf26cfc14d1b35366613b82a49af709fc2aa4d4f83fe15126a5c5c3013302641014d119a22367a69dceb51e6534d62c282bd8aba16aa02cc059057a19ac6a747e188e2366215ec2bd00b210843f083dd0cd637e215ec0590fc2108404182bd0ce637c2429c3f91e4d0af62128dff0762199c2c48e0680b31f841d982bd07ba0f7c4298d451a96352402c8583029a34ec238839f0f063b9c0a784a108ae34d2429c7e1057a0f746f4842110a535e622b837e90a71f8415e83dd07be379c1d9814d1b3e015c0a78d79056634447f342bd857a1f841d98d7b1a8a35346a5885300b2053469d8471073e1e1c39d8fd89ae73e7c2378d729af70af46bd8de98842373a6bdc2bd1af610846f84dd58a92163a6bdc2bd10a605340a784211af2367c0e88d111edd35ce3c18ee709450af615e8dd10fc20f6c6e683b31af6053c6b94d7b8ece115c3bd8ee7029a12846cc84731ba90af63f083db057a35346bd8d489b4716241d84d7b8af207447918f710f4a34d4300814b1a7626d602d8fd8857b1f841ed82bd136a0ecc0a68de9029e368415980571af6368c7f34de983a20af26becfd50ecd26d60e88de8857b1f847bb805707b60ecc15e8e011bda15e47b48f711f02052c6be42bd87b60ecc0a6902d058a0af423989b49eef022c3f04f6d89c211827b5c4e3081d))) (q (q (ReplayFast.packedGroup 6 0x947288d970ade0ff43c383e707310ff672c8577052a34041e18ca5004634cc39d823b008e025c3d680db00ce0ff46e34787a066416239dc2951a0239641e185771ad20e7c3c3873b20b535a614a8d01194a008c69980251b2e00a472880210b8638140238597194e328c114806708e2371a114c0970ade0dbc0c5801f01ee04340da822904320c2c12880da994b0a546808e5907861d943778f310aee37b472c8577052a34041e187650dde3cc41cf846b0c0240cc0238dc71c563e8475f82af047623960b787d780ce3fc40a34765a0660a5403d8d0084e3153c01386f10dde3bb4300879503323afc18a81f304e11d2e39782c720cd170e14a819103d603d2138c57900a23afc80182710672170a07ac597008e03d41268e3c81eb165c02380f500d216241d880dd01be142c1aa86b31e1638f22e1c6f904831d2c12340f59caa090414a8d0101ea38140138e2b00a240cc7cd80471c56160c12082951a02014481990548a3f161433a85aa8a3b14143594241808e165c14a8d0107660fd472a83c3048239621fac069202d09062cb8585200103d62cb82951a02090407a83b3202e39541e18e590b0a158c2d640f587ea365c82e8e5f052a34042cb8e2b00a203d472a8241202e147472c854b0af216241d8846b206619b42ca87ab0f5a3b9c163807d0866128a28ed033052a34041ec8e510a3300a47e48f8e87eb090407a8e550b2e16241d8846b052a34047158051206600941fa8e510a32396403d84570de63b9c25086630ac616aa28cc2951a0238ac0289033084700947ff8f3f1f150fd612080f51caa165c80b82951a0238ac028903307b239647ff82c70f5a345a07ac2951a0203d46cb8025008e38ac2c1824107ea1f3c11d842300364052211c0471c56160c14a8d0100a203d46cb8025206601ec3778f31073e11ac3008fa1055e0fd4120816f028d05d622d8df281eb146472c85630b2e161412082951a02011c7158051206601140d983f505320a7c07a81750dde108c03d417581ea165c0238e2b0b060a5468080512066329c65186011e623e840e0839f055e08ec235814702ea0c2c2e185fe8a33011c715858304820a5468080512066329c65183f50a32365c012807b0f9e1bc437782c704763b443008f310f5a40147d0839f055e11ac6fb8e5f0a3e006c28e8175028d147e80a80468a3b002c04e8ef5036514661209033008e0a54680905d01ea397c337854b0dea108e01480231ca234cc04b8ef68483011c71580691caa160c14a8d0100a240cc0338dc7048239641e183fd0e72070411d80dd02ce108c00184710fad108e14a8d010786160c028903320c601ea1fec7851bd90fd67158dc7052a1f1c68042418b2e011c71580691caa019c6e380092066158c0d982850f2e0acc39b875705be198c7994047a066011a079c5790ce63c8a023c3fd04820a546808d69009a011c728802907ea01e437786010de23bb471580f31b8e0acc7ec851f037a396411d906f1c7903ce0a480f287fb0d6412082951a0235a402680471ca200a41fa80790de61d5c37786010de23b440798e2b029205fc6e382c50566147c47282e1092e0e0a1facd69052a039c6804241a06e011e8198d69052a34040739041207e011c1208e58808f1bcc77380f3008e35a42cb85850ac241042108e5507b20e6422783a908d612843318f2884831bbc3008e2b052a34046b4804d0af2090480142b18a663fa2120ce2b01e60acc0a48dc6847b00941e68fd082b301040d840f381e6398471e40f39b2e0a546808e2b039e00946b4804d1eee146428e80e700ea1bc43778eed0c0207048018e3d047608f412082b104d2081407981951c0903ce14a8d011b2e009471581cf1ad2013407380750de21bec0c28ca5040a087c699809101621b741fa83fd02b203cc3b28423095941b63b4835a832b0a3c0ca4f779c7a0a5468083d31c560a5468081cf1b2e00946b4804d01ce01d437786010de23bb48368e5920de08ec0de85970b0a3b442108e551fa239442b083d90b5a23b40ef82c91eed41be135826903be08147958e04a0db0a546808d97004a38ac0e78d69009a039c03a82c70f5a1bbc30086f11dda15e479283d51d7e400c7028e3d0b2a08ec1358269059a0b440ce88cca0cb15bc832506b858e01e2834c60d050540162a3856f0ada4014728505d808a15b415181b2a07f0a5403e8d00a07315bc024839aa05f170c1015001852a34041d983b7207e16b272ec023009a40022cbd039058e1eb482e8e5d205e39642b990330ce6165a81cd05d207234cc81982951a02419e074807ca0cb01241cc50638dde41867988dec8f5f008c2b980e90f5e01e282ed02f1cb20a541eb8d00a07340bc72c82951a020f5c82e9033052a340481c8d69009a01ec81c90611ad140e682e90391caa40bc72c9033052a340404b904900f61bbc3008069052a340406d823b20b5418614a8d01009a40bc72c8e5d0dde1804715905f84863afa82ed0391caa0a546808001205e396472e84251ad2025c03480db047641743d2860120b5417614a8d01004a365c0148e51004e381481c8e550ade39742128d69012e01a477b80f701b63d3c1a8902f1cb200842b99033194e328c2c985970a96198c72f845d0546193c0da832b04320c2a82dcebf1c55416622e87bb1cbd40be8178e3ca033) (ReplayFast.packedGroup 6 0x2e7c0c58c0d18520bd4183822f0392132425b880b101a02bc1ef84111021155e614805f0b06062c606815502a618047988ded073e2fc42358147055e07247d04367973e062c6068c2905ea0c1c11781cb101602ac3f540e182aa055c7e7407f80fe312c3a58b7b079a1ba40e38021001e00440cb855d173e3cbc1fd80e106ce16ec69a85450bc2198c303868d0c56317c2ab862686cf312c1b3855d096e0c0c2628c5b0b56319c33a8c5f08be1844631855708aa3e3c30485450af621743ba85b50db503862c380e10e5e313a070c30705fa055c0a9858504aa03823a5c07f0e95207e29885e68e97312c01d803917ae0bd4183822f173e12dc262845708c23cbc1fd8a0d0156241a374c07f189600840cb855d060e0bd43a585bb103e2dec01d8039045e30345eb85e50ab6115c1f983850efe1ba4818481f8e96065c2ae85bb00fe01bc6258b9f096e131479783fb132217945eb804b08c2067c22b89dc8e9701fc6258b9f0e962dec1e683fb13222f5c40f8d7893230f340108045181a3df440fc77f0dee419a40ec42917791d2e03f8c4b173e0c1c17a84b7098a00ec01c822f17ae118422b8c5b060e0bf46148255103e2ef41218a050156230a03fc197173e0c1c17a8049007a08bc6068b7b03aa01fa397c421177908f615a899e80ff00f45bd802100fe08f42c38c29189e318c1bbc46f0a3d01fe2ae838b07b2313c20f807f18b508f601e8b7b0092303401080e907a601f43788eed18ce415c2ac8c5e832f207462b8b9f047a312c01e8b7b032e0ecc1e083d70e5d065e01e8b7b009230340ea874b032d08f65cf8c57103a00842a983770412303401d804516f62f5c1e6823d0efe1bdc055807700a230a2397d07b18a50dde25b84c906ee105c5cf8c570802207417a8307046a1cbc0228bd706ee12dc2628a1e8e5f12dc2648377082e2e7c62b8401103a008417a8307046a28345bd8c0d0802154c0ea819713221cbc0f78eef07020ecc1db907b9dd2313a506cc0d00722f5c14782f50606283283cc3b300f928361528a0c943f118422b8a1ea0ef10041e7838098233044024803d16e530465bf803b1821207e0ab815301c1207617a8307046a132425b8c57173e207c20a8c0d04120ffc40e481f973e315c17a8307046a13240aa84b702ae062c77b801f082e312c200881f01561fca40ec15502ae207440f801ea0eb0f6c1ec81e88ee713a419487728dc711bc3718f9ea0e702bc0b15071822e0542837c495092e240282dc91120b3125c490505586ea0dc423f45c18d16170426550498546096a823c36f06e6103a820c6330c8a15123f2c1f3019a1f9281fc5330a4e194281bc3e907c6161c1d847e5868217dc3f2421389a640ca107c21305ca083a819c31b0156058a12dc56d0369095e12d82fb04ad405680e8254a00b0d4c35a50039cde1a9a7ecc4e51fb140063a482449fff11240804ff9827e0b0a7f8c3430a021aa27f4c5690361365e0818d969fb31b247694edb81863b6a3a7c2470e4a1d3a7e8c1b704891e4e26d87929f93135c3474fb78d8a3e6e31d869e9f17141435b4f7b8b8e1a8a7bbc6e50a493cfe19b8e2b89f238aa785c6130f393bd619b86a69dd70c64312868e9d87141435d8eaf869e1aca730c4bb0829397e2b383989cb3047416247658a021d9272ac4c10829394608b84629abf03746af4445888a040271ec1cb1c1938ae32b86a69c0b137c2e386909be71a541184dc7833a0a9a6d4c44108fd365e30982a88fb31f641064d69868639e43534d338b8e08d2680c5f70d51333e32c865f169d329e1808230994b135c30d868e8f9f186c3ce47879d5e1a3a3c0c65f0d4d1d9619e86590d4d059608481648e773ad47fb46fb8a7217822e1c11d0585165e2cb85c300be017466645c38b2e338c02d8cce8b2f013c02880531b51147e02883c10b0601ec3c0839e890b115c0198ec307050ff62b183ad807606c214ac3dd1ff108a62b08fb683331564148878c81eb157c28f408f806a15647648f8e808f165c02380f507ea395414a8d0107820a546808597008e03d41fa8e551c56160c047904920661d943e786ef04761804798822881eb0ecc8249033052a34040cc807b011f023c07a82951a02009c70281df1c790666047819907b239543778601075a4124819823b1c56160c0e043ad811e06643778f310c020f6472a83b3209240cc0238e2b0b0608a63cb8fa1073e08a46e34199811e03d42d385a50766165c2c29033008e0a546808e51005238f412681df1c0a156c2ff8539075a1bc47688eed070615640cc844f090a397a1d6d0490ec908a6157846b11c9023e14a8d01208e38f41fe8e551cb2165c2c4804700d20eb414a8d01011e365c01287650dde18041268e2b1fb23baa047ce5907fa39542cb8589008e01a41d69033052a34040478e510052153403d82c70f5a19cc72c85970b12011c03483ad20663dec2ca408f8b2e011c03485890b8638140228e59075a40cc14a8d01194e328c1148d3320ce1bcc77386fb20720fcc7bd808e8df7165c02380690b120ec423583ad089e1174250866d1cbd023e14a8d012066328c6538597008e170c702804500d208a469980231cb216241d69067058e1eb437886fb01d215bc6fb8e5f054606d471e8205049a023c05843fd8b86381472c82951a020e7465280210052)) (q (ReplayFast.packedGroup 6 0x7041218bbc87ab00b4034806b032e30a45de8c53173e2fc41ea8e5d0dde18047c28c62832f02bc0cb84289067076c629442988521ebe5bd81cf18511dde02087ae832f02bc4198197085220620cbc7770bd6071c110839700120c1c17e8ebd032d1dde21481c70eee20642c285bb0aba0bd4181818b072e08840228011035e178c82082a88eef1ddc0e78c3c8eef10a43bb81510852071c45247778852071c3bb88a59032219602283968eef10a40e387771032217602483968eef10a45b681c716fe217440c839700122ddc0aa82fd0606054c1608b93028e0ad42c0846b0eed217621481c707660ed43018b82906702bc21487ef8fde2e1c0e88b76903320645b981c916ed1f5e0ab87d68dcf1b9c7f9481983aa073c60447ef83b6073c61a47d7844e02da3d7c569045a06c2214c14d029e1f5c3f7842907be0f7425f84c508fe071c17e8303057e219440c82b303921ebc238808310651ebe26484bf096e131462787af182d20ce0aa8157106620d400f4819898a12dc230815502ae2f4c6188819185910a60e387ef0aba0234030806510ba2ee46188c290f4610a461e485d90ca12fc262847f06060bf415f81c7060e0acc0e488a504a6313c5de847110ba238a452c55d0f5e1e8c60a8bb708523082432c1c717da07245f887af17d1206622b847110ce2194041801e8fdf131425b803d08c200dc17a830300760a9403781c7099212fc17e82bf0fde2fa45e78c091822115c15980870c062ab41da8c168fdf131425b846102a6060c0e48bed17a630b45cd828f08ae29cc469894b0242029c7e147d7838e1f5c62987af1832072461a47d78fae074461447eb87c202323ebc1c70f5e075c0e88c088f5f00ec1cb46038aba40d21e4c8a517790e5e1108fe88453161c1144271860e0bd40ab80b9017a0104118419784ba099a085c037011902be1388bc7143e065c0578bab0086042c1ed806501c23b82085c271178e042c60e8b8b004e039c0268a0518721f5c03c86ef0c023d2c6514197896e13242078c7304e22f1c0858c1d015e2eac0cb8f53040a00dc5c580e7079201340ea855b006a3d047954271821630740578bab099212dc0ab815318ae065c102839700d209c406b8c73081e08ec12680350ab63d4c64e8c39006e15f45c581cb00a2180c795439798ae054c1cb872f849a03721cbcc83083e3272138c0af1756010c1b78c57032e042c60e815502ae054c03480d7003e038412f8c39045232440e68818832f132425b8157017a02dc021840e821702bc5d5804102ae3f5462b40af8fde30e43978b8b039e02bc3978b8b01d20e5c5e384c9096e029420a815502ae09c4648810b032e3bdc0ef904b18e5042e028806900ce042a138c72f171603a4011805100f21bc476880af072e2f1c26484b7014a10540aa81570b1a37d46398ef71de201a41f340af8e5e2e2c01180e9072e2d9c60e80af19220f540ec854f187201443d7827100f102be61c8c1d0fd631cc3f78307014a0bd411b872f1716072c05747ef8e5e1f5e1e98b8a815f1cbc5c58051004603a41cb8bc7099212dc052841500f21bbc3008f31015e054c1ec8c830b063e847d9839f03820abc5ff846b04761f5a3f5c72f1716008c07483c91efa1dfc37b8c3900a2072c03c472f872e2f1c0ab81531d090e5e26484b7014a10540aa8157012203945068b8b187210942108c9d19060dc42c48065072e3b8463983dd005e0fec6488df50ef21bf405882050e5e1fbc00f472f80762644397439780ca00f43f583db0a5e0e5a50fc4211905283661c8a0507a639743778601009a3d2c0234a05839e30e203bc3b300ed26460e68c1c92a714040b645938a92074c2c9490789be0c7c34848f98246197c601476d8e8a1db2452c4250842321a399c1530301042e61c8bff1906160c1de8732800f001c085489d88e2147a42fc5831edd20460168307097e0bf42628b9f10222ef40718b7b00c601945f88253189e11fc238885d98522fc417e830302a60afc159895301922932408c06100d2019c5bd8c4f18522fc43e3c3c10f8d2036240900a901720341e5880a901b31ac1df8c6e90170ed463f47eb82aa055c1b7803d003d1d2e35c869e815f23e405788b28e5f022445280af11391ba628b83650301180e30181c08c4f0114824448580a63cec7b3407f8b0a17f2016cb9f00fe314c0168b7b03b60f5c83382c70f5a12122abc5771e4512163398485189603cc614448582aa055c77b8c0d0a9e16542bc8c28805b01fc6298673173e0c1c17a83d1090a062c1178c0d1852079c016854f03ae15e4406859510161e9c3d280af1da2155c1c08c4f07b6312a242c07f18a60f44313867302aa055c00f836f06e2312c627854d029e05345eb8bf108e21212313c03d007600e46258c0d17ae075c7ef436782aa055c29f8f6080ff2e7c0cb84c902aa12dc0ab807f06ce007c1b78c4b08220fec1b78c4b0a76157425b84c518ce178434a8c5f08be115442f460780a6075403d45b5839e01ea1b3cb9f0316303401682f5060e08bc29e807f01c2065c2ae8367038e16d41d985e51e5e41d41ef8c4f16f6014c2ab80e90dde01e22dacc290316303417a8307045e14f42ae82fd060617942f185a91e5e0e6431c8c5f05820a9c6318291056a20921b3c07f01c2065c2ae8367076616b21b3c36716f6) (ReplayFast.packedGroup 6 0xd4c3438fc70dae09c42f085650aba19ea138c32704e221e412f8fcf01ea16847e184c5060618447a182a69f9f1ccc7e18fcd8c7e19ea7d9c50d1f653f1e26a81809f870c9c7488eab04f615127d9c14902ed09c60fb8327204a08c4138818b03523a4413d8fa390f215127d0c4e7070e314c22f474f9e320cfc3a742b9848a0ae40b44f8f987a0cec3898f7d9cf605b27b4c31d09b6173434887db0dd62eaa101c3ef07e2080a6a7ceab1a9e0c2a7b0c0cb12a93d4619a833112a93d260208fe69e830ccc1988a4e9e7709ec1854f2f819205b2591c88716453cae53280c913013c9e4cc8f1912693c8e2168b2a9dd7033406589429dc7299478c89809d7f221c4f04e9580860e6a72ec06110c939460db8e129c0f0fa41f080650761380661e8a369bdb032c27f816c9b8f07ec2ff4d978a1a0d5435b4d7d9e1e35e62fd85449ad313ec6434ca383f6413a64ec0a51295324627d816c990f032c7414c838bf2413a63fc4ef18e7032c0b64c6f8dda0d6a635c1fb0b89237e02088de98cf03341234c5b8246315e27d816a98a713042074c4b870e045c2324c4386620d6c3b58715187b137c8194c3984ee04dc1614c35870e1192618c301046d30b614c82368f3f185c3cf4c2982063a3a610c233046e07dc1354c1d8322083a60cc26f055130560ce81ee9823012405b45938af2164a2dac0510b69181e1e08606890b0f0424243c7878e3802606c3cb1af91e661e58798981315cc6ea4c03869e3fe25ffc08103c91f9627e87e497f314046b440f383a203ca5fac3271b8d10661eb8418832b00c40ca405d80ba3eca5f6c05120bd07d60c381f48dc3061c3704be986362eaa5cdc50117351e0619e8780943f0ca450f494b863e252a5ebc03520a52f4e26b8eea979f0f347d14175806605d21b4c05d06d120e62b48838903b0a7440e4bc780923b8a5dec3251fb10ff60f083fc977301247a84bb7868639ec280816b023a12025d5c4dd20e52e7e7788e95045d2e6e1a186a697270c7c26f87150faa05846cb879c97170ca408b864705511e0627c8780970714147574b7f89b240ca5bbc5011cf61f7c0b582b70d4d221e26e888696e709dc5264b6d826e0b12003c0910056001a5b3c34b04a5135628683550d650fb61f684d509592ab625784b914e719047284a4d826e0d3415f4a1f8c761a72506c30105e206741184a05864e329c1534991862632924a5c4df02c523f62ef86a0910f02b40b1486586aa3f3241cc041045a06d2204c4030812132a0b8c17106a6037240ec0f720d1202e0288ebe900f0f7c7ba47d7856635423ccc1d11ed11e560aa81570f291ba62dd81af8b1217f2057c0af002e08842b482f50606219415481ae885340440e041c38566070a1eac6390d3d0f260338146817f005c057803f0fad005e05f801716f5065e1dc83c518d5005e40e80af002e0ecc0cb802d1ea61e642068428832f020c00bc4bf098a065c016881100ca018c23f801718a6313c5f883d108e223f200bc197005a02bc00b806507a9065e40e80af1d2a065c070806500c21ba4405858507911ba641c80ae832f02bc40e8e950f32065c37481e701191ba640e80af0f3201944058428832f20747a980af02ae02dc2ee85ad010202bc40e8f5302ae02dc2ee85a92036055425f82fd060613140a98197003e1ba423e82c1028e221c3608806910f054c0aa84c5097e11f417e83030582051c37481810d7e201e0a9880710de20f447c888690731e6421446e985ea12fc17e84b702a61ba20cbc2f5097e0bf425b81530dd202bc0ab80b71ea617742d48e950f32065c0aa82f5097e0bf425b8303098a054c33a845f054e11f4160811b028e20e44a58bf917ea2fb460183b51fad252e1598c31185a310c5e983b91c0d238e0a68480903b002401b802c8f33055c11680b68853303462580350f310f566278c5b00c220721dec0191e91005e00b80190aba16ec2c285450bfa12fc17e8303098a1acc82b8610817f065c05780bf189e0ef447183d5085200b21eac0af07aa238c50280bf189e0ef474a8c4b0f33065c0578157017202dc1f98205045a30342ad879891c7008c4c88b9e8f330e047648f2a8853318c21480e7177a019c614879917e110a602980790dde10847988bbd00ce252a1eac0bf189e0ef4037819707c60f544088b9f0046238a1eac0af140a10347a940bf87a602fc0348bbd05fa0c1c1298c2900a20f542c38197015e10a45cf903b141910a605f82fd060e01a41298c2900a20f542c380af032e264403d86ef0c0210a4506cfa918b502fe1b88a05185201441ea8197015e05540ab802d003e26447e3818b189630342ad83cd00f61bc47688eed20a63cac1f980be940b0024016804318960f34004802d007e2f5c0208c0d0086312c0cb8fde914b178405a85e28847156c81843d5815e0f5421183b31d2a2292211c42318a51e560c58041003d108e1ea87950012010c01f819718962f5c5028bbd009a108a502c1531e9d1e561ea8a0d143e02bc0ab80b70f2a3b245024a1f9ea60f52506c3d5132202ba502c3f3081a3c9c6254795832e02bc102822d0f2a30324c8c157132102fe10280be93230084014802718963034206822d017d252e5f8836918c50f561ea8c4f18a6252c0118b9e92970f0c408819711c7121463148a598a60f3c62544298afa)))) (q (q (q (ReplayFast.packedGroup 6 0xca431d80ab167e1dac60e8ac904ee0aa41538a2703221c643a2820b05d20d6a60ec63b155a28f459f876b061e3fa259fc0ab061e0ca438a87431f46289c60e4093a13a24b443e8aad0126426459f8e0515912cfe31d8ea5165e0c448428886955b0ca431d86b9143e1a7c25784eb200a2ab4596cfeb0cfd2ab631d83290d721a7c257900506a617e42fd8fd9143e176c43a487d925a024c5b0835310fa09dc1618137030121f60498ac7066224b45b0909d06223d048458a3b015621fc43e87150e86289c4438b7f20662cb459f84cd0c822ab42328463055615bc2218191041e082c2e381f1190635f27a0c093125a2d8443f887d213a42640c083531f1e3d0431f908904ea42a27a0c35302a6365c5c5c5fb0bf23f0a496d09d01263d0413b8fc70c760ca45c582a9020624b45348b4106220ccc26c90b7a0e60582496c6b9125a1a7a7e3cb61069e0b027a0cf41213a42d431d83291f8e29a485b8a3d03e602ac188835b1cda1dac26687430d46171c10850b7862218ec75290b1165d3f1e85a909d0d723f1a85ac09316b142ce73d80c9057212ac0b6509d9fbe4272858d073110d42be5318b4b12fe2ca484190ad9f4e221a855c4fb1d0542a62e58fb2a14f068c1554a278206045c0b0815d09b202ac51350a58e861c541948a37214602ac7d18647022e3072851ca3716fe2cf27d1c4eb09d23e8a60ec6a30556171c60e50a18c8e30d284fc2d120e62ad284ecac305a22d5a84dc2fb046d371e6e38768a1331a1c3428b609f470c44591888716fe2882680c4fd1a012cae4438b2a98870cd46f6409381263e8c1898e928127024c1898a3718862b0a84bc13d0746120a84ace7b1bd9424e2e1816aa12312c42608416a11f0d4406047b9822e09e43dc508d8416421e0c882aaa10b0cc48394c29829a21940c04a07831e3f3a049cc290126281a83dc9b716ee24d2049c3370476024a64ec33719393b6e7f88edb12a530a66148b5aa01302947a8c6911d66252a614cc291fbe0cc45614f438faa1c5426f894b0d2202942e3902498530c4c1ad876b18520602730c4af1cc130a638a831318521a3450383530d0e054c36b90891b2e17ec2fc8f428daf1b5c26a4e058e661e6a503ca631df61dac38a8e01140e0cdc189835b0ed63d44189833706b61dac3ea8f0b0e2a0c9c18084df1d1e252c7028690940f281c5ad4fe58d1607ec18542b99cf61d2415c875c9e5f14047974c9d96ee1f4a2dcc1352011024e189835b09be0c9c102876b210a1c543ea894b110e1e7434880930aa216e2518c0610119281e64e907b04ee300c1898b731fca0d6c3b587151462281a83dcf4106260d6c3b587151c02327664e8b7304ee3f941938313210e0d6a702c103014a171c7464c9d830214341aa8e05018605dc0a48f41064e0c4c1ad876b0e2a1f547858c9d06020aa2702ca631c0a3bec081831320f61daa702cd971df617ac7a087690ed61d2438a87d5048e07c464ec32706263c2c155819d04d6381464e508b8ed60d6a844c1a90c7e0aaa518c7690ed639ec38a8a30a10f2e4c3b54a31a10e420c61e8a30a10f30f449f4a07987a281a3dcc12f08891b8673e816a8b7316e437087b90ba142163b587690d022e4c137875c84e309c457a503b867e05b27c7c15504f23a422f8c4df063e42040b045cb81aa40ea13ac1a702260aaa139c0cb09fe3e3a04ac0cd067207cc18e8681015630f438987190e921d743818745048a091c139827501d60844105857d037217c420d85cb004e02547bb508381920cfc64850819d661e7283fc7450e312ad64438ab4a0fb221c52e507b8e2a3a3a800c3331df607cc8008768a0eb192c1544ecf9d9e1742839ce9f06b53a0606584ff1d01417e73d906ca0a70aac7e4cbc708c91d3e393843f07d909c654a82710e9e3f227f2c333066a250a7e4cfc91fc9412e1938301053208ba7f2c3131e820d6c3b587d50e2a2d5c4c88b3d110e045c3ce8b290c2630d27e4c27714c63bec3b587151c023d461938b928e9f2d6c3a78f509b8f39ec78c4c678a4e3f923a7cb5b152a09c43a786ad0bd6371c77e83131e820d6c3b48749146e298c0f98c66993b327411a4dc7864e0c4c5318efb0ed61f5455c8dc70cf6169c8254dc78c26190434784d716792ae613b8b928e9f2ae426a85eb146e25fc53180c903e61d3a55cc67d0b36169c13583130e66390c6e38f4106b6384c33c876b056a184c32087d51f922ae2825cac3059e27d26e3c3270d0e09dc1a78dc706153a3674682aa84e309c47a88b5a9a9f0c0417983071a9d412618082f3054d40ee069801ea06b043400f503184aa0c041798ff2a023169c33f427196b609c436b8fc69ff309ec3084271952a09c47e6c5a11f991b9e373817484e32d6c1388a949fe70a9c154804503613fa6198835a9fbf2dcc0c042718bf217ec43a862f04e228dc33d85a713ea3f7c1678ac29fbf0c4c61e87150ed60d6c19a8fa396e625fa43ac8751f453f6613d862f1e2131ce639897e9fab1a44637cc6f0fb93d466cb818098ff0d4c358427184e231fc25f8f0e98ff1a1c189879b1b2e3d441ad87691cf625fc63f8f0e9f9f09e400f427184e207dc19383531f9e14b429785dd035208c411b824d016a02cc0c0850d02ee4024286813502ed3f3e2fc85fb06a61a1c3998f4390f23f0a138c5f90bf6) (ReplayFast.packedGroup 6 0x1ed43d44daf80c2094a69fc13b1ec52976180829b0461283679787250fce3402038c0710fad09167c3825280e301c4122832704ca36bc1b2819d141a1a5452e82aa941b06741938a0d1a7d36be0ce8265064e0be469f4a5d829e07923a7ccd3039a337a173c5350a7617f2122c071048a0984193834706ca05e435e82e68e9b2fe4391c65915850b9e4bf89f716b509160bc824513e90b9673d8f26848b25fc12280710d7a0c9c47e82e514c61dcc5619021167a2ca48578b4b05ce420c27d874e85cb01c412286bd1b5e3d44038424594ba0d8c4fa897f14c62d6c064833f1e5e1c8439187150e061d34038832711fa2ca4056888701d60b940e782449ea318ec33c4a5d92fe29741938f5106be3bf45614f5186ca0d145614a5d93ea29747a88b570cb23bac5fc4f5185a62d7a52ec071064e18ec3638ea50d3e0d9426682f90552040c0a78f5101862d6c19d89530e421c8c38a874d02c23d7c1728fd114b93d7e056815e9ea33bac7af4f43863e221a785c5eb1fe1397672e871d0fba3c2a7a0c65717f139760818d3d863e3a3a038cf7b00e22bd2574c2b71a790d76223862f1ff101c61ae807105f22ba4193819d1a7f3f1c0f24d038cea1b32574c071068a27d4561835d06be384c0e782b319ea05346da4ad3829a120a1aec35d00e126661a1850115d23fc23ebcf7b15e901c67bd8af500e20984193836513320c9c038826106ca05e45ac87d700e23ae40fb825315a62d6436686870bf217ec0fb825300ce413403080191d72340c69f8f330fde3f0a69fc00900260c9c0d48231045e177405c4d03926a26dc19d831f1bda3d0c3904ad38d9a07dc193868701b23af47a7801d045e06a45c549f786863d023ebc32704c20d9477e86c113ee2614564833b212a1f5a4fbceb90bd61f5c3ef8ff112fd018e0318e5c879302948024271863e137c7a840738fba1a4a038cf7b00e201cc7ef8aa480e70f24039819d03ca06745ac8327029e34fc152407380e206047bd807114aa0f245ac8f7b138a06dc14287d70fbe27dc0a6813919be2bb4039878104e22b4a5bdccc301d2340a419c83316f53cae5be8f2183b63152702ccc301ca32da038c32707920d940388999833a07944cc81e69a7f137c18f8301141a3a742e39008933338140ce83270102022c0a782a50556063c1808279141a19d42af8e9d0b5214d42988fa280e33bf403849439856073c5be407187922d6469f817900e2293c4a18999064e0d9479082d314c93c8619d86c114d22ddc3ebc4df063e0c9c38987d31d1e252c78586910206029415485c7060208d2038c179064e0d943eb8071136e255406480dd1ebd1b9e79986b680e30a140388f2b0dce06dc6a8806713ef369415b8e108faf05e419387d7136e255406489f71e423d7e6a881cf19853c867908f5f046927de26f831f067e03242e386910fa61f6c73d86eb02d23a3c08e90848faf05e41938365050a01c479587d7036e03746a847d79e561b9e4fb84df063e24d419c80dd0fae05a439087d50ce21a3a038c66313ea42a466f807100e6076c70686751c22383c15b8d730c1236947058149045235fc3738e089a7f05341e48179213a293c06e8eeb0fae34fa84ec3c902f2422c84e4f2b8caa032479582d312a942764fa90a91dd63542845c17901b938160ce8327007200dc7024bf597ea33a27f5cc9b03ae309a7eccc9b03b62e5a1e4cefd1fd60f246d78ac29c5b3ccc3584daf85a62d5a06bc061011a002c06b4c47889a132a1e4d09d21162d641b18feb1c5a298c78d868721520f246d7895501923f621e4cc47064e053467483c920f939ae4a58e6b01d538b685a8e2d149e29a44a18daf056614041a1816b056a1c943f38b9aa16b04740a690b5215229a44a183430a0205ac39087d51e1619e285acce920fa087c69180e31fb138b656190a91b5f36bc15b8e2c8793087c10a8d230616038c13c83c91ab53fae7f589f4a15306dc56150a589f60d0c3c0812315d1427e1a08e2aa13b05e4845509985320c2a845cfeb04d542160818150a0fb33a40ea8dd6a00b1bac4a54feb9ef6099457a4fe98bd61ad27a0c1f704a63ae406185eb1e82254a7ecc0dd1ab53f1e0a782a49f47007c05985e09ef70d640494f419cee3fc25c5c35317153afe1a88e909c0b3a7418082a49afb0d6c3b48c1d8fbe340226dc4db07fe1a425faccdd039a33fa4b9c76b1df502be189868e812702bc1888093066e42d41ad90a50ed525b649f8b7f12e502be60e90b50c7609d4752832912da07dc057819d17ea097c17c822f18633d5412940af92da42d460e863b1d4a0ca43428093186209dc3cd82a7096e3dec057496da16a307431d8ea5012625b40ce8e05055525b685a8c1d0c763a940498c31062218ec1948277054e3a94342833706b61da43b58e7b0e2a41f47978d7d0b8e086c057830b069a25b26bec63b065209dc15481031af930c6188833706b61dac38a8c31059e3afa702c11702060c4419b835b1c0a1dac38a84d91645381619b90b692db221c4b64d7d86521a8c2668160983b3f7c60e4c3186222ad260ed0b501261a9436a8337065223f460e8ac50622427a60ec33705a20c441ad8e9f16552cfe13b834b05812ab63208117055528f63898b7e925b0c9c61882a490fb1da43ef84fd0d4d024e84e892d10fa024c5568a3d061e)) (q (ReplayFast.packedGroup 6 0x2ddc3908e6c976f0c5c26c810902c12dde18f84df0e2a1f545bb4b7f86863b6a19dc33b18b52dee18f84df0e261f4c5bbc94b1d621a4251ecbb70e2527a64f489f4947304bc1414a2780923e024f4c9e915852886841872114231c543ea8e8f05261e724f4c07105962a524dbc55f0c99264e0388a9492db18f42a24073814a137c18f8073129524d611a8231008240b2123c63b09d6091a3ebc041007e0a92106c30f04191f162fc8d7880e301c43eb43e59e9e01a403083e4848f0ca412386a28e9b0aa402282a6817f00e40f240bb885a2ca2049c013001202ea038c093068e3bf405f817912fe3c2c35e8ac300e23c2c3b9909d1cd902fe04983471dfa024c7858329017e0d1c0bc826306ca1b1c381cb5b12fe08465ab80cb0e99056612c871281d714041a1816a817f02fc0498277068e0b0205fcb5b017e0d8c3e2807102f2024c1a38f0b02b21a5438180711e160ca4123830101262dec2e38d2b13260c6c10880eb022e312c15585b10322349c1078ac30cde1d0412c898081d701c44c980eb12da24d2108c07101263c2c19482470602171c1088117055615a42f285bb206108460388993042203aa0acc0bf06c61f1403881590e0702ac51b41599e160ca4380807102f2024c1a38993126a0564381896d839e3472381c07102f2024c1a38f0b065232dc07583010dfd05665138009022605641808f4f04a51c06194864709d21a8a075c071012603ac0618252817f2d6c78583290f8a1c04350868d1dae02ac785868d02f21f1419480bf0e021a8476b87730e0624d40e78d22926b26dc49a89e9067a2ddc51e47038f8a3c2c19480bf0e021a84037877713ea073c83e421186362dfc38987190e8a084410782e903aa41ea380cf2314222b0a05fcb5b1e160ca434687030d423b5c05580711e1605e43e2870306521a8404983470ee603ac06180bf0e02063c1808279162a097417386e91a6a0f84201838b0146007c04183e692a70d0c5bb4701997a1bfe0a790a8817f01c40bc8f0b0ee61f1407580c30e060ca435085c701260d1c1b28685081a02fc180825d0dd234d41f08b1481d703ac37f87011cf61c544b682178686254a05fc159042e02fc185470380e21f1451089931e161dcc0bc8b7f0e321c0c0758f231ec2284616989f4932728444c982d314711f160bc8f0b0d8e2d6c0388f0b065218ec34f84eb1442287c2e38773210a0c6c5bf87130e3239ec3a2821105d225fc2808c7282330e4408c87c4a1533f4401d82a497af0ecc5eb50a78a6616aa674c1d119d1424e1d083e69c5b38b4846c5630abe0aaa139c97f04e62b0a843c44120ff0e1c3e24b1588622c52817c5650bc506360c682549fd3142435b4e799fe20d0c2808e789fa30a9415c81b09f4b01847a74f7d9d6a06c27bdc5690bc53c2e78587d69eef1a2c7d24f0b96b23c2c13b908501260c847be82a902923d8a785c1791e153cee22084e7070e117a785cf0b16b114c629885e29e172b0c842827312fd09663ef8f0b0d060cec73d87df12a60aec061875d03e209625bdcb7b144d050e0a18141003d39b619d8dec85770cf42808b9b057605aa702c6891e752dee01f80410555289e7b280b703fa094a3a5c3290c761d2a510c0ab015a288204ec09d205d1d2670280e716f51d1e22484ca8b870c3c1ad44cd9cf6170c0b441598572056415242c38a020d0c73d909285730a942b682a8848f0a9c2b48ff2812b080c1854093812a0ca412380710e92024c1348f77063602ac0f982b9058609bc26686a30b8e08443a387450dd640cc2548a2706661cf2266c1f301560c6c26684eb1cda02f45d08a269eef1d247f4409381261d2604a8329048e298c7bb86bd210a0c6c05581f305720b0c13782770e921d743418b5a9eef01c453180950652091c3b9869d0d3e171c2758a37063602ac0f98b7f20fe0842680c113214d02567bd809483770cdc1ad41b9837606e47bb42b986361c4c3a0815d0572082a161c31b054e0aa40c88103058528561a08d00908f02ac422c1f304150b0e7e8815c8573040c8434095848e01c415c8af914aa2854340831d187a02ac0f987130e321d1410581910556289c15382ef108e21140a4809505862a92513c26f04ee1d7419c8aa48573298c190824702f225fc19f9085063607cc8548a2704ee42cc56382b912fd289e055831b00e21c4c3a08a27211942a6055831b00e20a9c15481911fa2289a123c2470fad024e0498a549fd301c40498a14927f139c207424782f2091a3a4c33906822b22123c93f210a298c854897f0d7a0d240f986470642032412387410e260c6c0558b7f0422171c3504247867e39ec3a4816d048e13bc7f450a994c6191c038898512fe2d6c797909d8e421c548514b7f86362dfc591508580e228da49fc17914c624fc7be8b58a10330f43898e7b21062d2a7bec6131fbd0ae618e8681067e03240f98c3d0e260ae4561493f80e228ec038893f067e03243098f7ca01328dc4c2897f187a40163898e7b1e5e2d6a7bec79d1efa1f4a7efd08118793f4683f820a9cd7075c70640738e3a01ca672c0ab1cd5261619f83411309334666881d719c93f1e25784609f47130c25a84609efb13fc7be4f878e260d0473d8f2e9ebf161435b4f2783ee097c1184e3d81be162a3a7c74f1bba38f4677474f8e9e074c0ec8dca8f53) (ReplayFast.packedGroup 6 0x1a4e188835a852f1a743098296850f0d0c84a87d2825b171c309869282531c8c0bc86d5050d0016096800502510a1e391817900e2291c391817900e20a1c0bc810714aa1d0c19588fd00e22a645408a8f15b70c448584a998e860c5c6be83170e860cac47e8ada94ab1c8c0bc80711532291e5238a6505ae295254cc07115c60a1e1438a9895c72b8c3a18afa95c701c45408af715f23a8453487d315c61f7c84f8aed164711045074b178c723a9257dc3111af92b6e56d8afb110d29a65db8eb317a51c8e531872302f2041c5348af500e22a543a1830d06b61dac38a8887176e2cf411c8ea516512bee60e871294d3041c0bc87430e460cac03888fd07aa2bd454a830d06b61dac38a8bb716451c8e0bc80710e462d845348a9915f60c7c77d876b0e2a1f547a18e8f176e1e7459781031682184c61a8431162d2ad60cf808503dd299e50887e28e4705e40388a6702f201c43918a9494cf299c5238a5512e70c5c19b835b14221daa391cb5915ea28444b943d589d20f52139c27316b5129e3638364870b067c05a823284e717dc53141f1806e02e2083ca3713ea041c0c081f1070a09cc03884a70e461ae46968a948e4707c425380ab06361c8c1ad876b0e2a057408187690fbe2b0c564815102722ad2564c08b16292ad65ad878116951c8e198833715911c0e04581508c6f02140a844a7820e2bd21c2c107030207c41c284d5020e2d5c5ad8af5063606ec3b4876b0fbe1c5481984a70e463bd21c2c10704e613545ad831b15ea06ec3b587150482428a157c4eb0c6d0a1e57d82d716bd090631c867883e3041c0decb6d0301041e4fa8273048234d438180bd02f2098c055831b0d8e1af41a38071020e06f44a68a8f153229dc0ac8baa837b02ac18d8b4d03e22cac1668ab4820f098c36386bd068e041c4a68b771531041e68e82af04760a1c084810705260a3c6958d130d2a2ee412d8d291a4a02142a98cb700a206f439a8ed107f20e12381c0710e062a525a6cac9059a2d7a0f8c7130fbe39ec3418ba1059a25541a18b7f03e22d325d0c98104b22b12381c17900e202ac5d086c70d7a1c0a5d0c2630d8e1af41a38ba1050e0a3c1498d091a2634ac1f883ef04b6002404280d903da01fc12b428786360574143871313021cf45af4d09851e0a4c6898d2b17723b1a143c31b02ba342438c8717029e1d143a881e5050e19c40c8829697432e846f28b6697430c040fe8f63016e05345d04d35848209cc19289f505130d1c7654241946e0a2412081808c6f176431b869a8d6f0d3c35b4bd989d61a8434f85d30bb237a2120c071152a0904531428b8b0e1512120c28904e62f6435e8241067e25fa120ceeb03e60a2c12087210bd625fc78984ef02d92f665ad81f30512261414587211e5e25fa144c289146d2e8602081e4895318e433f424183e60a2c120428980e22a541448a62862b1ae426a428b81561c5414584a920650a2618a817904d234d414449c58012036a144c1f301560c6c1aa82890e321c543a2876b04160d6c14789c517b22e847d9428981560c6c819815d09520a225d0c1f3169a2e846f2cf65008235e601b81e49a6b0ccc57a431580e22a540bc8a6301560c540f987431af240cc254828b1a6935e63a187151a6b1dac1ad8af485130a3c1448de704152f665ec8b4d862a2d323a1c33306822bea145c31b0e2a1d0c37c815d0516082a139c27316b134ce2d381ec96ef0d2c1318b770e4a1f9c7f885eb20292dde13183430a02085c0b580c31443047469a8b6684e728dc5bb8ef916ee09cc5bb89f5144234ca69ac3011ec5288657a8c3d0e3a1f74510834f0d823c6c69a8a6304c63dca69ad08112fd34ce4fa8b77187a1c4c804897f14c62bd4131834b0e7a2d6a696c2d705922b12508c31f14212dde0bc899316da2bd4127c2c915850276127809c969b1c4c38c875d0e8a0a1a510ca2113250a1e1758287041528ee0ef867e94433a845ab49e986c227d23a0c3431bd90d860bc836116b112ae13f862d0aa90d863a08363095627a41a2836112fe264c5108d7916b5288639e87131c010d863a08ed709561d041b1836113d20d144234983829e0fa2423c97f0e3e2d6a3a0c74116b106b669681ad1bc91d06255884704c228dc4c98193187a1c643a287131cf602ac18f8740908f27a41a2836505e20b044f4474184160ba46f6897e8e7b39ec3ef82c306022dfa38fc1f716ee1f8c3908b7e895705e45ac89e90956264c38f8a6306c6408418c897f14422d2a38fc99314c6261418c897f1a6a3a3c5db8293169a1c7c3ce44cd827e0b12255c17913d20d140388d331d622a5c5338a3b13060c5c42381f301920cfc3a08745099a39ec137816d09561cf2758ca6320123ac476bc6c116ae0b644c94eb1868a3dca699cb5913d20d1419183651326298c6998d798d820bb616c8b56851b0c7c26f86810e421c943ea86910f3a171c146823503e20bb269ac9850e261c7473d87dd17a625fc5a6c0c9169934ce4c2897f1a6a029418f80c91a663a3c5db82930f3a1f4c73d8b4da1063cbc0b68b4d02d134ce06487130e3a34cc73d87dd210605b40b48bd3169b2d34277811d1f1a2d0269ad005129534ce18f84df0e261c7416187dd060234cc3484d238ac608ca65ed07f09823c72639c6130cf1211e0c988468c7b18f431687c498b7))) (q (q (ReplayFast.packedGroup 6 0x13042598462969b0ca43514b4989ea3bd25a0c2f905de0a9a59dd0a512552cbe18082548223003413c81111fa12cae05c81a7194e1f5a532c27b14c92c5610f841295f70c9c0d3827514ba0a9257cc31102c52bde18981ba950311245404af18abe158c1534aed8cb2197c5784ae39cfa170a4bbc33712c925c64bb8491092e25c24bbc977091225ea52ec32714b92b465688491092e2cea568cb5509122d22564c32920821a8a563c279060a09ec6234ac58cde1bd2552c18b03c92a66568849b15e12a5e24784911f2d2a3e13b834f057d0eb62b483ac950309e480f481f8a4e207a53bc33506b5299631a8554949f2f1c23082a308bd291e2238480946300fc81a494d8ace3a5249ac935129a24e4168892e8097044c0254a1180ca00ec0464a0d807628c2502ca0503b607446684a05940a07240ea8cd0940b37440e78cd882df05bc0a849e98352157c50249e193c238340ed8cde93c3073c0e88cee91fb23f4578849715c1271613c810d020126a6033904c93273aac7e7830a930341bc489849b11f525ce29985270c9525b6033806102a125961898c6f015d25560ce81e4929b0b6c1678958926b24c44b282d312a123f6248848915cd202e15c90748f970c3c18988bc802b0054004811a8c5b18b44b6475197d23a7c2e1474589d218c434f474382760b1220cc80b1e8a1062326c56d0c991cf62b481b48e330c34741420f801627120c9c00b00120362056c193015a06020c9c4d5041d02ee141830a815b064c05681c713d20b9405d414183ce05040f2471785220a3c6c44165862e13640b2436189d2117a176c5650ca50bae3209050841f2d6c038820f15290a5e19b8ada841f02b410782d515e9083e0c982eb05ca2ca418b88870e2639ec14b81f7068e09843a1820e852f298c1a0829685d71f2c4f442979e5e083e0bc897e84170d04797419380e2064c54a41ad86961cf20c9c20b0f960d641368071015a28dc0c980ab0359082e4c9820b05da02b2105c7cb015a2bd451b819306c228dc0558071152a0c5c19283d5167a428c08487190e2e1d143a8820f0416171c175829690930c941a284a6906f0c941ea48118486384a3e5c1c701591c8e18986908e3f33bc1df8cec8c1f1c8437c826f058113761888e9285cb0cac47e428da15a37b213fc32b0615093e11785bb020f15a42f040ad815a06040388a95020e2db4127418f8036005406d4107815a2bd2076c1df0cf502b60768107064602b435e88fd031e10b44f0418f86921b42056c10701da02b40bc89f5031e0c8c130807104fe2a5c4a68c5b14ed09fe0c7832304c216cc3078b7b1cf609fc1668ac284ff26047368ac4831f0d2413081f706462d9c07d82c5058204ec0a6818f04fe03647a781ed003a3aa42ae87c4815b03b41a48107064601c414686bd11fa05e436889a913c20c5c26e80ad02c60b9438946d1864609941b2428d93ea03b408386d1064609942d98071051a2a5c307cb5d059a2b1a146c071152a05e419182650b660a3453282cd149d0a3618f83230c1e252c74780a5051a3a843e98e7b059a255419f8dec851b26041468ee28c1f1c4c38e8e7b0c1d1836306864c8da301c454a80ed020e05e45ac8317064609942d98a110e421b444a58e8f0526407419183490d0e099405288110b6601c4117830b034209fc3268eeb1abd1b4638e860f8fba3a84771428d867e0a322d9c34908971b041b240ed81da2d6a173c60f08920a0a108c32b0bbe24d4752418d84c20d1c191871e81db27d410880ed030104a612f834b13ed03ee12f834b1d7103de225861081db01c409480ed01ee0bc40c680fb158506361a882c08283022c2d440fb952a0b345ab40f78252041c10880ed06560bc407b819f028203ec0388a9505922bd20a0c25f031a0d440fb8b671ec63ae417381410b9503de09480f7020d06361a885370a7a17f40c640fb80e229dc5528973158d03de12f8a0d159207ba076c107025207dc12f835104a601c4083812904be084439186d503ee03ec117819f0316212441b85cb01da03dc1a8825f03ee1f2c75c40fb820e03ec39182110daa23f405d40fb84221c8c368812906a2054c083825f03ee2a0452380fb04a63c9c038825f106e054c1a886d1150207dc05d85b3016a175c2e589850a8a3ae42c281e681f7041c094825f06a207dc1298107033e01c4094825f04221c8c368815306a22a04523883703ee172c75c80ed0f9603de07d80f70252041c12f8a8f03c20542523c35104be3ae475a8849033e02d47e28f2690930d4412f8eb905ce07dc5b380d501a6291c00f80ed0f951c8e094810704be21243918ea90bbe02ea523c35104be07dc5b3827d148e3ae2391c35103ee097c129872302a60d440fb86850616097c0388eb91d6e0a0c0068f5511fa3a9433a8a8f959207b2391c15306a21a1475581f70616097c5b3827d1d721c8c523c2e70b9521261088a46906f20a442482c9106d2a066348eaa94ab03ec07b8150948f1b4c33e8a0d8b4e2c523e5c35102a63ddc18585fd189216240b78cb1191e1f2c60349858d120a04185484794ce1aa2391c19f1af11a7600d800d01710846094810702f21c8c038869d04222a523a1ce7b0fbe2dfa108c21112aa0b344c0472384be0d1c19184a7108e2d6234ecb7712fd04a65ad8a6302522614506812912fd) (ReplayFast.packedGroup 6 0x1361e7854d0052071c34586890d0a15b40e085750b2a1e9c3d287ad1da218041638fab07023ebc22783f30ca6068c0ce85e7187606d403d8b9d009a3d745dd41c18ada0f3c2a6868b0d12062c12183710a8a15c42ca87ad058e070216ec44f0546194a121c3cf0a9a00a46198de90f5a0b1c16e41c1988a01f6028889c80cf19cc0ee858d03da090c1d4807d038e019c0e085490a961d8c65041c180461bd203ec40108ba0efa033c1dd0b1a07b40338e210d0a15242a58bb11942087c206881e80cf071c0ee858d03da090c1d4840107560f0c029839d1c4215c400287cd1bd21e943d68601058e070403e80cd0b162ecc5e580671efd0eae1d58023173a087c3138c410f761e947988f6718890eae1d586f50442152c3138c408803071c2008bd50ce600943b183aa880319cc1e18053038e10041e180251fae2f92200c07b058e1eb42cc43bf873a16340ee83e720c90eae61d85490de90ea612181dd16f207740e383bf1fae2e52121ce210ae207742c681ed038e0bfc343830504862de45c2858905822e545c78669056a1d8c5678b8d107e1e9430085f7037d090e12181dd0b1a07b43b180479876011c02883d70fa1090e0e381dd0b1a07b400284011c42162403585490ae2090c33483a90b221eb41eb82c720ce01f45ce80e71f962eea121c5491c4215c46228ca900a20f5c3398f9308521eb412182c71796419c1d58bb2880315240e38e210ae230cc1d48c8c8757087c04b8c10875319a47c18fae85bb0f5c2da41b58046152483b416788020e02002c7c703be07740e3868b0d12062c2cb851b0f2e30dc5fe8051056a16047d787370e721c34163816718e200a403d83b31bf60dc416e8285075606d40d080050a8906d612d81b5192e149c234846b07510eae004804517be0eac7b742dd9f5e1cdc3ab82b50d0a1a1c3a982dd0cc60d643678c9a82cf071c0ef8c371f5e1ce416387370e1a0ad471080051772038e14280758cd61d4a002c1df186e01440e38687043e097c5d4802320ce01d41d980e3178a38f406e806902ce3b9423580048f2f1f1c2cb851b038e1d8c4208c3b0a920f5c3cb48418ec619a42ba851b038e01447d787390c020b1c3d2883f0ea60a14420889d18e921063b181c71772087c5d683d720cd1e5e2ba86690b221e5c02887cc8f2f1eb416387a50e122fbc15b84731f111d8e34586850f2d06be34381ae8a37077c0ee8b8916f22dc40e38f850c021e9439b8763056a19a42bc85910a363f6a3cbc2211ef5165e3e381df03ba071c2cb8b95188a01443cb8571193230144da87390c020b1c3d283d7108122761e790068f2f01441b8868b0d12062c71085450a8e15b43cb889d180a32b433781c2913b1e5c6388519192d1e5e1eb83cd18e1165e3e381df03ba071c44e8e21101a165c5ca8c05188a2f743cb89b519012f7639c82c700f600a463d489d83ba165c3e381df038e15c444e8c3716f22fbc61983c320c60f0c833807b173a009410f8bd50c4e31046fb90610f4922762b881dd0b2e1f1c0ef81c719322e546028c8d078626d439c8601058e1e94420d06700f637dc5d98025195a087c3138be4907f15242c847c783ba12f426181ed107e161c2438841172a311460287c71919210617f8305057e314444e8bef056e210244ecbf3056a210623b8abe907f062c0ee81ed0ac61a2c3448e21113a151241ac841106a195c41f489d86e20c1417f82bf038e20345ee85a7097a130c1b88487113a2fbc6198c4508de0adc41a489d86e2203425e84c3090e22746028fd717f522761b886870566210441a883f0cae2e546468c7b005222725eec4bd09860dc4243830505fe0afc343883110ae216c560c65f188a0acc602480d901a2e041e08c6c901b0ed41e68b8483bb05340ee8d1703c2071c40684bd0986121c700830505fe0afc1d98e83077e41946198bfb191a19cc15984731ede2b045ee845d0cf520360a68d17076612f4261880c9d1319a46584e83877e0f2c63641dd83ba078462a4d1783c2077462a8d1703ba30ac30089b5029a2fca68bc1dd03c2071c3d28d1718a939a62c48c5c9c431a2c344818b06de15bc2a24e0d8aa211541fc837c9c0315dc2bc8c329bf7320463883b7171131be1928c6e9bdf248c2e689089bd315e42ca44298af210a25c5c6871715379e19484e51f6d37963b586df8e2a1f5436f879c9ba30c9c7488fe50bfd337683e81cf039233726c4c3b9078a392a6bcc4591349357e1f784149a6b05ec06e419b83be066a696c21f178d066e10f8f48806b00d40cd4d29a0e639a2692c33709f2400c57b4d1d9b7e0acc7104d098e2a34f2677ce27076a388266ccceb076a33b2259c4c10966117a668c4b90a2d10d666888ff086a2422668c43b08722c2a085cb5d021532de273845e994f138c7ca8516990737ec1da8dee98df1b2434f4c5b89c23a22623cd3d1f4e05aa60ec27720a12f4e31d8b4c906f1b1c41b4bab8b360f825d0c5d3209d190e2ec86430d452dfe1a18e2a96f7045c8504607804e181a183c1ff190503de14080f685eb0c1c00b85c705ea08d2525c33d149526160aa898494a70cdc199833114a52ce608b86411f922ab2587cb39162612245874b39891e125459c4867891e12544334a81821a2a025b0cceb039e38225afc0c920752d760098009016d2536206894c96ab)) (q (ReplayFast.packedGroup 6 0x16dc1df80e30c9a149c2b685750ca631e40268c090f4e1eac7738425178206d46178ba5030a0ffc1d8846b0942128c03384330fe1194e071864d0ada01fc2b986530f4e19cc6ea465381c60dec1fc8549077e1ecc7688fd31bea081405e8bb086f70dec7064575896a130c6268c6107f215d2326c07f007617ac1df800105fe1a1c0d8864d043e313475c83f9166a17dc52f464d807600040d882050a92038c3268c7b174a19a41ff8c090f523f4a326c03b000206c410285730a92038c1fc8fd30f6e1ecc77787a71bea37543338bb280ff00ec2db80e3000231c42a983f918aa19340d888df040a01fc5d4464d8ada325c63883f9077e179e25a84c30aeb117c22a8b248853074c02884288ae3164c615437b9da219b43d38c0880ff3b3c0b340458d161a1c2ba807f0aea0dec2b883f907f60efc0008687020e324c5d680451d6a237a022c0450bcd15c61df839d01c615c22f3c30905fe1a1c12980de8bc310845df4045974630ac0208045073a00040e98b7d00c21faa2bac41f06f60efc2ba8c9518ba158c0838c9f0aa6038c00088df175e059c3ba8f3101c630fc02f8f9f195115d61bd841f077e041c64f83f9073a038c2c6857187c22c2a22dc3fb17450dee1df868b0d0a15d4638856306f6116c2ba8c710ac60efc3458689031616142a28571174a0ffc4314571800215d463885630ae1165e34586850ad208842f345758aea01121bdc5e118e9011602283bf0d161a141bd8c750ad2179c1108c4c86f7038c00089d50cc2011407180010316158c2cb837b18f5165e3458689101e15142c2845a86f7158c000868b0d12062c1e18001008a158c1df839d06f60ffc5d2857191be313222dc41f18ed0f0e40d83c313f10dee25e8687098611f42b84045877e000402283f913c501160228103073a038c000868b0d12062c7d1837b0ada100422b89d1102a165a1bdc04502063e8c1df839d01c60004326837908b627441f0810706f5193600083fb13ba116c329457193ce195c4ef455786c61b3a022c001096a130c2b8905d08be01121bcc00119421ddc5d84167805e059a083c68b0d0a041a022c5710c9a0fe41fd804506f10dee2b180010aae2eb2022c0450002158c1bd87770aaf237c62c437b80022eb41cb8ba286f30fec1fc800120ba038c33089d106f20dec0a7866517622ea45b4866f00a6155c3d68dff20d51996000905d0eee324c6508ac5171919861ce83e08c9b0efc000864d13b9194e00082ff060a0b046208cad056a26c2326c001077e204c07189cf073a1a2c34484bd0986062c1f085630a8a166c4f2847d091a277a313c00107f20fec2e7cbe10eee2e622b8c39d01c6000417b8685060a062c7d185cf0ada158c15c8be307c215c22e7c39d0d161a2425e84c308fa2f94237866b102e274c4f88597975615122c8c1cf186d10062b684008b0307445bc457583a230ba2b8c9d913a218944d1454b986e0bfc18282c1039e0ad44dc451b86c61b4a206c1cf1f5d100600086890d0a41747d1864a8787166c2a243bf8002131c25a84110eee103a1d5c3b907a62e12071c0e307660eac12183b783ba3bc21d5c3b901c631421d4c17f04d50b761d9808c84870f141dc8c6c81c70ecc00080e31422090a145c1c118a9077600084c7096a2174696841481c70f5c0e081dd18e2326461b800101c6289a12dc7631899090e0e083d1171107761e5800103820f345c483b3142107060c58563000901f6014885280cf1ecc3cf85ce809b19b463c400183ba0004026806703da30dc03e86631932096c024828b048607045ef428b838e32647d78739058e131c25a8221043e2ea4011828b082a3bc2145c3b30b69096e6388029038e32647d78739058e01441e6807a8487189c33d41c18f421d4c64b828504b501f60008067186e01340e382ff060a0b0464c82b51f5e1cdc3ab81c70d121a143438acb0cca326c64b86cf1f721932033c04d097a0bfc18284c30316077c2b1800500ce16742cf82c100fa11f417b82ff0d0e07041b2824305162acc557865719610a2e34382d115b22bb465842438d0e2ac45908b110cbe32c20e0c685037f1a1c366817f0d9d01f60c58563000a0f0462840678316158c00281df009a077434586891c4215140338c6d005220340e38c33191a3ebc39c82c70b69019e25e82ff0d0e0c142618067076e0b04632807d0b4e216c418865f08fa215a03ec68700fa06fc3358888837f12f4261865f0cb211f4438407d860a0bfc16084bd0d0e130c23e883480cf31ec61781c71f5e1ce43c28f66809b00040ee8b8903be2df2002c68b0d120dc41454001800a07740e382ff060a019c0268b79170215e42a6807d0002015c5b582c1172a19a415a859103ba2e542a68579038e1a2434287a70f4a3b4430087c3037e08ec472846b0cc218241e58f7117220e0c5b7856d05b906d6020821f1eb901f60ee81c701e61e943008f4b1729013603381dd0b1a07b40e38673009a01f4014854d0de901f61e18c2f18f63ebc79e807c809b19cc03381dd0b1a07b40e3804d185e31ec7d786010f4a0f5c03ec5791f261d8c63a404d8ce6071c2a683cf009a070403e8ed10f4e37a4622407d838e19cc02683cf0a9a01f416387ad1bd206d203ec1c70ce6013403e81b483830f3c2a685750b2a1e9c3d28ed10c023ebc0dacbcf1881) (ReplayFast.packedGroup 6 0x21fa1bdc37106de21a4049886c86f30dc41b783b907a239121b0c019003a3efa16ec37106de3c32145c63906de0dd41b0427190ce21b424588688487138c823419786e20dcc1b783751b1214542898243032e132a12dc82d107a2d0477e417586de0dc40ba825b00e60f140ee83d11c8a078c717425b877201ca0eec3d306e20dbc0ee417580e605d4008801905b905d6039837106de05d40eec3c5077233da0bac3d300e5059e0c381890df101ce42c817504b6059c27181dd14d201cc434425b90c610b43fe41dd8fea01c441441c18a26145474d4175838205d4039886f091221aa0e0c36f06e20f8c0ba8167095e053482a41b5863e1c543ea84db129505d6219842b0fe5059e1b9836f208e10442e380e3814a09c2039c37306de0dd4273845f127e104430985c700e5024e2208fc71b5101e63238c1c80c30f7c2b087a2809b1394637404780e222aa022c4bd098611f45bc8b95170a0ad42378aae8003024c030858d008a38840008a2701c612f42618eff02ea011c33989f113ae0e8423e4047800201140308047009a01e40d783b710ba0f6c0b38c84835f0744615407980c201340228e2101c600042c481af10ba01e20d7c1d1187505d62358175008e01141ed900a82eb011c0ba847108de05346024175991a11cc0a68bfa820f31442378c64812701142b780471e6a40e40ee806101c601e66288c2b01263192030c047009a0114000806107be324c42e8c5480c301140008a2720ca0edc08b82f7060a0aa432085b118a9011e0238b7d008e01e4030828b18a1018602380e318560144030404780f20134022800110ba32145c681c1008e324a03cc04d008a3884000839d00f20edc42e810702cf107c64f41078b0a0f9a03cc0451c4201e462a8585083e317203ccb7d1856014c07180618fa23192026c079009a2df403c810718a200040228bc70b8e0c2417b8079046a17840008045144e01241b783050986062c0304107800201141ed8a1080c3018404b8f4f1dee16e4518810080f301340228e21076e01e41ef81c10b0a2e1420f8b8e80f301140ee90390002289c17b84bd096a1a14343830500f2145c1b182eb0d9d01e60008045144e077481c86850d0e01e4320851b0cfd01e602281dd0d0a1a1c36680791cc62d5a049c1d11fad01e67448c9a809b01bc0228e2100f20134145810707ce024a083c58518ba107c628404d808a00041db80791c4212f425a86850d0e02c40e085850b3601342ab85168163152c64c407980de00040228e21144e12f425a86850d0e163404983e700f2145c05881dd06c640e477f86ce816316242c6830905fe1a1c790825513fa266c2fb8c5c812701140718001076e3cac4ea40798b1a011400080791a5a3c8403fc9f500fb10cc4564079808a12d4263806f0b1a171c0008a270d0a1a1c20a90391dfe1b347ec89e307fe2ed2026c6870d0a1b34655841f191d011603c8c4d00fe038c0268045038201e462a807d1da21e9c2b8407980fe01140e0804d01c6024c6388c370052154c1fc805107021dfc37b80b1039e01e2058c045038201341df80e701d22f140da8ba8812701fc02683bf01c6000434586870a9202c461781d30b2610a43d2823b0c02024c1ff8ba511be06d42938bc117da181463b40b1809a076c03f83f901270efc00089e280ff01140e08371009a0efc071868b0d12062c03f809318ea324c01483fb175a02c464f85890a8a15b46508c3b0af2074c0288c59036a2f240738079058e1eb46fb40b1812630ec049807f18ea0fec5d680450382324c0268029077e038c0e9903d179206d462c409380fe0efc00087770b2e116c12d407f809a01bc02281c107d201140e0804d077e038c00089cf00fe165c64981d3187501fe02281c11e420132022c04518da01fc64283f9009a00a4071855307021dd43008c8d081a30ca03fc3bf020d0136022804d03823144026804503822e141fe820518da158c1df80e30002062c2cb88df190a2e9c2a983f902ce1de43da868b0d123f4c644858510c61512026c045000201345c28c810076024c5d387eb008a01fc642803b00c202c45e1409382ea00ec1df8001043e024c3f540b1808a31b41fc80010d0e00bc6fa80e501221de437e80b1084a08147be8c8882eb0114628407f808a0efc2cb8c50809b0efc026807f02ea2e342cb8b7c82eb05d41bc868b035e327a1bcc371077e1a2c344818b0ad2165c734854482eb0efc0ba8c750b2e31320bac57301c600042a6837b0b1e1e9c7688df50ece05d41bc905d0b9d05d607185730a9a0dec2c787a71da205d422a837d029e189a1bdc3bf0cc610043368107194101fe02683bf1926165c62a404d86e2038c34586890316013403f837b18e232542c485450ada325c706877b0e0e05340a78bfd17be0a4c7f6437b86f631dc0c586890d160dc42c485450ada31e40718001096a130c22f8c2f03a21ef45fb814b05ee0c145ed82b9052635e21bdc0e306f630fc0a687bd18010dee1fc8371077e1a2c344818b0b1215142b6837b0bce31021bdc3bf000207444f1407f809a0dc4071868b0d12062c5c48b8f170216242a2856d172219b403f8dd50f4e3b44706407f971215e45bc404d809a2e245c0857316fa01fc5b48581078d01fe5c080e30002237c2b6837b1721019e0a68100809b01fc2b9854900ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5345f540278af2074400082b300b61e64609901917a23dbc2398c24801f00142c6814b0d0a1a1c1b1867b0d9d00160a58031020e00140f185b10cea003c0a78514801f00c4083814b000a078c2d88675096a130c0078561007a3fd41cc400f860a00c40a58107000a078c2d8867500020bdc15384b50986117c549830505fe0b0400082f7054e0de400784551882009c656400f860a0bfc1608c2f004e31ea002c0310296000417b8305000a2dd400785b10cea0a9c5c88291172a00045ba82ff060a2de41608027839208f2007c0010d120bdc17f8685060a003c5c8852d20ae0a942c3901905822034022400f96f200045ba868b0d120bdc17f83050c2619c414882a7172a004415a82c1104a02c453c40058062052c0df81c70002003c1e983ab184600046058051098e12f425a84c30a32304c2b08005182e3f5c61240058002302c17f8305000a0b0461282b5105d003e018814b037e071c013800f07560ef402983af1889014e0138053077a000418282f7054e19ac04782910ea50ef66208cad0b6a3d14206408f98820a440478827185e15840024053804e014c6458c33075f156439585b480a7009c02986070de21bbc7768f310ab23e7c65643ab8062041c0a586850d0e19d42ab400f875600c4083814b0d0a1a1c2ab858720ae06fc3458689097a12d426185a3000a0ef400783af08d6120423483990292118a234c3cd18f231ec2348c2e837f16c433a81bf07a607544ea41bf80020c1417b82a70b62198c26384bd096a1a142618c23184a0f4c0df847d182e014c23786e31516189458941bf8002131c25a84c30452180c22f8c1306f2103c60f83f91611041e018851b0d0a1a240a5853b0a5a12d426181bf020e158422f8c610a6a2df46268455079a2a22083c6890d16150c08385370b59041e344868b0a861a1429d852d097a130c002847d0a6a041c4a189a68a87004455280b0837f1a140df814a8a7f05fc366453b80020bdc18282a70cea07942d845358002303c1488c608a3700c40a580010d120bdc3428305029a053c152851b0a2a14b633a89b68a37130c25e848100020c1417b82a505fe0c1415f8bf318ca0adc2398a748a2b000428a8c2305262f4228ac2911e6d136e2ae85e2841300046078ba3041231620adc2b7188902c62ce8fee806331540008031171207ac05840318002306c0a582f7060a0d8c0a7814d054a2f7c018828f09b62ea40ad8bfd0002306c17f86850d0e0c1415f8c3703920acc53e8a7b14e20cdc4b286710331136e0008c1b051e2ff417f86850d0e0c1405282bf186e0acc53e8a7b14e2252c74f8af68943014c1e08d72879f1f7c50a43bb8002074c0ec8c0a86ef31541dd8c5082970ddc65884a10cee326c0008c2702962e5c0ea8c4903d6103426d8735079e3bb463e8f2520322f9a250c377193614540a58b9707ae2c621bbc5150002309c0a58b9719620ddc65782910ea631221bbccb102962e5c0008c2703aa009c2af84a1000a323c1bb8c48894332c40a58b97094214540008c2718920ad43a9882f051e0f345f3901918f914563358cb089430bfc18282c0829731a400084a10a2a3fac64d8c490002309c2a785790ce616543d387a51dda180479289b517ce052c60345158942000461381e31892072465884db85fe0c141608f2c894312841e28c7c894312840f1803d0772247c64744a187a2326a245c3350622134c22dd07302c510a677d8e7d0415109e00882350462025c76e442380220d2c0fb82770f363e3c0ab82f50fae007c4d48252883f0d247f4402d86020bcc152401d80221e54016401180220072208ca151cee3c62200c4270ebd0ffe0818d28878f141435743c3868a413200ec01d10f10efe6b188111c7d0ede1a382611d710e765fa81cb03b238a20f7c36303dd0df678b81c91cd50dee1a486b086f30004609845518450dc6184837086eb0cdc35483739cde2bda1b8c00104610dbe08180a502bd0d861948f9a85bb000418482f704c208c2138c261032d090e19a869283c30ccc1ad41c186aa3c6a0bac7210e2a084a039c2770c760ca41544057833a0aaa00ec4330ff900661a78efc80230dcc03984e506de0064208801d0022090c2ef80b6803314d4039868503c214b41b8836f00ae1b142d485ab07c6078c0e0801900223d4c016405782ea21641b8836f07c6015c0a7827080af01cc0f084e50a2e140c29d852d00ae1794195869f00220dc41b783e306c214d404585ab0cc6379c816805906ea078403984e50a2e0d8414585350a7617f416e81c9083e10846ab43758a8614ec296853f07850b7629a852d0b56198c2a1853b0a7e0b740e483c285bb0dc4713405786e20dbc1f1807309ca145c1b0850f02ea14b429f8bbd1da61a6c1958329011609b432886631c86384c6b18e3700ae35ca145c4e50a0a1aec28b425b84c23b12039c17500e6220a0f0c36f06e20f840ba885883bb140c23f4197868e3ce20bac3b9078a05d40ee83b30a6a14b41b8836f06f216b482b81e11c8e0b7470a8e4905220ad412d417583ba0ecc00c8011011a05d40e381dd06e20dbc0cb828b1c960f2c0a6814f1ca6370c6c881e108ae320c677837b051e108c159849b0f190a2e0e3837106de0ed40a6814f1b7e363c42f8cee84e30dbc1ba8f6c82eb123c249846b032e09c443d828b02ea) (q (ReplayFast.packedGroup 6 0x13642f843ab86d612b417287fb09ca145c28184bb09720d0c0bf83ab1042210c5718dec87570e1c83f8f1d029e2d7481b436b87560dac321c17f109d12b6430842d0ff50eae27f864286db05b473d876904850dae26f836d06d61a0427f84ad0dda0eaa326c5050d7e145a321c17f0ffe21441888c868c7b0334065894482ef06fc0bb463588562432318ccff039e38a22f8c36b06da1cfa1e4c4e70be21e7408187db0792409a316c5d30061189e12f8b6688b7032c49042e98626134433586710f0e2d22103c2e9040e116a303ccf5039e384a302c1f704b911a617c8eac877b11a41de43af88d20eba213c469084d0046234801085ef11a417b42c188d20b020a1c46902850afe23482be847b11a411e41e388d2078a0e1c469038506fe23481be816311a4058408f88d2023a022c469008900c62348030803f11a400f460388de38da2fecdc71df5173618e87930b9a1f621cec39d17ea375c0e98e02879f3bec1e787688bcf39ec28085e59cb205aa2f0c78716fd11a623487f88b9f13ac35145cb834e0dda2ddc0ef00aa1b622dcc7b50f7d16d619b84f5108d168e28486b906a61aca2cac5090b29086e000821a8b2f054c75f4595827e3e322c9c3451df901e6194807885f713ac32140358ab600d20a5c2fb0295163635f8b828b03175c651457f80022dd20dcc185037115d62358a968ae3044c57d456d86062b1a2b5c2f9165d0c262ae89e882970c240a545598a12155e1a486bd0d65153e1a486c11e35150635d851c84ff1a1413f453d86a60c2a29bc311066a13dc1ad80e51cfd14be1888d2888d310cc23485370a8214bc29e88748a2b0c5c443446982fe21340bd846906220d6c3b48e7b0a2914fe19a8ada8a2b37b440144b789a214621b4c61306d1117626f831106b611744b244b58622417a234c33510051176309876b0a2a0aaa211c76b15ed103e32f8d2486e307345bc43698206316a182c4f50d510ae62688964854f1da42e1429d896a11a2122c66b1bc508b66f08e0f039633c2104c5a70cf5065e42a8d1083171b54769415b810a041e0cf81e481eb191c8114071885e23fa023cdef1171005e03882f504120d1c0fb8321060609541b2801705520a940ce80f5020e36bc0cb818b0846318c41982b9035e056c36186c103c6011c31a89ef1372196c24489ea82b70c0c0a9832102b624f44df89f30676196c3908a0117261b1c50141af897e131423e415b897e13140a9815b125e197c23e893282b717ac25f84c513323fc408e87e7090e1c940ad88f90e8222820adc741115101c6104834703ee3a44038822d1ce629740d48255035e056c752817908662254492818d1245056e0fb815b068e08b47398041186108b61a3832106ca005c0ad81f70412094c1db8097045a0aac2b2869503ee16ec452896d05fd01c60bf80711239056e10481f706424094117815b04890a662ef86cc82b715a41a383b70b7616140ad4245868e0824748832103ee08bc14d867b03ee3a74104879b048a239c45682d3124109160bf803f886601c200bc1f704120c841a3801720960bd4185401784120d1c0fb832104aa005c73981a9033a0a64151830b020e065c01f8ff707663ccc3318149189e318c62f8bf10afe182415b8368807f0d1c0fb80171ce60c8410482990616041c01f819780d2094a01fc1f7002e39cc190834704120a641858107096e065c264840f1b5e06a401f83e7022e0e620cbc34703ee005c739832104120a6418581571655005e1a381f7002e17741224017868e08242e380171d220a740fb8321007e09541b285bb02b606bc2c281971eaa177c33d853e84130d1c1908365060a1a1434483090002001415382a504120dc4117856508ba192c4a6867513051176190830500020a941a3830904120a9c1b885650206184c1b280050d161a2434286870c82117412a86cd02fa153c2f8880913ee222a2a7c031075e16141f0420982fe0c841828001054a0c241a38209001e094a104c305064200041538613054a1a2c3428687068e0d94681902f0412153c00081e68a9f040c342854f029e3caa2a7c5f11329152e00980090171151634084d70e7d150e19987508a770cd482f8b5e8a6b138c28b452d866a0c4473841ff83fe2e8228dc4f716bd14661898fd48a2b040c684422b8e2a1f5469e8e970d1d086e10d822b061512d615b82b31c2111a66d982b51b490ef60438083003d0ebe2dd858900610eae1898a76800f34f4003894a86d30da423b877c86f3010c4a6839b0ad61a8a008c01115910dde0088a0685ff00444c942f780221d12160c0110c59050e0088142857f00442dc423d80222f620f1c0110f89070e008863c837f00442e541af80222e2a0adc0111f85052e0088d4e820f00443ca40b180223b62047c0112081014e0088f4c808b004431840318022151200fc011003d009e28486ae801f00fc7b24005800a0f44002858d0002003c0f589d50002075c0e88c0a801f00142c68001001e06bc0f3814d004e053426184bd090216348058376804f1a1c4ed82ff060a0afc4d784bd0986120456089d2801f0014007814d004e075c0188bef0ce601140a78bd4808b3c94147872d0eae056c16f4031804e075c0188045029e2f32022c6731e4a0a3c396875705be0ad460240318ce6153c02d83d10385009e0008c0b004e) (ReplayFast.packedGroup 6 0x19d42ce880511fe1254488845f08ca05243d2421b8df6086a349ca6b0bee2d922e5c0cd0196251a063c7bb0b55031606380c50d2508de05185cb046d209e78d80de904b07dc1418481098a0c2a243c509090d1bee37d8282808309840fb83230081208e81f85aa8f9b157469147bb8742120a398c3010202014a1c2cfa907091ade28486b68db70f9c1f185611e6518362238408807300f401c8460870b1eec2ff406d84ca02d4059877502a202c403683a3104107ee274844108c6118434a81ef07ce167c02281fb1fc617120f7cfad03d906be36686870a1207b40f285a5033a0864185860d1f1a11040a484651f5a11f2083c265020d02ee132813d026607940cf86fc8173067436d401b800a0d7c13287cd0a66208405d8585035e107c0ad81e512aa1b3405c821904fe006c14140bb86be09941918ab503de30547a980b90432006c05d4015870a02cc3ba81510e62255400a4731816a1bf40f2800104321cc2410c7cd0b0e07b23e6c1ed0f9a079240fc053084d1126224805305cd13b627680b91ea63ff2020c25b008208c240dc0cb019a252222acb6108aa115c40d905d19e2073c707481b9996073c6bf4817902e206c0e48ce108aa339a40dccdb08aa335240bc1d5039e374c22a8dcc900b131440242c19e761604160481582f2036a409c7d90d51204626282e68dbf1b7c390480f85063adc1db473182aa1cc2406c19d20923a72404c2350ad208ba371c6e30f090b9e26182e70615201622382e71fca00c2401cafd092e2b923ecc31f0fb11fd621988f08fc7142c09c81768fb31b7c3f147ab89d203d2025c38b00951e9e1f0803d07cd1e7e1938e988f2f12c46294733822e421a312c087009506a63cf87ab0f4d036e287818101b60d443fa81f7064e04e4540850b02ee069c3fd80b50e66381411b87850bbe18942198351018207dc3fa832702722a042858177034e08bc12680090a1e365c24186d307423ba433e898081b710cc3fd80db0a1e18940c081390fea2a04193850f141e120c223879701be16044c083a1212e1e1401881a907123d643ec90908f2f283c223813909061e5c36986790cfa18fc2c380311003037c2c040db8a1e1fd406d81808fff10ac48743ff86220ffa3fec08702a11fee21987bc8f33110423e806b1f19189659181808b770cdc198895c81b71994107818f1b2e0d543438153064e04e43128483212e162406d80531ba23ea404b87990b760a6c7ac47f989d6004230dc61b12c91fd621988f108661fcc16484cd11cd1fce21988d48fe3078c80747ed9e76397484347eb886601c23f3c42f119d1f6605a86fc8fa3120423e813d202d1f362b185a883831ae40e0404180823d523d0c8d90f411f1e3e389168a3f009428f47a18f42244a3e3c8db14d224aa3e2c8ff092a24423e1c8d5122229a4491474782aa1d1a3dfc88d112629a444c46fd8dfa02cc00f47bd885624223ddc1fb046914f634381f70a791d8e3dd8763113d1eee16a82cf119518962418d9707ea2192140c2811ffd187e30f8a8516061894573461f8c3e2a1c30d8a7e8f6f10e456e47ab8f6a125c3d547b58822230a3d5c411118d1ea636986788f4f24a424b89168f4b12c481447a391ee24ac4948991122d1e86493862511ad1e7e4498497112d1e661808c2c8f0b17742eb80308dfb1e1400f46318dfa18c23cbc63b1d491e5600090988f1b0cdc1a08a4a8f0f014c05145a18b361684018417786a205da2e0c5c10b011e160298fbc8c23111c308477f84be06745ff4775827a1dd23bec27d04fd1dee5a3849516391de622084e714e51dd6099801e8ec70b2445045b99232143c3ab86dd05ca16e23abc4b50dba1b2438346db805a37cc15545b98b722d2a25ac91915de1d5c4bc8335096a1b6a3b0c38707c50f5619583d48eaf05ec3834753861e3a4a3a2c33709a61dba39bc0fd08991cd65798aed15451cb65a98ccf157d058e18b81628dbb2d44383817f0db91cae2a58f4e8e4b3adc05d43918722119236ec707123205ec577831312f20cd436e47238d5e3f4a292c6930a4907d634981f48e1b078c6cb4707923210cc5a540ad886602b237ec1db19d11bd609b8a8e8de33e1c7a146e589ae1c8a371c6891e051b761ad87691cf61b6e6f689788db31744357c7b50d5d16ee1938e8c86d70dac2dd400786d6001a0dcc36b03711ac61b586d88d5f0dac3b0452586d6149234dc36b0db51a4e1b586e48d230dac36e462989c619322dcc439164d14de7e985b90c510eae1d5868e891714dc245460f86861a0c10581f30c1d19de006844c84730b9411c8ea48cdf0cdc1878d7c85770d0c3418e7b0fbe0aec3ae401784c2005a161c2ef05850f0e39080eb023a0f0a1b5c36b08661fea336c321183919a62238ff88ccf11cc72445e78bce1da2212c4250d510dae1b588768ccb0d5406046439fe21096212821686d7190c1b586650fda0dac332817b09ba20021b4c7d50e2a34f41b4879c8ccb10c43fd46618a063e32329c0b1003e0e4423046518c8e3a92021c0430ee117c62398b9a895b1b1417243c984ee300a1b5c17b06d62012071c3870792184c7d084b30b8e038c78e43ab8c261a442e38fa086d70dac14588850ff60dac1d586c50d92032c427888108222fe4411865910760b5c1a58efd10550eae3fd83ab0a020d0c3418ded0e42))) (q (q (ReplayFast.packedGroup 6 0xd643a8852f121a124424d8497020612d44819087122906d6189850f06b60ae43b586130922123c48d8901036a312c48541438f4608b408b84411ff6243a023c047087610cc46a863b028607b4473848912220b3c08b8057115910ee21988c50866011c46a863b06520ccc45c81f3062a0c4449285c30a5e1a0c3b4810318321d72023c04708762922038c33709a2122421c80708877231421d8b7303da29b4528833109a22b6c4b284b714be123c24486130b8e296c7d08a60887723145368a0909a21dbc19b833114de1bd45284047808e07b422e88d506662a742688965096e10ec21c86130b8e12245468a911f422a4a22ec047066610cc49184ed0032239c29b819d08b914de16788ac89db0d640f6850f0da61204243c48912211206320867888cf038c4824071862613c41ad8965096e1da43ef85511a4a1aa432e8536808f10cc46a84330f960ccc491835b09a2259425b8613008e06840388c4b122111862db872288bf10cc475445582960952222c4e70ca50c1e7d485271d75074e0e98d4486070034004814685f70f141e883d319f109f613e810f0889062e1948bd303150bde17b85d90fe218cc33442f7860e1fe4157c5fb201d08f617d84eb0d0a17e42fd81e305ee011422185550d56173c2338303081107fe1a986b9055e115411e82f108be078c0ff803088bf1ae43158f1088ab17ec63f44498bb21fe2106c1f301621db410640c7818e16c21c2c3850e410efe24187a5075e3b4a1c8c10d0226007a0c4c6b91ea1061e0c381890eb90c6630e83190bc10e360d3801e870b10fc2a2422b863e08aa1b7c32b0bb6157c351436183ee0d2c3be435f87d2161c1f1400781de001a1a6c11d0cc10c260fe801e85e70854016423183fa08c20a1c277069a054c13f81f9064e050a173c30105e60aa216eca93106e2a6a160c19d101a0dbc15541438c761d340a1904c853f2bb432b8aa685331e044ac4207866e0a9c1898c9d0576081c48342718d8e0d82132c9092066288a0a2c145058908c61a58f46845f1c6c819422d92561e4c45f421b93121e4c4a040939036024a10cc29f0f2907ee08a839083df0cd42dd41ed802a16e20d4c1f70c4d068618f8de481eb10cc3ff40db8652023c34f40bb88562b72058c3330b85010618b8a0a802b036c191801504c20d1c1b284cd002a10cc06d850f0162010407a801702f20d1c13081f706461b3414c82710d0a0844782842704aa02ec09e8eb7097e209207ac01702f21b1c13881930f86110407a8157097e3af4083c77500d211fa07ac17904e23c1400b834704c207dc19180bb04aa3adc37482831eb611f205dc34704c207dc19182dd0e4a0952020c0b101b6005400b8179068e09840fb850f00821b341388f050e560bd4407827e8083005c0bc834704c207dc19186c704e20104782872b05ea202410d822e8163036c35e801502f21fec13881930162055c2628ebd0eea01a424340b181b605e478284330a12005400b834703ee0c8c173853d090241a40a48ffb0f85024e46480d1113501b62c3847c80730344463401b9e32231a00ac0150866006c01c88ad0f7a10cc03890871e76053c82e8cdc8073036c28781791bf2024c00d8441002a10cc191806d0d9a13a445680f50162053c01c84630d2a40b47ab837d210e16c2036c09301be006c21987bd00da01c2049c0db0a120d2408380db0a9e10cc00d8509002a0d240bc83230a1e37e404988ad13c205347c6401b8866036c0bc81a1035202ec21981a100361ef433e82e50f8a16841ae87c2834302ec06d83490a12041e41386b4817710cc06d81790176143c6fc81a90866036c0bc80dd002a1b1c00d87bd115a1f140838083010e0682083c0dd13c219d42d0909706ba03dc3e387bf0dfa1ed41c58455102d02ee219801501b6143c0bc8df90a9e1af405d898106be14240838083010e03743fd81a18dfa2a043e141078f7a27840838f5f071216aa083c9e11ebe16ac184855f0ac608b440b88d9122502ee4578497114d01b603682c08163143c36680db06c610cc19189e10b621ef417d90870b5605243dd40938a1216c47af85ab0ac61f342ae838d0abe08c42328f3b03f23f02036c3a10b36162a00ac0db2116036c132801508661b441a480df077e231200ed0970df9006e40087bc802b036c84587eb0116006c3f580db0a1e0994191835f020e34cc0f281ed0342167c00a80df05321604018801d0176120a00ec3a307b21bf42098219130900561af82650646107c1c28fa900da005200dc4cd102a037400d808b0036036c132843306460d7c47f801d029a053c0428081092a244422080930e623bc45cf8230803b036c1328433064601947ba8ee103ce2ad4070819d1de211240a6814f0f4a125423089108037006c06d826503da167c0f2819d034234cc287832306be201400e83e3207202c406f86cd03f606be0a484828163142423e401d81b60c8c13281e50342006c0f6859f033a0d7c4028d330866143c40a83a303de00740d780df0d9a06a40fd84e90162117c0fc881d04fd06be13281e5074600740f6835f0b3e0c8c28486bd035e0e1420f41af83ca06840f6859f033a20140cf80011a6606bc276401b81b609940f2819f0a1e1674410801b090604cc09e87751fc61e1a2cec0db06be09940f681e503423bc40ce84330646) (ReplayFast.packedGroup 6 0x1104829864919ba18c452785ab095e161c80640c186061852047c50f00c601f40478347001e1b340858cdd0c62158c69d85ab01820972088cad112e212448528602821b064c2b58fd08217064c30a40db8b26023a06ac2771a7e034c1c8400f801e143c03180da801f0354089808f00fa003c1b18614801f018c06a811700fa0524089810d0a1e1f041a9810b0a1204444f085b10aae1b9c11483a306ee1574184809f0ff6003c3d284168223035408b81490906042e36e80ed891212445a140d582a2023c59f850f00c61f041a9807d01da0354088810b083e42344f0410b8606051c7e8896d1fc103b61a9836301d9035603e850f00c61f041a980d513c1036e06d818081db38b431840db8d7a0d1c1bd86b30bf617e425780da81ab42342d585330b72202a069c157046103064b982e6811f143c0c0806382f20304031862b011e034c06a8391055603b41fe867a81db018c06081790216023e315835110ca052415582e7023203b412940638182023c03181790a1e30a4069816f072204bc0458085045a082425a8491091e05ca097c32901a6018c1a890a904da0ddc2dc803b0c8a0aaa047c0c102f205bc194810b10ca04bc09a81490346365c2fd85f9011e0aa4155827b0349068e194835104da189c322863303c6095a0b9c489161905be28781790dae0302085c0d301aa0e440b740c18ff605cc06081790216143c3d4411984da094a085c0c102e605e4309864102160efc25a848f0912046404585a703d6068c1a8815300020a8476f82a303f9042e0b980c10c82134c3098179021612d42448433122a245c4bb88ee82332c3c47d8fdf1431042e09c822d02261ff40a88a0f021600f42588fdc818303040bc81191a0208b41998117055b30d43f5422d95021f8a104c7b9057e007c04090708097068c02540c1823205e40608333022e414a060c11906a204e40608a810fc6044c0a887fd141a0aaa08cc61302e605e410487b9022e046412384b50922123c288822d164225dc58f4247870e41fc65e84b916ba40dc0a6808702ed08260b9817912e60ccc1a8813901822a043f18113041104663dc81190fc508263fe82ad090505ce0b9863b048e08243f540f181e22b92123c7fb02f205cc31d8351048e09b413c8fe101a603540df8391055600ec0b743bf86a2142c09c80c1150205dc089808502dd0cce25a850f15a223f42488489066e134c48d876f145505ce0bc850f0daa05cc3fd832909d61a7c31986a10ba61a141a881530fd6022c2e48e8703d60a8c14d81fd861607f415f815082e71fec0bc826d077e143c36a877306521a141a8815309d61a8434f86330fd601f419980d301aa05cc1c88449080e100c279830b05fe0a6c31244f386021bfc303433382f209b425a835109e6094c0fe8333057e15143d3444986521a142b684cb0cee3f42199c50f0daa09b419943bf8a1604e45408177022618dc0bc87fb04da142c540813902ee044c28786d5065213ac224869f0c66194c1a88139077e0952329c30121520542301c43311d113b619084ec8a53040c301441f94ca107a224c5270a52112220fc1e3083d18fe35c8a1e8c5f12c472a462b8c7e18bc38641a5834a078a313c25306120c043a643098612094a30ac6311fce3372301c31b09a605822edc6031c8517262cf85a5006113ce2798256817f068c05f802c8b730c0413d81e304a90aa61a881531eee023c154455795e21b9a2a2cd3b04ad0a26190828889e7094c75b8eb50b12052a08cc441023109962198924803707b400d826508722462132c047098e117400d8979164e1b7421d89190eae176c3b98b36803710ac27984c70036134c00a8265121113de003816a84cb13dc5af87210e2a099200dc4c708ba13cc00d85570b9200542a2833f09ee03440b687210b761c542dc82131481155e22e84f3098e006c00a843b0f56155a2edc4f716be1c8424b8715042628fa2abc557092e15122abc92116ca1f9451f401b898e14242ab854f0036172639987ea8037172400d851b8866244200dc5bb092e146c00d45c996c6125c5a244f388ba131c02385c90bb61de421d854f13121854279859d0866226c1a088128c2b17dc4c545c98b92176e21988908b931fac39985428b770c7c36f45b9882224aa2cec433112515162088b468a87261c24b89748a6f10cc44a44ed95720f0a263c433118906860d085c2884b109483644b7891207b223bc4910db9001e02a800702c1109627b8e7b0fbe109222ec0471e110b0630982c0887713ac138441b88722a42199cdb51c6e11dc721430582f21fd215cc43311e508b654c8491091e2b5a0fcc29f0e69011e0bc80470fe9025626380948373154436c41b588360c120c5c4eb0bbe062a0a1c30f108902a60fc8fbc808f10cc46280a9008e2a6c2198143087622c20a1c33306b2150c29788d10206124424b87e7096a421c46940a9886602a40238921092e050c3d5891082870d6425a850f0922123c48d890116f6398a078ca290e8a2d1a054c047086608b419980a903da00540da40a9845a0c4c269835906660d6c15c876b0c261f5449082e90c36185424884b50272050c43283c901860c4c199835b0ed61c543b482b9096e1544340852f15f200ac59188b711c207cc2e480a920021d7407881b8845b249c11688bd087712440f6422d8666)) (q (ReplayFast.packedGroup 6 0x6e0bc801900362c8c25a4063891e119a00dc7fb086605e400d8925118a23c433788b88037006400d817900c604dc13e846b124a23c419b852f0fd6040c12340638866239a00dc1790866006c16488f08037003c3f940198032006c2198062803700645b689111452134c3b783311575006600c800f003605e43328079092e027415c407980360064332800f00f2011c04e8bb70e2a1dac24b8433118e02c416b88ba80f3006c00c8665001e01f4219813900f20b2416b82c511d101e6007807880fb05e42d1832d00f902760bc83550382365c1968a0f013a2db4408407d86aa2db4807809d1022283a03cc49711ad00660bc801901e20064488406382f223ba00cc0190609006e0bc84890969006600c83590912051425a401980320cdc27a86830622133c297835b08a21da43af87df0369006600c82c908bd0066007843311b5003e2698019050a003c00d8047091225d4142800f0036123c060807d098e04340f9801900f2011c08b8641155a2d540c88147016208340a1876b0b8e02943ea8f0100c5051e4b3895f0b9a30d44b040c1850a003c00d807d021a006403c846b008e131c0f58aad0e0206442e3820d12c501f61908019050a01e4007801b008e01f4360834908961224060859c80fb0c84142800f098e04340f9801900f2011c03e814705d626241378681063a262c1a0822f1129051e142800f0036122400c804712e9043600c810c811f2c1c8528aa88033134c142800f08ba051c00c828500f2003c00d83210d820d241b2848f0912023a060c641155a28ec59c408f81820a1400784c7067e01e400d84f102ea0c6c0ac808f0f3a184c33f8911155a077c59c4159922a240c32090111671051e142800f08ba0064060828500f2003c00d84c7028e1224190827705d605d448a84ed122d051e142800f003612241908019018201e4263814705d609bc0f9833f02b21a0418e86f90e420cec84188e682b305d459d8acc828f05d44884019828e00640a380c1050a003c03c801b02b2123c244850f0da628a43208b392022286a0b7c2c31571056613b80c1050a01e4007801b08d60c841758489034613b45164147828e0a1400780470a1e06041428079001e006c19086c106920d9413384891452190451d8aac828f0a14007801b1486429450940c1850a003c22e807d82b201e6142800f008e01e40b7801a80f3134c142800f003612442638147050a003c00d848f092201e4263833f00fa045c22784f10182291418f808f0f39051e0ba8920818322ec50e8613087230d45124079850a01f403c8647001e131c19f8117003613c4248848f20a6051c0b587210e2a01f4142800f00360304731821316f624020a1c0b10eda050a0bac175210501f6142800f008e143c0c08593050a003c00d846b008e01f44b8410d850a003c023894080fb01f4235850f0922043448d416f8922261a047c7d30fb639ec375816b1cf61a040b68187000d003e007808f022e190415687fa828f047438185748183124451f408f8182003c3fd8b7b0fd501ce4ad898f0f0225f2031c21b12dd003e031800f1282023c039816f028d068e51784891469051e0478073001e051c50b8a4306220cd4212414788761fea039c00f147e125c514400f80c6003c047814702de01cc0d281ab034607ae4ba848912f1068e0f781a30ea225ba0d1c1a312d506ae24a8974834b003c0318963011e051c0acc6c71ea1051e031800f0a8504be8528aa0801f003c097808f02b206940a38b46834b12240a381a480e70ca434280d500e506963bd8b53034603d20acc00f09162444007812f092e2d940a3c335061e1092007c12f011e051c0078ae50876244421c8b24801f0c6c2698ae5168e0d1c488800f20662cfc131871304b22aea0a3c12f011e051c244843302b1068e1ae863b0652173c2e981a18b4219ea0acc92511e2056448c827117d212c42578a3c82b323c421d8908828f0c6c269812f092e200c5b28347001e248459f826320660564565412f811e05bc09781471686124459b83c902e70b4455d412f811e05bc0a38433025d05be1a986b90c761d2c0ff863f095e2cb435a412f91de04bc00741478866023c24b84891232168c17b8e62825f1af4144408f811e046621988b8811f018c21988950866416c047892312221f642dd86431249023e08c8b450912125458d808f16a1046608c812f066a0a9c73d8e67023a2a3c0a381a1166e0cec55d4147a01e023c24185fb20360ffc0a8412f95ca122424a8ad5011e2bba08cc54f090e2462088c1ef06b5023e1ae900f1f9a078a007c00f0182023c08b87010c8e0eb4155410d84261c4c73d8b4f06762b2a060c433011e045c06086dd021a249c24d8903210e18d2086c08f02171fec07187ea818303040478433091e124449389011ed2038c48540c1811e10cc45d849109361b744598733085622d2047c43320b501f624484911455003e03e80c102261854287806301820604047814900fa0d8c00789e10b621eec2d586450aba1e945a6400f8a1e018c060808f0d0a1f0406a8117001e04443ab40c180fa030430a8cdd0c6206ac5e380db8b620d7c2d540c18a1e018c0c080630a1e1f0403e8363001e27841b1908d0a8a3ccc086408f8a1e003c366807d011e044c30a408f80fa143c00786cd01b6018c0a880c1011e) (ReplayFast.packedGroup 6 0x7040a3894e838301ec541833506223a0446a407b82fe01ea007c00f04e506fe00784a0836f003c60641b5801e21ca0d5c00f123906960078b588347003c24f41a1801e128a0cfc00f0939064600784a4831f003c4bf418b801e28da0c4c00f14c5061e0078b288303003c59e417d801e2b0a0bbc00f16ad056e0078b5a82b30d0c28083690e420d340b54147801e05ec54a4117822e191c23141458696051c07d825f1cea05120a3c14705e206a4526872a828f097c07d81a903ee025c2a5869d1eaa07c4213819f1f8a15740f4414583ee093c754414389ca1b1428b41378d121a2c018410f821e169c0858137115a163435f88e7036e05fc1358e12826f042c462410f821e169c08586bf0c5204dc0a1817d04d6295c2168e511381050e0a1810f021605fc52b4143826e169c08586290286032406e8145085a278a0a2c1b7075235420a1c10b0d7e24dc0db80dd0c7a356a09bc6290b1a10b455b410f821634d408585a706b209ac35f8d6302f618f2085c6bf01eb0d4c28e40f185de3bca076c00f15e9030627c83370d06137c1538e7b0fbe03ac10b8b9b1fe211d4200407b801e2a52038c66b1c81011e33886730cd6396a00cc3b300f5005e186801589f614ea007c019001e0514102828501e2005400b82e900e203b200bc0f1002a0cdc0a2831101ea03b400c800f008e03041a88c39002e042c2878acd031605da076c015062203c419b814501da03d6738878081db006402380c106a230e447340158032003c00a8145008e005c085850f01da1a343698491026e120457e40ed8032003c023801715fe03b400c800f008e005c085850f03161eda076c019001e011c00b88f0818300640078047002e3c2204ac685021e034a00cc01901ea0304023809501da05e40c6894e803303d40608019028a03b40a18a8305d201c207ac0c1153a03d40a38145089e030424882dc828f03040a18a9d012a03d406081810835050e06088d481eb03040c38a9281db03040858a9e818303043fd8433028a123c24489231222038c47f40c181da0c940238347012a09842538143028a12440768047012a005408580f509a6051c2ef825b02f202940b187130fbe0114060414782b205120a1c145092203b4023809504c207dc192810f1092398c2ef821102b62d9c3a1881e81db03b40a18095028a124424482c9028e2aec58b815302ef10e455b41538592239a0a3c2c91595050e0a18095002a04dc58b87fa81db025419580ed028e2c5c78a86390baa35ec0d08434828f0514244851a81db0514248809501da06047314143828a124404a818f0302064207ac10b086624a2078c10b04c902ee1d3848280c7429446e4047886623140bb84330176050c023806302a6050c02387fb012a0b5c0a340bb812a03c40f68491085e23b405d80e301e90606085850f0471051e0f689231242122458b891081eb025447a88f3162e03c604a81ed091223ba031c0f50286011c0788433012a07b434682850216018c3e340f181ea02540f680f10866042c4958b17028d03d608580f482ef05e40a141538bee16d20a3c10b092224a20a1c433112a10cc0a140f182162d1c25b80f08287231420889250217050c343850f028e0d4c085800f1f1e0c9c0fb81530216003c0c481ed02b2194407641538302054c2868e050dae18ac13a81bf02ee052484481e304b9035612f80b881a70c9c06980d504ee366469f838c8217042c3f941478216011c0c0410b8302051c0d1831516da042c1648acc821710cc04a81ed0912042c48841a382861fd20c8c8f308722b7a0c7cae7030f12dc04a418182863c220a3c433012a050c00a8147096905d61a481750bf60eda0acc4911cc5050e0a18095064609842d9815882eb07dc130832304b60bd43714159812a07b42198147892224820a2c1ed0129050e3fd81430d7a0b9404a414382f2131c0a18433063e134444a8f19085610bc39085bb121223fc3ea83ab1221050e2198922827339b46218aaa822b0454582865b155504de572848915dd04d63c68a5906722aaa044c5f714ad009e3e8802680f301e4222404b8112012a08cc6a503f10456235829e81630cd4058410f82aa0d8200cc205003102a605980a8821b097c79c40f9860208da05cc3270171027626b861a812b046400cc7fb003203e407887eb021e10cc49187ed08ed006600c80f901e21fac04e810f021a09942488433123202542949086821b10cc086410f88662482086c5590922246207cc0f10fd6043421980f8821b038c3fd40f981e2027441b89228033006429b40f18866244421990590866027400c800f112a235424489190a9e249404a8bb68183263414c897a81630d0c19f8a58813b006478440958e2639ec3ef864280f3055c03c407d85aa27ea022ce7b0fbe17c4075401b8236055407c40198ff605e400c8b23012a011400d8019001e01f204ac0450036006428784e70a1a365c36b81c303f602542328463071e110c0f14095821e05240bb40458032011400d407d9b2e0cb41aa868702a60c1c158807d012a21940c78b6d0505025609b8a3880fb0c2c04a8d4b1e0101163f5838709aa011403e8865041e3d9478e84130d2a12ca03ec135029a40da022cd970a1a01140a48115021e05da03cc4e709960fc422240458bf617e411e804505e211942aa838f03c5)))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c06940c989623342061c3531f1502b64da81d11f050286065800680ff0284185400f801e057201fc35303c61152007c007001e01fc0be80ad0d8205dc01f82cd028d003e003815902b6003c383817900fe05f4852818e801f003c0c4807f02fa056c19e8007015a030c066818f0a020324076816d17f21c8432c871503fa063461e818a819301fc064817c819b01fc0be817901da032601f80c88187001c00781890186032c847818e801f003c0668006801f056c007815d02f207c20aec00702b300fc076807f02fa03261648146801f08ec007407f837a001c5b6818f00fe0324208815a8193001c03f80c902ee02b45b6818f03d6051c35e81a51d4229a43e981811cf61654841870680ff03240bb80ad03d6051c0c4807f02b61af40d28ea10c3a1f6c7ef86eb031614544a58015014a05d203fc189019205dc5b6818f03d6051c5bb82d900fd0326056834506b22db40c781eb028e06d433186c103fa056c26f80c9031207b40d6818d0e2640cc0c540c9862e082c064860f0de21c8473c87d50bde17d4483879d0aa23f4c30c86ae82a72d946678aca828b1f5c0d3892c825b115c0e141238bb218b208fc03d1f39043e4ff8939139217f44ce40eb81d633146aa81cb1a9903ae0758cc1039a32fa075c1d903a503061e983d1077233ea044c0891601027649889970822273204ac2ef213501ee272836e80af3ed40359036802f397c1ca87710b9d005604e8007030e005c0a38add01822c9c00a8057156e05ec075896e80af061c00380c1164e005456e807b030e005c0a382cf13c60cc46f38b3309be0c4419d84fb02461c8462387150faa040c819894b144602940ce8057025a24b200acadd1662025459a818706220b4416d8ab713c605ec1a7896f0a820cd459984df0ede0054511814514bd025600b814706220cdc71587e90dda0b4416d85c303c22adc4f18a2314be02540a240c1800e061c56e80c11662043c59a807b002e051c18882d10a022adc29d813f04ee3d8c52f410f9662005c0a38add07920b4455b40c1830e140c00380c1166a009e35f867d021e009c258864c8183061c00b8147099a2adc16789e30662379c59984df06221dbc511817b12de10a44a98c9d14be1c4c347825f0581005e142801703f6061a00bc147030e001c0a98b2702b205ec4b7833505ae2cc416a89e3002e2c945db87131cf6420c6488a5f0186047c0d480c0802f057400b8a5e82bb061c08f86c507aa03020acc2c9156d054e16484cd156d03065118311030e02ac05e817b05aa25bc4f181870d8a163459a80c10e421c545db815d164a0a4c14784a90c7234ac0ef8d18823f061c2c68b35066e2ccc26f876f14460b540a289e281d70c440c3858d166a0d0c6f38b3302de0d6a04ec17f030d01ee0bd896e800f001c44a817b0355001e0d5817f000e23c404e81ab023e248c36288f1000e054c08f892300f60904488407b80f624940038bb70e2639ec060ce5901d501ee478800700f6027616b892080f706ac003858d02a5001e04e8007124a01ec49082d111ce051c59f80c0800f06ac0bf88f1000e06ac0bf88f100f6248476182d111cd001e003892280f7051c0d58de7124601ec08fc00711e1030620888c4813b23c403dc17f0355001e26f831f0fee0cd41ad89650a321da43b585511cf61f7c38a894b1a7a00ac00389250a021a9c7f880eb042e15ec30485b700aa03bc0488524800f0cd418f80c106b61dac38a87691cf601ec26f81ab0fee047c48c84fb067642ac0b588e7000e163404e8920823f0c7c1ad876b09be259430981ab06d2244404e8679124103061ac807b035629a448880c1124a1414757815280f706ac03d89250d7e248426f86c311e20b5c19a831f0fee02741ad89110ed21dac1b48e7b0e2a246464884fb09ed01ee26f831f0d1a06ac3fb834300f61b2c47880c1122229a40a3835b0a321da43b5816f1cf61f7c38a88e701d6085c7f8894b1a7a047c09082bb040e02442db802b047e07d2060c8f1068614040d587f709c2056448c81ff028e299c3538ff10cba03041028a670d4e15ec26f831f0d0225dc1ad85190c461dac2db869b0e2a08ac3d8894b087a17441fb873e8183030445c41ff835623c40ac8919214a239c0b78af680f71a9449184df063e06ac367892103fe24440ac89190bc20c64852861300f619b447341ff863e29a465281470fa61f543ef83c30eca239a0fec1fd01da0694363817683fb07f457e86c515fd07f636586c916c507ee0bf8adc83d333641e683c11c5d046638f83c107ae38ca08ac119022a2bca0b7c2770ed205bc3b5410b8316042c0bd8940821707ec50b8335146613ec0c588b90402284c2c681ff148609a408581fd028e290410481e90e2508260c586c504110806188818b06761c8438a88871446138c852864d148507fe45c8a17066a062c2c68a4303fe29046f386c5028e0804390871504132edc1208a28840313ec648820b02d6030c5108a0883ff285c0fec3350bce2bda085c10b167e284a085c18b1bce290419d8e7b0ed22bdc0858a4283f705fc0c541ed83da06aa0fcc5270a6107ce339819083e339e40c7410782aa12fc2628157020e007a0f6c363015907ae01f81aa83d339ec2f240bf817e080400f41b78ce606da0e1c3cb0ece3b040d141c18d0a2d34380860a828f) (ReplayFast.packedGroup 6 0x3fcc04580d11986354403a8d6081a300e4068866b00ed098e1f183e101160af212cc22b04ce082410781e91d1609720acc1e902b23b8456980c083e7004c3c282630df9069e133807f022619a45408775003e069c05d8784834f099c03f81131502007c0ad822b0412083c0f486cf0d0e05c426080b7045a425c72f417184ce08ac0abc15702e1044e0898d0104ea0aac2f183ef03e505c60f4822b0eea007c23f83a304ca01b472f816c82af08240ab8ea680ff08ac1338209041e07a40ad85650d2a1b3c343826f1f22193c7bc864b15020c9c2238259029204f415281a70dfa007c1b3817100fd09be0ad822b04ce082410781e90d2a1b3c343807884cf0054216800684cb08ac47141dd83ba0534060406d845601b40ac4263855e0372130c15b01a6258c0f480d3130e0b44129c4cd12ad07a6069822b028607a44c481e9000e08ac0a1815b09ba2bfa0f4c0070b8e094c0f48287120d07a6129802702b6171c580833503d1094e01380d31316056c06989630b8e0cdc0f4c4df0a3107362208252830306040f440eb81d603940738cb91966073465a425b818205b4342822b0f760e2c1d1812306ce183212cc22b148d027e57389c315c20b4c2668aa0801f027c00741b5836a003a03dc07b001d03d607a800e830f061c00741f383e6003a026c04d001d07760ee800e84a73db4007424f9ed6003a123c535001d0326064800e848b12b400741438286003a11fc629001d08f6326800e8473198400742378b1a003a11ac28b001d08c662d800e845f329c007422d9daa003a115c503001d08a6282800e84371aec00742178a0e003a109c6c5001d084635f800e841f145c007420b8a26003a104c4e3001d030e061800e8373195c0dc42078a4e0e62097c12f15d5018e03188f6840701946d14201839233320ffc1d7039236aa0c6c57f06e22e220acc5b1031a16a208dc159023638ba0fdc1fb0005056608d815919d907ee0e481d519bd01a60348ecc813f027c04b8ed483eb18f400341e795b600520d4c1a9000d07860ce818b02f233da0edc749000d070e0ce8181170d005e01e8016828305040c681e681a3034446041b989f20cdc7388ef482ef16c40c68f2882eb05dc0ba41b589c6404a07ac5850b5a1cec78f80f4835306ac00a419f9e9e3b3420b40f5878e03d4633418d8b4a06260d48006830f05b42098ed50b7a136a0aec3350622054e370811080ff01fc265401980321cb2092c79d120e30f40dc411b831a0624675407781ce33ca02fc05f08e611bc6a0405f9ace11c46a1405d85ca0052028c18103163592027c0cb126d00a633586711ad9008e10c811a8033054c0f08657159d000e12280511b36000c1598dca80070174669805f1bba076c0c380511b36013c00180190dde18044da8dca80070174669805f1bba01446cd8003004600a46898dd900ee0574227894d1bbe15240568dca80ef013c0c3806b08da076c3c487910e121bdc3ad812520f20b8416f80e70e3101ae38881a080bf017466980511b36378c68d805f03421e24300840d1b95017e02e8cd31bc606fc6ed81591bb20794114405180ba334c0da805d19a6017c6ec815900d600a40e18d1301d201440cf807680a3017466980511b95070e02e8cd3000e039c108419f8de63b9c0d0846b206d017e02f8ddd00ba334c0cf805d19a6017c6ee83d9036b07d46ed419f831a410c6ed405f80ba334c0ed81b50f5a067c02f41b580ba334c0d68186833f0174669802503fd017e1638dcb00ba334c0c3805100310176103805d07b6376c1ef8ddd0aee082433981a10f123cc402f405d840e067c02e83dd040501766ed81fb040e376c6ec8209029a366c02e87831dce070a02fc209040e06d402f8dca8387080422b81a2833f37641048207033e344c0e18ddb041e084c1058782842701746cd8421042341146a3420f9bb2070c0fd8dda8387081c1ee8ddd029e06dc6ba419f9bb2081c104802f07f6067c22b8200833f070c0cf420d8322070e76081c284173b9c0d04207840e062c6ed42099a36367a103c179030237644038ddc840719cc6ee4201829e35d20ffc1491ae907ee2c18dca83eb378c33581be83c3196c0a9404d83c2013204cc203013210520f9cbc71ed61ddc76a40cd869603320f8c5611e5105560ab8155077907b62398d0c83d7062c0bc8e4683d305e472641e3864e08d20f0c47108de37220ecc3b30b1d068e1d981a283430ecc0d041d387660e0a0e1c3b306fd06f61d98380833f0ecc0cf4191876606420dac3b3073d06b61d9859882b30f340ac41ab886e05620d4c43102b1069624c8158833b0f4c0ac418f892605620c6c3c102b1062e1dc815883130ed40ac418787ae05620c0c3d102b104e63a08138815b15e40564145864e05120aec3d703e5045e2748116826b294c09a401182ba00420bfc15d169905f66f381ea82f7137c11540f985e203e208cc15903d20e4c08c4179878a0562013c00f0a12009a099c133056a0acc6a1413395d2356203cc4410f323e34099807882ef11c42378db2809b395c6e0848308e612d402686dc82eb36c42398e3482df11e423d84088073172c01c88968213270c08489a081b7036c0b6c2fb07d205620aec4e503d503061f380c102b3056c0ac8ad482b705fc007415981a625ac076c4dd000d034e0bd800e819b)) (q (ReplayFast.packedGroup 6 0x2446a480d707ea08ec6f5857d038900960ad80d3029e053400981cd002e13345698a1100ca023401b8029005600842358027126a00940d28459005a22bc4dd8105005e0acc15a8dbc805f060c6d38d1f0242029c05586b10e520652016c1d70392385c70e85870b5d009e0e68a110056009c01681d703921f2470b402d851e01940468021142200b401f89a513860aac0be861313da137c017403f80ca0234010802d0cc60a3c0c1806f08b2114c01f88a3021224c4171817d020a1d543ac89cb1dda03146728194807f00bc1098d1c805f07bc0178965140500be4bb893b0a0200bc15982b71c3d00be188893b03de054a016c663051e26cc4cf89ad033226fc229817d12ee26f2015cd6f1aee36040e482b3135a24bc45089b3062213640d2816113761c4c0138e7b027100a600b8178804b027c01282db059e2af2012c9b305a227aa00bcad30012021c1ee814d029e034c2358017004a00a46dc80ef1c2e0acc02d806b0cd6393a014c46b0ce606843c48601005236ec4da8e1880531524235867303421e2c7768f250f1e1eb43c48709035a07640e885230ae637346d38e1b1c1203bc3978d5300aa049c067836b0056347c10f8028804b362c6b78d8d0ce615240568d80802f2b4c004808707ba053c009814d08d6005c012867303421e2c3c78ed10f5a03cc6c2885308d619cc0d0878f0f5a03cc3c587b3005e15341fc81d90a4217441028d07005302dc05e809b049d00960a7846b029a004c1ee80870012005c6c983f91ae2364c2a9846b1b060acc02d8025034219ac6ca40258f161e2476887091f6206f200bc457025a00cc0d1878b1da21c140e985470ab6154c6e28dfd1fda0a140d94013802e004a00dc0ab142d005e0a6848301160204042814d1dc208e410340138012004c3cb82648027001c00a808b035500360d7908d0016034c0d784cd15020014004822b090611f47f1811d029a04f4223800d00260bcc06486cf02fe1a5c262801706ae09ac06f80dd04fe31ac07c85c900861e5c0d4401785e6097c2d886db01b6005c17c8249054a051437e9038802f05fc13f825d05363d3c496401384da077c0168007002617ac00b801b12c6261c1688956803726643a98b00802f25044cc8a42802717142e48188801b0024005822b08fa0324367817f0d2e111c26284c30962120c09e814d023a3f8c06981af099a2a04002846b003600a40e3803f001a167c2e4814b0b8a0794142829b061609440208025002e10740098986804b1084012404199da382c03a8e34804b34dc6ae8d6119860094242403f86ae079414d830b017e172404c8118805316c436d80db178e00b40fd82a505f2095409a809d062204443b48e7b000e19540b48934803705fc34b857100a602e40f1801f01b602cc1bc401785360c2c128866b00ee34e46ac8cc90a3e359a006c17703ca095c832819f0351002e06981af15020014004822b046a120c23e814d027a111c32582ab001a16c4832800a801b08d4115847d088e192c1f190391dee18bc7a780b303362f1c2cf803f001a19c4038400d807235746b081bf1985002e0ef811a800b099c115800b210e001403c400b845605247c64009845607a4133807f0012110479d8cb7046200140368409029e070a004c0070312002c13380090bb2174c11581e9001a031c52385c8801b098427f80cb0312002c1338009046a01fc0f480d302b604740a6813d027e0034014801382ba2bf2006c5d90ba6177c342820904563b340c981070996111c2e4826d036207ec0ae89c6801708ac1338209041e002434c85df00fe09840f480d30016003400b8181002607742608671045a2d747a7892101960142009c00b00fe08ac1338209041e002434c800d002e0534266826103d2034c032901b0146011c1168f4f1596116c099400d801600243428267018205b40e18e5f02de047a005c0090d0a099c0059093018205b412d812307460e2c1b3816e8017099c00486850456053c0a680870f76048c223828102ad0026005815b04ce00242ee807f0ad215742b3816d029e0aac0a6852720361c0c13680030e2e051a005c15b04ce00242ee807f0ad215742b3816d029e0aac02081e904c20f840f5861f1d261e82004c26702b608ac104820f03d21b3c009801b0d5a02ec05a80091fc6120c116814d071607c4060400981a6064c1338009001a002c2eb81e90b123b842ff83bd0716043406d40bb84ce08ac343807f01760ebc22380f702ad02ee133822b04121a1c0698fe308fa120c3a3844703e61dd200dc26702b608ac104820f03d21b3c009868700fe034c0618fe901ba0be405486110f0a028c3a3801b0dfa1dd405d40a384ce08ac26084031fc6238c2c3816c8037004c13380b5045a0e2c0c440138026178c75d801b04ce08ac104820f01a2056c0f486cf01a6030c13480a281a300ec41c8bb9030d028e0fc8141057a38ec1be810e8037056c11582670412083c0f486cf0d0e0fbc3a386b70b7e0cb403f801b02e21cf4408835304d2000c0fc8141057a38ec1be87171355004e0ad822b04ce082410781e90d9e1a1c03f80d3150219a40898171034e004c0f981f91d7605640518f0f01b9028e2f185bf1d7607e4260815b0456099c104820f03d21b3c1e4828500fe098406980a30bd20964134826308f23fa414e82f905de) (ReplayFast.packedGroup 6 0xf4513859b001a007425a83df065e0d5c014885d1cc2083c7458ea520ba054408e8043126a13ec0b58e7b0ed2020401f8d0501ce32ea00ec4b50b0a071c1148f5f00ce0bf407881750e6e01b2005c01703120e1c00c81c7178e289c024856f0412034c000815b0006101446f802d0056030400e82fd00460d5c114823f0016132c25a844d01fa05d2011c2c5026204ec37e401d8006071c00c856f11be00ac0608a2700463bf400e4023845208fc373401d805a071c0c48003003215bc46f815b005603045e380170152289c14283870092034c01180df0eea013c25a859b008200e400e846f05a612346b080e711c100b600c81c70ade237c001802900560302014c019038e289c5e3801701520a14024818902b6000c1ef80230eea095c25a86db0cc6010400e81bf039e3842011c4830059005e0c483870032071c5e38a27009215bc069815b00063c1406e81f700520304017801701b23a8c018819b0046094402787bb0059008e0a887af004500c60fb8209082a078c2648249043225b2017c18901a6037400c81c7178e00a400180c102b621743c280090bbe16142cd84b51d723a2c2ed4029841206240698019038e020c7d28ecd082a21740154019803200a4015400f801e3a12014c0190062000c0e38029005e0f7c0c4402f81a6056c136826b002612d40a7802f044e089411683f11d0a0534234805f058a01ac15280e500a100be069815b04da09ac0a7879708263e940598189029a11a408083bc8053056c1368029040a09ac00984b507e603d4126858500c2168402c8f07029a00bc0268291006900a61f785810bae0184127401d99da11bc679401999ba000c02987610062071c00e86db03f600cc0e3815b04d609b406186cf0d0a3a940378079001a033420284b500aa065c00c81d5040100660ad84b5003200a423881cb19f901560ad81c704da09ac06186cf1d4a01e405985df0412034c751803705fa082c0e0401d8062000c019856100a6166c09b85a1038e0e2c3b080d302b607ec40c826b04da160401e824b0e5e3e6402a80ff003a1132029c00300a500c60ad80030182004c25a8031029a075c0e887e11b9d00c60ad80c1002612d40a6803103fe07242388e22806337c42388da08043056c0658962800708240e38189000600c402b80630042056c069807b0b120194039841504660254034803680e7062400181c70062015c031802100f602141d2838b01c20e840698387000e03ac782844d00e6102203dc15b0312018c1c481c7004200c402b8003007a0192031c1c7031200c402b8003045a104c25d83f100c616240b6824706fa0d8c135807b029e030c2ef822520561b3c33d82ed054a09e41de4063831200c40e3805700c501ee1b1826c80c705b40098e0680af161c1ec822d08260fbc2d082bc8063015c001803102b6018a032c1c704da1d3a031c1c704da0df202bc15b0062000c0e3826d0f9207ea018c0030312082403180650b0e1e1473285a1006208bc12787c9016602d402b83a3003e01ec1b181fa80f701ec26481c70d9e07ec111826b14aa14f202bc55f1f421f240e3805702b6205c1628b4302e62b92033c26b06a600da032c063016602d40018189038e021c032801f02b6053c00980d304060f941be8037044e0be43cb8066810f018c0b64085831a0eec2c8407384160e72031c1c70042000c0c483d9140900f610480310f0a357a001c1c7031200f4001403b841200ea01ec2090b0e0f642b1803100770fbc73287770459000e0c481c7007a01941ed803b00260ec429381b100fe000a01ec15b0002062410481c702da0e1c1c4838b144e2f1c3f789e111be0e5c19382150c5e404c73084150b820fac018858907420e9425a8ef705fe0ddc197826b0476165c3cd80c3049227141c8811d010a050c01e807300c6223a01ec03d00e6021c27d808f18ae0e14097408792a2197c4b4407386220d6c3b4876b1cf61f7c62b8b9300e502164f081c704d6030c11d84b5000e24d462b8e7b0ed200f4040c243022900f601f803c80ff088458a404f806216040d8403387c60782015c1890116056c00984b5009e00cc00180210055013e069815b002612d400389c7062224dc02790aa8067056c019814d08d60a540ba4033802612d2001c16d029e000c6c381d11afd000e0e3807f1c6200cc22b8e3b041a06441fc83fb0f1638e46938ed10eee074c2ad800280ff06dc0e88e0880f3056c3678fbb0d2e308203bc311048606ec4c540758a56429a038c22b00f100e606f80390d26331c6b580751aad01be03d88231d4901b6204839a80d701ac23781ec80d7343c2388d2e80b70c446b440558416102a029c18b033a338c0e48cd680a31d8c46e88a305962332023c31f0196135c34083430e8239e414687210be617b438a87d502ce1a3c30b81248087010c16d82cf11d1010e47982d311b900fe07280e9199100f66908cbb1a621064685403597ae3b2401a403784da1814135402f805e11bc2388dbc805f199c6db402d82ea12d2015c14d02e900a66d684711c49009e0ad84b4804b1d4c51f4017978e40e405981b48027053400980170906008601e806507b6023200bc02915a601940098017011a00dc01084cd1422053c0e6814d01a6056c235802b004a37346ce8d15030a016c07782b302561c2c38786910e72))) (q (q (ReplayFast.packedGroup 5 0x92006c007066a079a000c0011316084400c8007046e255c19881e68003003c000800d02862622006c4df18e625da000c00709fa0cdc1098989079e25141ba85eb0002051c53489750592255c07d84ab15b6003449b400183ee26241ac8b3f12ae0dcc3c084b503d20d74540801f002a1e7c000801d0efe24da00bc0110622008a008c15b04ce001c57e82090042004411e8b008023001c42589630e8239e45fc87210bda17cc38a87d5002e2bfc0be82450022051c00d816515c900a60078142802f001c3ce8609002d009619a8ded1cf61da403b4023800e3a4c4c3401f852e001a00ec01f0dfa025c0da4019801e091a00bcf43024900461098240801f056c00b83110022003c11584b5042e08a44c381b91315005e10b800f12c50046003800f045612d410b82291316258c0088989002e103c4ab4017842e003c4b1822913160cdc008898909be1dbc4a083cf128a12fc25e84af09721e6c0a38a6912ea05ec2114011842e003c109817d028e00445db824112e90046007821712c608a438a8018801f0044114800f016208ac25a821703ea324473d87691cf201dc0444011801e004410b8229016213bc049836c802308a4580400f845608a400784b5000e016c580400f800e08ac25a8343042e12bc25c800f004237b47a0872115fa0044572817b03fa090457f4011845612d410b80211e822bf4023801115fd003e00b820b001d00663b58076802f005c11584b5214a0d0c0658ded0ea63d0473d876915ee12bc25c8b63159a29045a28a73025201f40a34017845612d485283430d0613bc21f80cb1bda1d4c73c8bf90e421c9c2f9865d0e2a0fb400c8acd176e005a00cc7d50626135c37280af02ce18842304017967e051a007c22b096a003c00b852d1e7d005e11584b5002214fc02e8024802305f40a38bb7008a1c4a007c22b096a12e4188800f028e045c0be81b91685003e1a182d703ce08ac17280250ea6042a006c0010029002e4ab82371315000e00181c7000201d45024003800214ac0e380db071614e42998bc7144e002c135839711be08540088e6100063a2c123400b8002071c03a89e0800714ac104807f11be217410e8a27082a132470240018006071c00c818901a600041f080330076158c1fe85a1001e007403f8f3304ad00060c480190006071c2b78049144e2f1c00b80a9001600f400680c1010605541bb81c7178e289c00e80011d2200ac125858a803b056c0e3826b0055003600c81c7178e005c024802302b600642b781c7178e062400b800b007a16141ef800d006e076a006c00302b6062410480d3003215bc0008049038e2f1c1c380170016) (ReplayFast.packedGroup 3 0x4001898b12c6001411a897513120b4453489570792051a001c0ed04ce003c008815b00320054006802700e2004c0048ae50006136400389c700162edc00b8a17028e0294540804b212e0072003c0010e261c7473d87dd000e1f3c580821b15fd005e050800b1296058c0af8a1715fe051c081823501aa2c040448e78802b000405080191e822c0410d8aff01c6123457240118002056c008818f004d00460008005034a2b92007c6630003034c000400d8d0e1a1436740078e82001a005d033000d00060088017000e000407689410016170c3b58715187a00a44c4400b866e0cc40054001800200340038209047a)) (q (ReplayFast.packedGroup 1 0x144c484b501c612344ba40078006262c000815b0006001c32c865704a612d2003c00302b6258c0038003131621f403b4007866e000c4c5400582b6) (ReplayFast.packedGroup 0 0x1a6099c0ad80010006001c0c482350d4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26930 : (runProg 6 (evenMask 217) (s26930,get4 s26930 0) p26930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h40 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4215,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1088 93),Z5416,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7555 u123 123),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4711 u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1299 93),Z5603,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6580,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z455,(R Z4865 u72 72),Z455,Z455⟩,⟨(R u93 Z1493 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),(R Z6876 u123 123),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3393⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5304,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1735,Z5992,Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R Z7217 u83 83),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z4343,Z35,Z35⟩,⟨Z1134,Z5476,Z1134,Z1134⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6386,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2963,(R (R Z7596 u64 64) u83 83),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z239 65),(R Z4787 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1351,Z5656,Z1351,Z1351⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6680,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3208⟩,⟨⟨Z529,(R (R (R Z4898 u56 56) u72 72) u120 120),Z529,Z529⟩,⟨(R u93 Z1527 93),Z5787,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2495 49),(R (R Z6969 u83 83) u123 123),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3462⟩,⟨⟨Z922,Z5341,Z922,Z922⟩,⟨Z1799,(R Z6055 u24 24),Z1799,Z1799⟩,⟨Z2668,Z7314,Z2668,Z2668⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4512,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1165,(R (R Z5504 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u109 Z2110 109),(R Z6440 u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2988,(R (R Z7685 u24 24) u123 123),Z2988,Z2988⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4814 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R (R (R Z1408 u83 83) u92 92) u123 123),Z5695,(R (R (R Z1408 u83 83) u92 92) u123 123),(R (R (R Z1408 u83 83) u92 92) u123 123)⟩,⟨(R u109 Z2322 109),(R Z6735 u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3297⟩,⟨⟨Z550,(R (R Z5218 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1568 29),Z5846,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z7059,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3527⟩,⟨⟨Z959,Z5364,Z959,Z959⟩,⟨(R u44 Z1827 44),Z6132,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2719 113),Z7367,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4607 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,(R (R Z5568 u56 56) u120 120),Z1229,Z1229⟩,⟨(R Z2184 u108 108),(R Z6484 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3023,(R (R Z7848 u64 64) u123 123),Z3023,Z3023⟩⟩,⟨⟨(R Z352 u103 103),(R Z4842 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5732,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u109 Z2356 109),(R Z6808 u83 83),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3323⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5259,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u80 Z1648 80),Z5868,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2551 113),(R (R Z7116 u24 24) u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3594⟩,⟨⟨Z1031,Z5385,Z1031,Z1031⟩,⟨(R (R Z1865 u104 104) u108 108),Z6216,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2781 u120 120),(R Z7509 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4246,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5427 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1967,(R Z6350 u83 83),Z1967,Z1967⟩,⟨(R u49 Z2895 49),(R (R Z7568 u24 24) u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z183,Z4728,Z183,Z183⟩,⟨(R u28 Z1310 28),Z5610,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u44 Z2243 44),Z6588,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u14 Z478 14),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1497 93),Z5754,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R Z6905 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5308 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z6008,Z1750,Z1750⟩,⟨(R u113 Z2613 113),(R Z7235 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R (R Z5490 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u39 Z1996 39),(R (R Z6402 u24 24) u83 83),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2970,(R (R Z7622 u64 64) u83 83),Z2970,Z2970⟩⟩,⟨⟨(R u14 Z255 14),(R Z4793 u72 72),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1356 u92 92),Z5661,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2300 45),(R Z6696 u123 123),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z535 u12 12),(R Z4902 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1533 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z6977 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩,⟨⟨Z927,Z5347,Z927,Z927⟩,⟨(R Z1812 u103 103),Z6080,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2675 u120 120),(R Z7323 u83 83),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R (R Z5517 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u109 Z2122 109),(R (R Z6448 u64 64) u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,(R Z7739 u123 123),Z2992,Z2992⟩⟩,⟨⟨Z308,(R Z4825 u72 72),Z308,Z308⟩,⟨(R u28 Z1414 28),Z5701,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2326 109),(R Z6746 u123 123),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3306⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5234,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1583 93),Z5851,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z7085,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3536⟩,⟨⟨(R u28 Z991 28),Z5370,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u40 Z1831 40),Z6152,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2743,(R Z7395 u123 123),Z2743,Z2743⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5580,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2188 u108 108),(R (R Z6492 u24 24) u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u28 Z3061 28)⟩,⟨⟨(R u40 Z366 40),(R Z4846 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1474 29),Z5736,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),(R (R Z6817 u64 64) u83 83),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5267,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5956,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7165 u123 123),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩,⟨⟨(R Z1038 u83 83),Z5398,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6238,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2786 u120 120),Z7525,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4278,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1119 u24 24),Z5449,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1972 u104 104),Z6362,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2942 u123 123),(R (R (R Z7576 u24 24) u83 83) u123 123),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4775 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1322 28),(R (R Z5621 u56 56) u120 120),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u44 Z2248 44),Z6654,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R Z3182 u64 64)⟩,⟨⟨Z495,(R (R (R Z4885 u56 56) u72 72) u120 120),Z495,Z495⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5776,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u44 (R u40 Z2446 40) 44),(R Z6946 u83 83),(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,Z3430⟩,⟨⟨Z883,Z5318,Z883,Z883⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨(R Z2650 u56 56),(R Z7264 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4476,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1143,Z5494,Z1143,Z1143⟩,⟨(R u40 (R u39 Z2037 39) 40),(R Z6414 u83 83),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨Z2978,(R Z7646 u24 24),Z2978,Z2978⟩⟩,⟨⟨Z270,(R Z4800 u72 72),Z270,Z270⟩,⟨(R u28 Z1362 28),Z5669,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2314 109),(R (R Z6712 u64 64) u123 123),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u76 Z541 76),Z5197,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),(R (R Z5811 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z7025 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩,⟨⟨Z932,Z5354,Z932,Z932⟩,⟨(R Z1817 u103 103),Z6092,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2679 u120 120),(R Z7334 u24 24),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1194,(R (R Z5528 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u44 Z2140 44),(R Z6460 u24 24),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2996,(R Z7761 u123 123),Z2996,Z2996⟩⟩,⟨⟨(R u39 Z320 39),(R Z4829 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u28 Z1420 28),Z5711,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 Z2332 45),(R Z6793 u83 83),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3313⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5247,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1593 93),(R (R Z5858 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R (R Z7095 u24 24) u83 83),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3566⟩,⟨⟨(R u28 Z998 28),Z5375,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u44 (R u40 Z1835 40) 44),Z6180,(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,⟨(R Z2757 u56 56),(R Z7495 u83 83),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨Z147,Z4684,Z147,Z147⟩,⟨(R u29 Z1255 29),Z5587,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2198 44),Z6548,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u44 (R u28 Z3068 28) 44)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1485 93),Z5740,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z6826 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3352⟩,⟨⟨(R u80 Z758 80),Z5292,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5968,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z7182,Z2575,Z2575⟩,Z3619⟩,⟨⟨Z1042,Z5405,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R Z6246 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2803 39),Z7533,(R u39 Z2803 39),(R u39 Z2803 39)⟩,(R Z4015 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4298 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,Z5466,Z1127,Z1127⟩,⟨(R Z1976 u104 104),Z6378,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2953,(R Z7592 u83 83),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z226 65),(R Z4782 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5646,Z1341,Z1341⟩,⟨(R u44 Z2256 44),(R Z6668 u123 123),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3199⟩,⟨⟨Z505,(R (R (R Z4890 u56 56) u72 72) u120 120),Z505,Z505⟩,⟨(R u29 Z1507 29),(R (R Z5783 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),Z6956,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3455⟩,⟨⟨Z907,Z5335,Z907,Z907⟩,⟨Z1762,Z6036,Z1762,Z1762⟩,⟨(R Z2654 u56 56),(R Z7307 u83 83),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4498 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1147,Z5500,Z1147,Z1147⟩,⟨(R u40 Z2045 40),(R Z6430 u83 83),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2984,(R Z7673 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4809 u56 56) u72 72) u120 120),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1374,Z5688,Z1374,Z1374⟩,⟨(R u109 Z2318 109),Z6725,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3291⟩,⟨⟨(R u76 Z545 76),Z5205,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),Z5841,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z7051 u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3505⟩,⟨⟨Z953,(R (R Z5359 u56 56) u120 120),Z953,Z953⟩,⟨(R u44 (R u40 Z1823 40) 44),(R Z6118 u83 83),(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,⟨(R u49 Z2688 49),Z7356,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4576 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,Z5541,Z1198,Z1198⟩,⟨(R u44 Z2152 44),(R Z6476 u24 24),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3006,(R Z7835 u123 123),Z3006,Z3006⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4836 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u28 Z1428 28),Z5716,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6800,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3317⟩,⟨⟨(R u14 Z688 14),Z5255,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1606,(R (R Z5864 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z7105 u83 83) u123 123),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3586⟩,⟨⟨Z1005,Z5380,Z1005,Z1005⟩,⟨Z1847,(R Z6187 u24 24),Z1847,Z1847⟩,⟨Z2777,(R Z7502 u24 24),Z2777,Z2777⟩,Z3877⟩⟩,⟨⟨⟨Z164,(R (R Z4696 u56 56) u120 120),Z164,Z164⟩,⟨(R u93 Z1286 93),Z5595,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6560,Z2230,Z2230⟩,(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨(R u65 Z441 65),(R Z4859 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),Z5745,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6842,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3361⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5299 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1729,(R Z5980 u83 83),Z1729,Z1729⟩,⟨(R u49 Z2579 49),Z7206,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨(R u93 Z1076 93),(R (R Z5412 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1936 40),Z6258,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2828,(R Z7537 u123 123),Z2828,Z2828⟩,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4238 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1091,Z5417,Z1091,Z1091⟩,⟨Z1956,(R Z6286 u123 123),Z1956,Z1956⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7556 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4716 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1304,(R (R Z5604 u56 56) u120 120),Z1304,Z1304⟩,⟨(R (R Z2239 u108 108) u123 123),Z6582,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z459,(R Z4866 u72 72),Z459,Z459⟩,⟨(R u93 Z1494 93),Z5750,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R Z6889 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5305,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R Z7221 u83 83),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4407 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R (R Z5477 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u40 (R u39 Z1986 39) 40),Z6392,(R u40 (R u39 Z1986 39) 40),(R u40 (R u39 Z1986 39) 40)⟩,⟨Z2964,(R Z7599 u83 83),Z2964,Z2964⟩⟩,⟨⟨Z244,(R Z4788 u72 72),Z244,Z244⟩,⟨Z1353,Z5657,Z1353,Z1353⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6682 u123 123),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3209⟩,⟨⟨Z531,(R (R (R Z4899 u56 56) u72 72) u120 120),Z531,Z531⟩,⟨(R u93 Z1528 93),Z5797,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),(R (R Z6970 u64 64) u83 83),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3464⟩,⟨⟨Z923,Z5342,Z923,Z923⟩,⟨Z1800,(R Z6056 u24 24),Z1800,Z1800⟩,⟨Z2669,(R Z7318 u123 123),Z2669,Z2669⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4527,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R (R Z5505 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R (R Z6442 u83 83) u123 123),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,(R (R (R Z7687 u24 24) u64 64) u123 123),Z2989,Z2989⟩⟩,⟨⟨Z300,(R Z4819 u72 72),Z300,Z300⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z5698 u56 56) u120 120),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u109 Z2323 109),(R Z6736 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3300⟩,⟨⟨Z555,Z5230,Z555,Z555⟩,⟨(R u29 Z1569 29),(R (R Z5847 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2520 113),(R Z7066 u123 123),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3528⟩,⟨⟨Z960,Z5366,Z960,Z960⟩,⟨Z1828,Z6136,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z7369 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4608 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R (R Z5577 u56 56) u120 120),Z1232,Z1232⟩,⟨(R Z2185 u108 108),(R (R Z6486 u24 24) u123 123),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3052⟩,⟨⟨Z354,(R Z4843 u72 72),Z354,Z354⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5733,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u109 Z2357 109),(R Z6809 u83 83),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3324⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5264 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u80 Z1652 80),(R (R Z5869 u56 56) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2552 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩,⟨⟨Z1034,(R (R Z5386 u56 56) u120 120),Z1034,Z1034⟩,⟨(R (R Z1866 u104 104) u108 108),Z6224,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2782 u120 120),(R (R Z7510 u24 24) u123 123),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1116 u24 24),Z5432,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1968,(R Z6352 u83 83),Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z7569 u24 24) u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4730,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1315,Z5611,Z1315,Z1315⟩,⟨(R u44 Z2244 44),Z6592,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z483 u12 12),(R Z4873 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1499 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R Z6915 u123 123),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3424⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5309 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z6010,Z1751,Z1751⟩,⟨(R (R Z2626 u83 83) u123 123),Z7251,(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4455 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,Z5491,Z1139,Z1139⟩,⟨(R u40 (R u39 Z2032 39) 40),(R (R Z6404 u24 24) u83 83),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2973,(R (R Z7625 u83 83) u123 123),Z2973,Z2973⟩⟩,⟨⟨(R u14 Z261 14),(R Z4794 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1357 u92 92),Z5662,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2304 45),(R Z6700 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3245⟩,⟨⟨(R Z536 u12 12),(R Z4903 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1535 93),Z5808,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z6979 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨Z929,Z5349,Z929,Z929⟩,⟨(R Z1813 u103 103),Z6082,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2676 u120 120),(R Z7326 u83 83),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3797⟩⟩,⟨⟨⟨Z87,(R (R Z4537 u56 56) u120 120),Z87,Z87⟩,⟨Z1183,Z5521,Z1183,Z1183⟩,⟨(R u109 Z2128 109),(R Z6454 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2993,(R Z7740 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u39 Z309 39),(R Z4826 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u28 Z1415 28),(R (R Z5702 u56 56) u120 120),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2328 109),(R Z6752 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3309⟩,⟨⟨(R u76 Z593 76),Z5240,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1590 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z7086,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3538⟩,⟨⟨Z992,Z5371,Z992,Z992⟩,⟨(R u44 Z1832 44),(R Z6164 u123 123),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2752,(R (R Z7489 u24 24) u83 83),Z2752,Z2752⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4660 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5581 u56 56) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,(R u44 (R u28 Z3062 28) 44)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4848 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),Z5737,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z6819 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3337⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5273 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5960,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7168 u123 123),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩,⟨⟨(R (R Z1039 u83 83) u92 92),Z5400,(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z1871,Z6240,Z1871,Z1871⟩,⟨Z2787,Z7527,Z2787,Z2787⟩,(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4280,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1121 u24 24),(R (R Z5450 u56 56) u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1973 u104 104),Z6364,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2946,(R (R (R Z7577 u24 24) u64 64) u83 83),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z200 1),(R Z4777 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1323 28),(R (R Z5634 u56 56) u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u44 Z2250 44),Z6656,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3183⟩,⟨⟨(R u76 Z499 76),(R Z4886 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1504 29),Z5777,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2471 80),(R Z6947 u24 24),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3451⟩,⟨⟨Z894,Z5322,Z894,Z894⟩,⟨Z1759,(R Z6022 u123 123),Z1759,Z1759⟩,⟨(R Z2651 u56 56),Z7278,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1144,(R (R Z5495 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u40 (R u39 Z2039 39) 40),(R Z6416 u83 83),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨Z2979,(R Z7654 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z283,(R Z4803 u72 72),Z283,Z283⟩,⟨(R u28 Z1368 28),Z5671,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2315 109),Z6717,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3260 u123 123)⟩,⟨⟨(R u76 Z542 76),Z5202,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z7029 u123 123),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩,⟨⟨Z933,Z5356,Z933,Z933⟩,⟨Z1818,(R Z6096 u123 123),Z1818,Z1818⟩,⟨(R Z2680 u120 120),(R (R Z7341 u24 24) u123 123),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4553,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u83 83),Z5531,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u44 Z2149 44),(R Z6470 u24 24),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2997,(R Z7786 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z340,(R Z4831 u72 72),Z340,Z340⟩,⟨(R u28 Z1422 28),Z5712,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6794 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5252,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z7097 u83 83),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3581⟩,⟨⟨Z999,Z5376,Z999,Z999⟩,⟨(R u44 (R u40 Z1836 40) 44),(R Z6182 u83 83),(R u44 (R u40 Z1836 40) 44),(R u44 (R u40 Z1836 40) 44)⟩,⟨Z2768,(R Z7498 u83 83),Z2768,Z2768⟩,Z3873⟩⟩,⟨⟨⟨Z160,(R (R Z4693 u56 56) u120 120),Z160,Z160⟩,⟨(R u29 Z1266 29),Z5591,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2199 44),Z6550,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u44 (R u28 Z3072 28) 44)⟩,⟨⟨(R u1 Z415 1),(R Z4856 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1486 93),Z5742,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6827 u24 24) u123 123),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3355⟩,⟨⟨(R u80 Z759 80),Z5293,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7202 u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩,⟨⟨(R u29 Z1044 29),Z5407,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z6248 u24 24),Z1924,Z1924⟩,⟨(R u39 Z2804 39),Z7534,(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4300 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R (R Z5469 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u40 (R u39 Z1980 39) 40),Z6380,(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨Z2958,(R Z7593 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z227 65),(R Z4783 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R (R Z5647 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u44 Z2259 44),(R Z6672 u64 64),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3205⟩,⟨⟨(R Z510 u78 78),(R Z4891 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5784 u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2492 49),(R Z6957 u123 123),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3456⟩,⟨⟨Z908,(R (R Z5336 u56 56) u120 120),Z908,Z908⟩,⟨Z1763,(R Z6050 u83 83),Z1763,Z1763⟩,⟨Z2662,(R Z7308 u24 24),Z2662,Z2662⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4499 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5501,Z1148,Z1148⟩,⟨(R u40 Z2048 40),(R Z6432 u83 83),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2985,(R (R Z7676 u24 24) u123 123),Z2985,Z2985⟩⟩,⟨⟨(R Z296 u72 72),(R Z4810 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1376,(R (R Z5689 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u109 Z2319 109),(R Z6729 u123 123),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3293⟩,⟨⟨(R u76 Z546 76),Z5206,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),Z5842,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z7054,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3506⟩,⟨⟨Z954,Z5360,Z954,Z954⟩,⟨(R u40 Z1824 40),(R Z6120 u83 83),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2708 113),Z7357,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4588,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u83 83),(R (R Z5547 u56 56) u120 120),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2156,(R Z6478 u24 24),Z2156,Z2156⟩,⟨Z3009,(R Z7840 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4837 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u28 Z1431 28),Z5720,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2337 45),Z6803,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3318⟩,⟨⟨(R u14 Z689 14),Z5256,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5865 u56 56) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7106 u64 64) u83 83),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3587⟩,⟨⟨(R u28 Z1009 28),Z5381,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1848,Z6196,Z1848,Z1848⟩,⟨Z2778,(R Z7503 u24 24),Z2778,Z2778⟩,Z3878⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4700,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1287 93),Z5596,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,(R Z6564 u123 123),Z2233,Z2233⟩,(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨(R u65 Z446 65),(R Z4861 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),Z5746,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6850,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3373⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5300,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1730,(R Z5982 u24 24),Z1730,Z1730⟩,⟨(R u49 Z2586 49),Z7209,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3637⟩,⟨⟨(R u93 Z1077 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1937 40),Z6260,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2831,(R Z7538 u64 64),Z2831,Z2831⟩,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4239 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z5424,Z1095,Z1095⟩,⟨Z1957,(R Z6288 u123 123),Z1957,Z1957⟩,⟨(R Z2839 u103 103),(R Z7559 u123 123),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4719 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1307,Z5605,Z1307,Z1307⟩,⟨(R (R Z2240 u108 108) u123 123),Z6584,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u14 Z466 14),(R Z4867 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1495 93),Z5751,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z6899 u123 123),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5306,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z5996,Z1737,Z1737⟩,⟨(R u113 Z2602 113),(R Z7222 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,Z5478,Z1136,Z1136⟩,⟨(R u40 (R u39 Z1987 39) 40),(R Z6396 u123 123),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2965,(R (R Z7603 u83 83) u123 123),Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4790 u72 72),Z247,Z247⟩,⟨(R Z1354 u92 92),Z5658,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6683 u123 123),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3211⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4900 u56 56) u72 72) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1530 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R Z6972 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨Z924,Z5345,Z924,Z924⟩,⟨Z1801,Z6064,Z1801,Z1801⟩,⟨Z2670,(R (R Z7320 u24 24) u83 83),Z2670,Z2670⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4533,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1169 u24 24),Z5506,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2116 109),(R (R Z6444 u83 83) u123 123),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2990,Z7735,Z2990,Z2990⟩⟩,⟨⟨Z302,(R (R (R Z4822 u56 56) u72 72) u120 120),Z302,Z302⟩,⟨(R (R (R Z1410 u83 83) u92 92) u123 123),Z5699,(R (R (R Z1410 u83 83) u92 92) u123 123),(R (R (R Z1410 u83 83) u92 92) u123 123)⟩,⟨(R u109 Z2324 109),Z6742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3302⟩,⟨⟨Z557,(R (R Z5231 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1580 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R Z7082 u83 83),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3531⟩,⟨⟨Z962,Z5368,Z962,Z962⟩,⟨(R u44 (R u40 Z1829 40) 44),Z6148,(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,⟨Z2731,Z7383,Z2731,Z2731⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4650,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1238,Z5578,Z1238,Z1238⟩,⟨(R Z2186 u108 108),(R (R Z6488 u24 24) u123 123),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u28 Z3056 28)⟩,⟨⟨(R u40 Z357 40),(R Z4844 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1470 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),(R Z6812 u83 83),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3325⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5265,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1654 u92 92),(R (R Z5870 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2553 113),Z7139,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3596⟩,⟨⟨(R (R Z1036 u83 83) u92 92),Z5387,(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨(R Z1867 u104 104),(R Z6228 u123 123),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2783 u120 120),(R (R Z7511 u24 24) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1117 u24 24),Z5434,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1969,(R Z6354 u24 24),Z1969,Z1969⟩,⟨(R u113 Z2928 113),(R (R Z7572 u24 24) u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4771 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1317,(R (R Z5613 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u44 Z2245 44),(R Z6596 u123 123),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3158⟩,⟨⟨(R u76 Z488 76),(R Z4874 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1501 29),Z5771,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6923,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5311,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z6012,Z1752,Z1752⟩,⟨Z2628,Z7252,Z2628,Z2628⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4456 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5492,Z1140,Z1140⟩,⟨(R u40 (R u39 Z2034 39) 40),(R Z6410 u83 83),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2975,(R (R (R Z7632 u64 64) u83 83) u123 123),Z2975,Z2975⟩⟩,⟨⟨(R u14 Z262 14),(R (R (R Z4795 u56 56) u72 72) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1359 u92 92),Z5665,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6704 u123 123),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3246⟩,⟨⟨(R Z537 u12 12),Z5194,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1552 u78 78),Z5809,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2509 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩,⟨⟨Z930,Z5352,Z930,Z930⟩,⟨(R Z1814 u103 103),Z6084,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2677 u120 120),(R (R Z7330 u83 83) u123 123),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4538 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,Z5526,Z1184,Z1184⟩,⟨Z2133,(R Z6456 u24 24),Z2133,Z2133⟩,⟨Z2994,Z7756,Z2994,Z2994⟩⟩,⟨⟨(R u39 Z310 39),(R Z4827 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u28 Z1417 28),(R (R Z5703 u56 56) u120 120),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2329,(R Z6766 u83 83),Z2329,Z2329⟩,(R Z3311 u120 120)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5242,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1591 93),Z5856,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z7089,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540⟩,⟨⟨Z993,Z5372,Z993,Z993⟩,⟨(R u44 Z1833 44),Z6172,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2754,(R Z7491 u83 83),Z2754,Z2754⟩,Z3861⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4676,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5582 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2196 44),Z6536,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u44 Z3066 44)⟩,⟨⟨Z406,(R Z4849 u72 72),Z406,Z406⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5738,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2381 u78 78),(R Z6820 u24 24),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3339⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5280,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5962,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7170 u123 123),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3617⟩,⟨⟨(R (R Z1040 u83 83) u92 92),Z5401,(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6242 u83 83),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2801 39),(R Z7529 u123 123),(R u39 Z2801 39),(R u39 Z2801 39)⟩,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4288,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,Z5459,Z1122,Z1122⟩,⟨(R Z1974 u104 104),Z6366,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2947,(R Z7588 u83 83),Z2947,Z2947⟩⟩,⟨⟨(R Z218 u13 13),(R (R (R Z4780 u56 56) u72 72) u120 120),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1327,(R (R Z5643 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u44 Z2253 44),Z6660,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3195⟩,⟨⟨(R u76 Z500 76),(R Z4887 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1505 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2477 80),Z6949,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3452⟩,⟨⟨Z904,Z5325,Z904,Z904⟩,⟨Z1760,(R Z6024 u123 123),Z1760,Z1760⟩,⟨Z2652,(R Z7281 u123 123),Z2652,Z2652⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1145,Z5498,Z1145,Z1145⟩,⟨(R u40 Z2041 40),(R Z6426 u83 83),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2982,(R (R Z7658 u24 24) u123 123),Z2982,Z2982⟩⟩,⟨⟨Z292,(R Z4804 u72 72),Z292,Z292⟩,⟨(R u28 Z1369 28),Z5675,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2316 109),(R Z6718 u83 83),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨(R u76 Z543 76),Z5203,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1556 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z7039,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3500⟩,⟨⟨Z934,Z5357,Z934,Z934⟩,⟨(R u44 Z1820 44),(R Z6100 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2681,(R (R Z7342 u24 24) u64 64),Z2681,Z2681⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4561,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u83 83),Z5537,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u44 Z2150 44),(R Z6472 u24 24),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2998,(R Z7789 u123 123),Z2998,Z2998⟩⟩,⟨⟨Z343,(R (R (R Z4834 u56 56) u72 72) u120 120),Z343,Z343⟩,⟨(R u28 Z1424 28),(R (R Z5713 u56 56) u120 120),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2334 45),Z6796,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5253,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),Z5861,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z7101 u83 83),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3582⟩,⟨⟨(R u28 Z1003 28),(R (R Z5378 u56 56) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u40 Z1837 40),(R Z6184 u83 83),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2769,(R (R Z7499 u83 83) u123 123),Z2769,Z2769⟩,Z3874⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4694 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1267 29),Z5592,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2205,Z6552,Z2205,Z2205⟩,Z3089⟩,⟨⟨(R u65 Z434 65),(R Z4857 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R (R Z6828 u24 24) u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3357⟩,⟨⟨Z767,(R (R Z5294 u56 56) u120 120),Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5976,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7203 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3632⟩,⟨⟨Z1065,(R (R Z5408 u56 56) u120 120),Z1065,Z1065⟩,⟨(R u40 Z1928 40),Z6254,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2805,Z7535,Z2805,Z2805⟩,(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4334,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,Z5470,Z1132,Z1132⟩,⟨(R u40 (R u39 Z1982 39) 40),Z6382,(R u40 (R u39 Z1982 39) 40),(R u40 (R u39 Z1982 39) 40)⟩,⟨Z2959,(R Z7594 u83 83),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z232 65),(R Z4784 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z5648 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u44 Z2263 44),Z6674,(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3206⟩,⟨⟨Z512,(R (R (R Z4894 u56 56) u72 72) u120 120),Z512,Z512⟩,⟨(R u29 Z1509 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),(R (R Z6959 u24 24) u83 83),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3458⟩,⟨⟨Z920,Z5337,Z920,Z920⟩,⟨Z1765,(R Z6052 u83 83),Z1765,Z1765⟩,⟨Z2663,Z7310,Z2663,Z2663⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4500 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z5502,Z1160,Z1160⟩,⟨Z2083,(R Z6434 u83 83),Z2083,Z2083⟩,⟨Z2986,(R (R Z7680 u24 24) u123 123),Z2986,Z2986⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4811 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1380,Z5690,Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R Z6730 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3294⟩,⟨⟨(R u76 Z547 76),Z5207,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1566 29),(R (R Z5843 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z7055 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3524⟩,⟨⟨Z957,Z5361,Z957,Z957⟩,⟨(R u40 Z1825 40),(R Z6122 u24 24),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2713 113),(R Z7360 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4593,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1200 u83 83),Z5554,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2182,(R Z6480 u24 24),Z2182,Z2182⟩,⟨Z3011,(R Z7844 u123 123),Z3011,Z3011⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4838 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u28 (R Z1434 u12 12) 28),(R (R Z5721 u56 56) u120 120),(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6805 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3319⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5257,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1640 80),Z5866,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2549 113),(R Z7109 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3589⟩,⟨⟨Z1027,Z5383,Z1027,Z1027⟩,⟨Z1854,Z6200,Z1854,Z1854⟩,⟨Z2779,(R Z7506 u24 24),Z2779,Z2779⟩,Z3879⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4702,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1292 93),Z5597,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6568 u64 64),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4862 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6854 u123 123),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3375⟩,⟨⟨(R u80 Z813 80),Z5301,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1733,(R Z5984 u24 24),Z1733,Z1733⟩,⟨(R u49 Z2588 49),(R Z7213 u123 123),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3639⟩,⟨⟨(R u93 Z1082 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1939 40),Z6272,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7552,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R (R Z4036 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4240 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z5426,Z1105,Z1105⟩,⟨Z1960,(R Z6292 u64 64),Z1960,Z1960⟩,⟨Z2893,(R Z7562 u123 123),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4720 u56 56) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u28 Z1309 28),Z5606,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2241 u123 123),Z6586,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u14 Z476 14),(R Z4869 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1496 93),Z5752,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R Z6904 u83 83),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5307 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,Z6006,Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R Z7232 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4430,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z5489,Z1137,Z1137⟩,⟨(R u39 Z1993 39),(R Z6400 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2967,(R (R Z7604 u64 64) u83 83),Z2967,Z2967⟩⟩,⟨⟨(R u14 Z249 14),(R Z4792 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1355 u92 92),Z5660,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2297 45),(R Z6684 u123 123),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z534 u12 12),(R Z4901 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z6976 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩,⟨⟨Z926,Z5346,Z926,Z926⟩,⟨Z1811,Z6068,Z1811,Z1811⟩,⟨Z2674,(R Z7322 u83 83),Z2674,Z2674⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4535,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),Z5516,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z6446 u64 64) u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2991,Z7738,Z2991,Z2991⟩⟩,⟨⟨Z305,(R Z4823 u72 72),Z305,Z305⟩,⟨(R (R (R Z1411 u83 83) u92 92) u123 123),Z5700,(R (R (R Z1411 u83 83) u92 92) u123 123),(R (R (R Z1411 u83 83) u92 92) u123 123)⟩,⟨(R u109 Z2325 109),Z6744,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3303⟩,⟨⟨Z564,Z5232,Z564,Z564⟩,⟨(R u93 Z1581 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z7083 u24 24),Z2522,Z2522⟩,Z3533⟩,⟨⟨Z989,(R (R Z5369 u56 56) u120 120),Z989,Z989⟩,⟨(R u40 Z1830 40),Z6150,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2734,(R Z7390 u123 123),Z2734,Z2734⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5579,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2187,(R (R Z6490 u24 24) u64 64),Z2187,Z2187⟩,(R u44 Z3060 44)⟩,⟨⟨(R u40 Z360 40),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1472 29),Z5735,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2360 109),(R Z6815 u83 83),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩,⟨⟨Z724,Z5266,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5935,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7143 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩,⟨⟨(R (R Z1037 u83 83) u92 92),Z5389,(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6232 u64 64),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2785,Z7522,Z2785,Z2785⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4276,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1118 u24 24),Z5441,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1971 u104 104),(R Z6356 u24 24),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7575 u24 24) u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z194,(R Z4773 u72 72),Z194,Z194⟩,⟨(R u28 Z1321 28),Z5620,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u44 Z2247 44),(R Z6600 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z489 76),(R Z4875 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1502 29),Z5772,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z6930 u123 123),Z2435,Z2435⟩,Z3428⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5312,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z6016,Z1755,Z1755⟩,⟨(R Z2649 u56 56),(R Z7256 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4474,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,Z5493,Z1142,Z1142⟩,⟨(R u40 (R u39 Z2035 39) 40),(R Z6412 u83 83),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨Z2976,(R Z7643 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u14 Z267 14),(R Z4796 u72 72),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z6708 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u76 Z539 76),Z5196,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1553,Z5810,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z7007 u123 123),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩,⟨⟨Z931,Z5353,Z931,Z931⟩,⟨Z1815,Z6088,Z1815,Z1815⟩,⟨Z2678,(R (R Z7331 u64 64) u83 83),Z2678,Z2678⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4539 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,Z5527,Z1190,Z1190⟩,⟨Z2136,(R Z6458 u24 24),Z2136,Z2136⟩,⟨Z2995,(R Z7757 u123 123),Z2995,Z2995⟩⟩,⟨⟨(R u39 Z315 39),(R Z4828 u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u28 Z1418 28),(R (R Z5704 u56 56) u120 120),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2330 45),Z6770,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5243 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5857 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z7093 u123 123),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3542⟩,⟨⟨(R u28 Z997 28),Z5373,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1834,Z6178,Z1834,Z1834⟩,⟨(R Z2755 u56 56),(R Z7492 u83 83),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R (R Z4680 u56 56) u120 120),Z141,Z141⟩,⟨Z1254,(R (R Z5583 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u44 Z2197 44),Z6546,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u1 Z408 1),(R Z4852 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6823 u24 24),Z2382,Z2382⟩,Z3351⟩,⟨⟨(R u80 Z755 80),(R (R Z5281 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5964,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z7178,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3618⟩,⟨⟨(R Z1041 u92 92),(R (R Z5404 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1905 109),(R Z6244 u83 83),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2802,(R Z7530 u64 64),Z2802,Z2802⟩,(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4292,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,(R (R Z5460 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1975,Z6368,Z1975,Z1975⟩,⟨Z2952,(R Z7591 u83 83),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z221 65),(R Z4781 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1332,Z5645,Z1332,Z1332⟩,⟨(R u44 Z2254 44),Z6664,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3197⟩,⟨⟨(R u76 Z501 76),(R Z4888 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5782,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6950,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3454⟩,⟨⟨Z906,Z5329,Z906,Z906⟩,⟨Z1761,(R Z6028 u64 64),Z1761,Z1761⟩,⟨(R Z2653 u56 56),(R Z7285 u123 123),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4496,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,(R (R Z5499 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u40 Z2043 40),(R Z6428 u83 83),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2983,(R (R Z7659 u24 24) u64 64),Z2983,Z2983⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4806 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u28 Z1370 28),(R (R Z5676 u56 56) u120 120),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2317 109),(R Z6719 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u76 Z544 76),(R (R Z5204 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1557 29),(R (R Z5839 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z7041 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3503⟩,⟨⟨Z941,Z5358,Z941,Z941⟩,⟨Z1822,Z6114,Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z7353,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4568,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u83 83),(R (R Z5538 u56 56) u120 120),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u44 Z2151 44),(R Z6474 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3005,(R Z7794 u123 123),Z3005,Z3005⟩⟩,⟨⟨(R Z347 u72 72),(R Z4835 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u28 Z1426 28),Z5714,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2335 45),Z6797,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5254 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1604,(R (R Z5863 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z7103 u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3585⟩,⟨⟨(R u28 Z1004 28),Z5379,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u44 Z1838 44),(R Z6186 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2770,(R (R Z7500 u64 64) u83 83),Z2770,Z2770⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4695 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),Z5593,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6556,Z2209,Z2209⟩,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨(R u65 Z440 65),(R Z4858 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z5744,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z6839,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3359⟩,⟨⟨Z776,Z5295,Z776,Z776⟩,⟨Z1712,(R Z5978 u83 83),Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z7205,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩,⟨⟨(R u93 Z1070 93),Z5409,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1934,Z6256,Z1934,Z1934⟩,⟨(R u39 Z2807 39),Z7536,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R (R Z4033 u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4336,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,Z5474,Z1133,Z1133⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6384,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2962,(R (R Z7595 u83 83) u123 123),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z233 65),(R Z4786 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,(R (R Z5649 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6676,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3207⟩,⟨⟨Z524,(R Z4895 u72 72),Z524,Z524⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5786,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2494 49),(R Z6961 u83 83),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3460⟩,⟨⟨Z921,Z5340,Z921,Z921⟩,⟨Z1789,(R Z6054 u24 24),Z1789,Z1789⟩,⟨Z2664,Z7311,Z2664,Z2664⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4504,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,(R (R Z5503 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u45 Z2084 45),(R Z6436 u83 83),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2987,(R (R Z7684 u24 24) u64 64),Z2987,Z2987⟩⟩,⟨⟨(R Z298 u78 78),(R Z4812 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1407 u83 83) u92 92),(R (R Z5694 u56 56) u120 120),(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u109 Z2321 109),Z6734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3296⟩,⟨⟨(R u76 Z548 76),Z5217,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),Z5845,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z7056 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3525⟩,⟨⟨Z958,Z5362,Z958,Z958⟩,⟨(R u44 Z1826 44),(R Z6124 u24 24),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2714 113),(R Z7361 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1228,(R (R Z5555 u56 56) u120 120),Z1228,Z1228⟩,⟨(R Z2183 u108 108),(R Z6482 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,(R Z7846 u123 123),Z3018,Z3018⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4839 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5722,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6806 u24 24) u83 83),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3320⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5258,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u80 Z1642 80),Z5867,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2550 113),(R Z7115 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3591⟩,⟨⟨Z1028,Z5384,Z1028,Z1028⟩,⟨Z1860,Z6212,Z1860,Z1860⟩,⟨Z2780,(R Z7507 u24 24),Z2780,Z2780⟩,Z3880⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4704,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1293 93),Z5601,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),Z6578,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6873 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3392⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5303 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1734,Z5990,Z1734,Z1734⟩,⟨(R u49 Z2589 49),(R (R Z7215 u24 24) u83 83),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3641⟩,⟨⟨(R u93 Z1083 93),Z5415,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1940 40),Z6274,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7553,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4043 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26930 ok26930)
