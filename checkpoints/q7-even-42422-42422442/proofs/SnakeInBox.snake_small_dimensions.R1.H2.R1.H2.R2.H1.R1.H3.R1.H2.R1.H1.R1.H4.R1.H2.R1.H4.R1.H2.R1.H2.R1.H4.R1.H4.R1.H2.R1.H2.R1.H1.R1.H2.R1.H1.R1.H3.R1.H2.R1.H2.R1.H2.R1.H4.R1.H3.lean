import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s19930 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 138552693751872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 107761266884616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 1153029269094957112) (lf 16309182611) (lf 16309182611)) (lf 3440961)) (node (node (lf 1006739467) (lf 698140415144149006) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 1153049057083326472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990891) (lf 9076897090125446414440) (lf 1990891) (lf 1990891)) (lf 810743601377476654)) (node (node (lf 3556941829) (lf 891802896575283236) (lf 3556941829) (lf 3556941829)) (node (lf 4362575925) (lf 127554355527716) (lf 4362575925) (lf 4362575925)) (lf 139104127393965) (lf 6715389541134645952528)) (node (node (lf 1026915284114751620) (lf 1130522266879852612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839069255) (lf 891802890870849572) (lf 5839069255) (lf 5839069255)) (lf 1693418338862694456) (lf 1135006073687015468))) (node (node (node (lf 1089541) (lf 16913268940) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 1153011673687425032) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 891820483728162884) (lf 135804250415303) (lf 135804250415303)) (lf 3162467)) (node (node (lf 918813498284261508) (lf 137998239399950) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101717107957927) (lf 8781388846397831544844) (lf 101717107957927) (lf 101717107957927)) (lf 16443613413) (lf 963870386754863158)) (node (node (lf 10671546503) (lf 137999850012710) (lf 10671546503) (lf 10671546503)) (node (lf 532543) (lf 15838576688) (lf 532543) (lf 532543)) (lf 17181819112) (lf 7896026197850478526480)) (node (node (lf 2617548809) (lf 1130534361642156102) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 8707836070477622345764) (lf 44535120453641) (lf 44535120453641)) (lf 17249050817) (lf 138553498894380))) (node (node (node (lf 11074183301) (lf 1130511267736879112) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 7305739390291907379208) (lf 4362477613) (lf 4362477613)) (node (lf 123709622493385) (lf 9076843027138708570180) (lf 123709622493385) (lf 123709622493385)) (lf 3416479)) (node (node (lf 96217938911367) (lf 891797948437413910) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543159) (lf 101164599672846) (lf 4362543159) (lf 4362543159)) (lf 15638257863) (lf 963880277192015939)) (node (node (lf 118759605059732) (lf 10402529328) (lf 118759605059732) (lf 118759605059732)) (node (lf 11806208975238779568176) (lf 17181474884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104664461493) (lf 6420241643651337650206)) (node (node (lf 7046832137) (lf 1130534362850115672) (lf 7046832137) (lf 7046832137)) (node (lf 128107668906183) (lf 882796791798988838) (lf 128107668906183) (lf 128107668906183)) (lf 3277077) (lf 1008906384169156660))) (node (node (node (lf 11208351879) (lf 698139315498287116) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 9076689871766028861448) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038111) (lf 1044953867785797712) (lf 14967038111) (lf 14967038111)) (lf 864777994370547742)) (node (node (lf 10035244958226898321416) (lf 14496784472) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1564861) (lf 108861718052886) (lf 1564861) (lf 1564861)) (lf 7315742763) (lf 123159664312387)) (node (node (lf 999903581552459918) (lf 891813891691561016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 130856380121176) (lf 1663171) (lf 1663171)) (lf 135805928259766) (lf 1135012669817356318)) (node (node (lf 1417261) (lf 140754334629998) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 972886377069330480) (lf 130305886822541) (lf 130305886822541)) (lf 3359023) (lf 116561924243510)))) (node (node (node (node (lf 1335429) (lf 116561924390984) (lf 1335429) (lf 1335429)) (node (lf 26941189349415) (lf 127552476479496) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 1153030368606601272) (lf 134704470204565) (lf 134704470204565)) (lf 3178821)) (node (node (lf 13624270987) (lf 738675560569667598) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 90169349013516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8929278100447367282850) (lf 112161864310830)) (node (node (lf 12147925125) (lf 1062939682415673380) (lf 12147925125) (lf 12147925125)) (node (lf 499765) (lf 11140464678) (lf 499765) (lf 499765)) (lf 7449927727) (lf 7895981161854204739600)) (node (node (lf 3691372583) (lf 1071964473856475204) (lf 3691372583) (lf 3691372583)) (node (lf 1035945575462789314) (lf 1107975676205858852) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2056427) (lf 954868685662060588))) (node (node (node (lf 4630585349) (lf 698134917183275016) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 747672310303211528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 1153030369411907652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178861)) (node (node (lf 1171471) (lf 1130531059349127182) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 828739301008605196) (lf 135801968320663) (lf 135801968320663)) (lf 16443547813) (lf 112163072270400)) (node (node (lf 14429905047) (lf 1062940781927301158) (lf 14429905047) (lf 14429905047)) (node (lf 4228243487) (lf 107764488110136) (lf 4228243487) (lf 4228243487)) (lf 16577896691) (lf 1008911879311458320)) (node (node (lf 7046832167) (lf 138003205521488) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852101) (lf 1153049058962374692) (lf 48933703852101) (lf 48933703852101)) (lf 3187075) (lf 1008906383766503470))) (node (node (node (lf 1543577607) (lf 137997836746760) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 7305793433487435923464) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1071965570347958342) (lf 1827027) (lf 1827027)) (lf 3441023)) (node (node (lf 783713206245908614) (lf 11007123492) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 466997) (lf 130851414065166) (lf 466997) (lf 466997)) (lf 16040911015) (lf 117661435084867)) (node (node (lf 1302683) (lf 138004279394352) (lf 1302683) (lf 1302683)) (node (lf 1441187618913452080) (lf 129755660517446) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1135041812513980596) (lf 1008900885134540830)) (node (node (lf 10920940896786848186376) (lf 1130533264412213352) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 119310502109321) (lf 1153049059096592422) (lf 119310502109321) (lf 119310502109321)) (lf 3391773) (lf 963882482523619380))) (node (node (node (lf 13356032135) (lf 1130494775330652172) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 1062924286098538504) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 140752589668568) (lf 1062977062656868432) (lf 140752589668568) (lf 140752589668568)) (lf 138549405138974)) (node (node (lf 79724123619464) (lf 15973179502) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056381) (lf 6789149499130388987926) (lf 2056381) (lf 2056381)) (lf 1941613) (lf 16913268771)) (node (node (lf 417827) (lf 1130522266074546232) (lf 417827) (lf 417827)) (node (lf 11953940559313576148996) (lf 17181769832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986913385) (lf 963886879093735454)) (node (node (lf 59926403915789) (lf 6124949611188743929864) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 118753162035248) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3391797) (lf 123159530881078)))) (node (node (node (node (lf 1335431) (lf 138552693817416) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 17180983304) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098995421161226388) (lf 140749837041720) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293509)) (node (node (lf 9887652990688889487364) (lf 137998239137806) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 30239992635415) (lf 9395896332) (lf 30239992635415) (lf 30239992635415)) (lf 7315693637) (lf 138550143377454)) (node (node (lf 954862087049461892) (lf 91269867372582) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980123837) (lf 130853024677926) (lf 16980123837) (lf 16980123837)) (lf 131407344877742) (lf 7379481334988652527632)) (node (node (lf 127005875364007) (lf 140754334285892) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 9076626836764408348708) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1153060609606975676) (lf 116561924161580))) (node (node (node (lf 4630814725) (lf 738675560167014408) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 828737101985349640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1071964470836330564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3285391)) (node (node (lf 3154255887) (lf 1130537656418992142) (lf 3154255887) (lf 3154255887)) (node (lf 9076626847213796245654) (lf 1107962482066325516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7986864231) (lf 123158188548160)) (node (node (lf 12416376969) (lf 1130538757541249062) (lf 12416376969) (lf 12416376969)) (node (lf 12953575599) (lf 127555697705016) (lf 12953575599) (lf 12953575599)) (lf 16309182643) (lf 963882480107700240)) (node (node (lf 3825606693) (lf 138004682096720) (lf 3825606693) (lf 3825606693)) (node (lf 48933166948361) (lf 882796790993518630) (lf 48933166948361) (lf 48933166948361)) (lf 3514795) (lf 1008916279371300910))) (node (node (node (lf 2617434119) (lf 1130533257969762312) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 8707745983091911983112) (lf 12282405043) (lf 12282405043)) (node (lf 1728715) (lf 8560262136579375169606) (lf 1728715) (lf 1728715)) (lf 774708755769425936)) (node (node (lf 44531361898509) (lf 2056240) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526455) (lf 9076870019049658892302) (lf 12953526455) (lf 12953526455)) (lf 9076870068535266164902) (lf 15034056899)) (node (node (lf 1302559) (lf 138004682096688) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 17181491270) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 2023543) (lf 1008901984646184990)) (node (node (lf 7181017131) (lf 1130537662458789992) (lf 7181017131) (lf 7181017131)) (node (lf 972888033719779464) (lf 1107986671322202160) (lf 972888033719779464) (lf 972888033719779464)) (lf 3490079) (lf 1008923976355463220))) (node (node (node (lf 9740205138888510980100) (lf 882790748511567884) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702591025331) (lf 140746615816200) (lf 134702591025331) (lf 134702591025331)) (node (lf 1892581) (lf 140753058463824) (lf 1892581) (lf 1892581)) (lf 810742501865848876)) (node (node (lf 1543675923) (lf 16846340214) (lf 1543675923) (lf 1543675923)) (node (lf 2056383) (lf 891795194960723990) (lf 2056383) (lf 2056383)) (lf 15906726061) (lf 6346391609265000529936)) (node (node (lf 1466531) (lf 1130534360702631992) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 135256305746036) (lf 125908377247941) (lf 125908377247941)) (lf 7986815033) (lf 1135024764445442078)) (node (node (lf 90673421238059478307602444) (lf 8707502788712033533960) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747471) (lf 1062968266563715120) (lf 7449747471) (lf 7449747471)) (lf 3424567) (lf 954873085050814528)))) (node (node (node (node (lf 1597579) (lf 15034122444) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 7305649318299359805448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 9003056044246666379320) (lf 48934106488855) (lf 48934106488855)) (lf 3424599)) (node (node (lf 112709673787525) (lf 1130511268139532302) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730989123407855654) (lf 738667307924226060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906709733) (lf 963869287243235380)) (node (node (lf 10256777044238822162438) (lf 1130511269750145062) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 13288128560) (lf 1564735) (lf 1564735)) (lf 17248919785) (lf 918833289694183440)) (node (node (lf 1035927981061849222) (lf 1130522267014070342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 8707755005684329529380) (lf 57729259987013) (lf 57729259987013)) (lf 25636552766) (lf 963886880033259564))) (node (node (node (lf 13221568645) (lf 137997836484616) (lf 13221568645) (lf 13221568645)) (node (lf 26941189365777) (lf 972852292208689160) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441764553) (lf 8560262135479863541828) (lf 119311441764553) (lf 119311441764553)) (lf 3449251)) (node (node (lf 87420906365063) (lf 1044920335634071572) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953558581) (lf 8707836057283482812428) (lf 35737953558581) (lf 35737953558581)) (lf 7986798631) (lf 138551350550592)) (node (node (lf 14563844233) (lf 138001057775664) (lf 14563844233) (lf 14563844233)) (node (lf 12819226783) (lf 13153992772) (lf 12819226783) (lf 12819226783)) (lf 7852564533) (lf 123159530569744)) (node (node (lf 7046897701) (lf 17181139024) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 7231952430489609371686) (lf 57729796874249) (lf 57729796874249)) (lf 3326217) (lf 123159530815534))) (node (node (node (lf 10134560903) (lf 1130538755527983112) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 891787498379329544) (lf 16308953267) (lf 16308953267)) (node (lf 1663131) (lf 9003056051943247773766) (lf 1663131) (lf 1663131)) (lf 138548129325072)) (node (node (lf 26939175837705) (lf 13288824902) (lf 26939175837705) (lf 26939175837705)) (node (lf 499755) (lf 738671705970737172) (lf 499755) (lf 499755)) (lf 860233) (lf 15034122403)) (node (node (lf 105014031999119) (lf 17181138992) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 15972810832) (lf 565315) (lf 565315)) (lf 7986667575) (lf 1008906382692761630)) (node (node (lf 11611234443) (lf 1130537662727225452) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 972885277557686320) (lf 15772262603) (lf 15772262603)) (lf 3457321) (lf 1008911881861595190))) (node (node (node (lf 110510650499205) (lf 1130531059214909452) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025317) (lf 1153040260990173192) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876131) (lf 8781695132953935151192) (lf 1876131) (lf 1876131)) (lf 112161730093100)) (node (node (lf 14161436819) (lf 90170355744804) (lf 14161436819) (lf 14161436819)) (node (lf 1400987) (lf 101166076067876) (lf 1400987) (lf 1400987)) (lf 16980484301) (lf 7895918111459421437968)) (node (node (lf 99517413499013) (lf 891820488761327684) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 8560036937906308562980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852466233) (lf 1008901985585709100)) (node (node (lf 130304812884133) (lf 90169080578056) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 7305793459875714990136) (lf 14430150867) (lf 14430150867)) (lf 3522875) (lf 123158994092096))))) (node (node (node (node (node (lf 1106053) (lf 1008923977160769600) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674252) (lf 108860778528776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 891813886658396216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3473729)) (node (node (lf 9597722763) (lf 1130485979371716622) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 8781713103371979554824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925283) (lf 819750800632234030)) (node (node (lf 1243022085866012676) (lf 1130512369127571492) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4362575917) (lf 129753378816036) (lf 4362575917) (lf 4362575917)) (lf 9298226494919463764140) (lf 7084324422609508073488)) (node (node (lf 1026919682161262724) (lf 1044942876092203076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 972867685371478052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1693417238545760312) (lf 918834391084875820))) (node (node (node (lf 872488965) (lf 123159665344598) (lf 872488965) (lf 872488965)) (node (lf 105015105872015) (lf 747672308155727880) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 7969885260326791331908) (lf 135804250415255) (lf 135804250415255)) (lf 3195235)) (node (node (lf 918828891648401546) (lf 972862741193359374) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015777091751) (lf 9076536751577721241612) (lf 105015777091751) (lf 105015777091751)) (lf 15906676933) (lf 123157516673078)) (node (node (lf 12282224791) (lf 1130522264866586662) (lf 12282224791) (lf 12282224791)) (node (lf 4228309039) (lf 15972810800) (lf 4228309039) (lf 4228309039)) (lf 17181802728) (lf 1008906381753237520)) (node (node (lf 7046750245) (lf 1098987171132375110) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 8707908128071660404772) (lf 57730333745223) (lf 57730333745223)) (lf 141304224555201) (lf 1008905284254859310))) (node (node (node (lf 13221666949) (lf 891797947497889800) (lf 13221666949) (lf 13221666949)) (node (lf 3288702993) (lf 828737103596027912) (lf 3288702993) (lf 3288702993)) (node (lf 15101272277) (lf 1153055658179723332) (lf 15101272277) (lf 15101272277)) (lf 3359103)) (node (node (lf 711647915559436422) (lf 85222218137622) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 466999) (lf 9530114062) (lf 466999) (lf 466999)) (lf 15638257831) (lf 138551887462467)) (node (node (lf 972878684649324680) (lf 16844980272) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1441187619047702584) (lf 13288210502) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104664330421) (lf 7084324430306089467934)) (node (node (lf 7046897673) (lf 1130537661385048152) (lf 7046897673) (lf 7046897673)) (node (lf 119310502125705) (lf 891803991053746214) (lf 119310502125705) (lf 119310502125705)) (lf 3162391) (lf 954868686198931508))) (node (node (node (lf 13355835527) (lf 10403020812) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 1153030365385375752) (lf 64325255864357) (lf 64325255864357)) (node (lf 141302345490649) (lf 1071975465952673872) (lf 141302345490649) (lf 141302345490649)) (lf 900827138461597726)) (node (node (lf 10035389090457605734408) (lf 15570526312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1548467) (lf 118757322850326) (lf 1548467) (lf 1548467)) (lf 16040960235) (lf 138552827732054)) (node (node (lf 8191210140077751713934) (lf 1130512370469748792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 135254426697816) (lf 1728707) (lf 1728707)) (lf 135805928128694) (lf 1008916278297559070)) (node (node (lf 26941055082509) (lf 1130538762775740532) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049668) (lf 1044943972181000240) (lf 129756131049668) (lf 129756131049668)) (lf 3457327) (lf 963882482657837110)))) (node (node (node (node (lf 1597573) (lf 123158994157640) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 129751499767816) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070630109380) (lf 972878680488017976) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195205)) (node (node (lf 7453250302387237781643) (lf 747682759824424974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 91268860657676) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 112163273687086)) (node (node (lf 14295408773) (lf 1071946881670430756) (lf 14295408773) (lf 14295408773)) (node (lf 499757) (lf 101166210285606) (lf 499757) (lf 499757)) (lf 909359) (lf 1008900884195016720)) (node (node (lf 6912663591) (lf 1130534361507938372) (lf 6912663591) (lf 6912663591)) (node (lf 963880284776317062) (lf 140748494602276) (lf 963880284776317062) (lf 963880284776317062)) (lf 141304224719085) (lf 1008911881190506540))) (node (node (node (lf 2483134469) (lf 1130481580922486792) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 8560036922513145774088) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 972885277557784644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244397)) (node (node (lf 25839664226311) (lf 1062934733740933134) (lf 25839664226311) (lf 25839664226311)) (node (lf 7010591510958326464662) (lf 891789696731316236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369543845) (lf 116561118781504)) (node (node (lf 100615985488007) (lf 1071947981182058534) (lf 100615985488007) (lf 100615985488007)) (node (lf 516143) (lf 108863999754296) (lf 516143) (lf 516143)) (lf 16443662547) (lf 1135012668877832208)) (node (node (lf 3825524745) (lf 127553751547984) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 8781713118765142343716) (lf 57729796874309) (lf 57729796874309)) (lf 3326211) (lf 1008911881324724270))) (node (node (node (lf 2617319431) (lf 1130522262853320712) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 882780299124572168) (lf 3691421747) (lf 3691421747)) (node (lf 1827019) (lf 1098987168514834502) (lf 1827019) (lf 1827019)) (lf 3473791)) (node (node (lf 783713206178758790) (lf 11141341222) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532537) (lf 135249460641806) (lf 532537) (lf 532537)) (lf 16577781959) (lf 117661435977814)) (node (node (lf 1269907) (lf 129752774836272) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 130855172161606) (lf 141300197744825) (lf 141300197744825)) (lf 1135041812513849524) (lf 7084333437505344225310)) (node (node (lf 1400875) (lf 1071984265065775208) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 882806686598234160) (lf 128106595131529) (lf 128106595131529)) (lf 3473693) (lf 123158993993780))) (node (node (node (lf 1122313) (lf 85221546786828) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 1071931485487497224) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17181712606) (lf 1071984262045827152) (lf 17181712606) (lf 17181712606)) (lf 138549068849182)) (node (node (lf 9731948684) (lf 16846274670) (lf 9731948684) (lf 9731948684)) (node (lf 1564851) (lf 140747555078166) (lf 1564851) (lf 1564851)) (lf 1639370194860933164) (lf 16913268899)) (node (node (lf 1351843) (lf 1130531062167699512) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 135255768875116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986913369) (lf 123159530684446)) (node (node (lf 90671650296583557193433100) (lf 630578717843881992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129756131000460) (lf 129749620490288) (lf 129756131000460) (lf 129756131000460)) (lf 3424565) (lf 1008923976489680950)))) (node (node (node (node (lf 1597575) (lf 1008923977697640520) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 6125057697579801018376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098997070629994644) (lf 8560262128882793775160) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3342661)) (node (node (lf 95117487743115) (lf 828747553117241358) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633258023) (lf 129751768203276) (lf 65424633258023) (lf 65424633258023)) (lf 7315693605) (lf 819754099167117364)) (node (node (lf 1237015) (lf 137999849750566) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 135251071254566) (lf 12685058221) (lf 12685058221)) (lf 16040960233) (lf 918829991159250960)) (node (node (lf 819750800901554310) (lf 108862053679174) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 8560172045895129923620) (lf 1646665) (lf 1646665)) (lf 1153060609606910140) (lf 963882481986748460))) (node (node (node (lf 9463472261) (lf 747682759421771784) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 882780298319101960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 1098986069003206724) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 3154370575) (lf 1107970730014720014) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651826838) (lf 9076626823570268815372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449927751) (lf 123158187761728)) (node (node (lf 14563860617) (lf 140748629696550) (lf 14563860617) (lf 14563860617)) (node (lf 12953575583) (lf 135252279214136) (lf 12953575583) (lf 12953575583)) (lf 9224480056519836713138) (lf 123158993698832)) (node (node (lf 3288637449) (lf 138005084799056) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 91264834207782) (lf 57729259970569) (lf 57729259970569)) (lf 3547567) (lf 116561924177966))) (node (node (node (lf 4764917767) (lf 1071941932593037320) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 9002893888271801679880) (lf 12148170899) (lf 12148170899)) (node (lf 2056403) (lf 8781623065464292442182) (lf 2056403) (lf 2056403)) (lf 864780748316999696)) (node (node (lf 26939175854089) (lf 12349300792) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526453) (lf 9932505108) (lf 12953526453) (lf 12953526453)) (lf 1908841) (lf 16913105059)) (node (node (lf 157234323775510) (lf 138005084799024) (lf 157234323775510) (lf 157234323775510)) (node (lf 140750441922748) (lf 14496235600) (lf 140750441922748) (lf 140750441922748)) (lf 974935) (lf 954862087652671518)) (node (node (lf 3154468875) (lf 1130538761970434152) (lf 3154468875) (lf 3154468875)) (node (lf 1044945627757707400) (lf 140749836845104) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3326245) (lf 1135024765921837108))) (node (node (node (lf 9731907719) (lf 891797947766325260) (lf 9731907719) (lf 9731907719)) (node (lf 103916265447589) (lf 8560262102494514708488) (lf 103916265447589) (lf 103916265447589)) (node (lf 1925349) (lf 140753863868496) (lf 1925349) (lf 1925349)) (lf 819749701120606252)) (node (node (lf 3422740499) (lf 2097307) (lf 3422740499) (lf 3422740499)) (node (lf 1466539) (lf 9076870023447705403414) (lf 1466539) (lf 1466539)) (lf 139104127639757) (lf 7084261372214724771856)) (node (node (lf 1351717) (lf 1130537659237564472) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 17181884534) (lf 117111747289221) (lf 117111747289221)) (lf 7986683961) (lf 138553498779678)) (node (node (lf 95119232770189) (lf 7231799291609604079624) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449665551) (lf 140751984590896) (lf 7449665551) (lf 7449665551)) (lf 3473719) (lf 1008916280579260480)))) (node (node (node (node (lf 1335443) (lf 16913170636) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 8560027915313891016712) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426915254295) (lf 9076843020541638803512) (lf 65426915254295) (lf 65426915254295)) (lf 3490135)) (node (node (lf 112711552868493) (lf 891797947900542990) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855638) (lf 7305649320498383061004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16443580645) (lf 138550546030644)) (node (node (lf 10671546515) (lf 891803996086911014) (lf 10671546515) (lf 10671546515)) (node (lf 4362592311) (lf 655408) (lf 4362592311) (lf 4362592311)) (lf 140753462198504) (lf 7896017190651223769104)) (node (node (lf 8486322024707295297670) (lf 1044943975603830854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9002902910864219226148) (lf 40136939708425) (lf 40136939708425)) (lf 25636487230) (lf 123159530799148))) (node (node (node (lf 10000375941) (lf 828747552714588168) (lf 10000375941) (lf 10000375941)) (node (lf 4362477615) (lf 1044909887320358920) (lf 4362477615) (lf 4362477615)) (node (lf 14564384981) (lf 8707836088069808390212) (lf 14564384981) (lf 14564384981)) (lf 3539321)) (node (node (lf 96216999387271) (lf 1130531059751780372) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 90169483231246) (lf 3825655861) (lf 3825655861)) (lf 6912794663) (lf 112163608395843)) (node (node (lf 14564139145) (lf 138001863180336) (lf 14564139145) (lf 14564139145)) (node (lf 864796144030826654) (lf 118760409858116) (lf 864796144030826654) (lf 864796144030826654)) (lf 139104664576213) (lf 1008923973939544080)) (node (node (lf 7046733833) (lf 1044953871208480856) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 7305739406784581795878) (lf 57730333745161) (lf 57730333745161)) (lf 3195149) (lf 1008923975952810030))) (node (node (node (lf 11208302727) (lf 140747891343368) (lf 11208302727) (lf 11208302727)) (node (lf 16308920467) (lf 7969885227341442498568) (lf 16308920467) (lf 16308920467)) (node (lf 1126021966727823514) (lf 9076843028238220197958) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 774708756708950046)) (node (node (lf 44531361882121) (lf 16845946950) (lf 44531361882121) (lf 44531361882121)) (node (lf 516147) (lf 828743700665794580) (lf 516147) (lf 516147)) (lf 15638257865) (lf 15034122307)) (node (node (lf 855771350710796430) (lf 17181925424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 16509747280) (lf 581699) (lf 581699)) (lf 135805995245751) (lf 918839887703572510)) (node (node (lf 15772000427) (lf 1099009161364930670) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1044942872669356080) (lf 13758980235) (lf 13758980235)) (lf 3375405) (lf 918844287360761910))) (node (node (node (lf 13490004101) (lf 1062934733606715404) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025301) (lf 8707908112678497615880) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990887) (lf 9003056061838852423768) (lf 1990887) (lf 1990887)) (lf 112163273670700)) (node (node (lf 7748434236364146507923) (lf 137999715532836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 108862657576996) (lf 2056363) (lf 2056363)) (lf 16980484269) (lf 1008893187613507600)) (node (node (lf 125906229502117) (lf 1130512371275055172) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8707610890496253411364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047159865) (lf 918833291573231660)) (node (node (lf 130303739076749) (lf 91268592222216) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 882806687403638840) (lf 16309199059) (lf 16309199059)) (lf 3350935) (lf 138552156880960))))) (node (node (node (node (node (lf 1138821) (lf 1135024766727143488) (lf 1138821) (lf 1138821)) (node (lf 8707709974640019669132) (lf 9127460872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771141) (lf 8560181064089500958776) (lf 134704738771141) (lf 134704738771141)) (lf 3522881)) (node (node (lf 13624254603) (lf 10403037198) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 9003074032256896827400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990851) (lf 864786796906020910)) (node (node (lf 12147925139) (lf 1044925283906158628) (lf 12147925139) (lf 12147925139)) (node (lf 532541) (lf 135250937036836) (lf 532541) (lf 532541)) (lf 1957999) (lf 918828891647606800)) (node (node (lf 8412526040113556504708) (lf 1130531062973005892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 1044925280483147812) (lf 127008023060679) (lf 127008023060679)) (lf 2072827) (lf 1008906383632285740))) (node (node (node (lf 1409359877) (lf 16913268948) (lf 1409359877) (lf 1409359877)) (node (lf 131404458746023) (lf 6789149491433807593480) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116066455) (lf 9002902928456405270596) (lf 135804116066455) (lf 135804116066455)) (lf 3228003)) (node (node (lf 918828891447050372) (lf 1130522263255973902) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 747674507178983436) (lf 101717107859607) (lf 101717107859607)) (lf 15906676901) (lf 138550680248374)) (node (node (lf 14429708439) (lf 1044926383417786406) (lf 14429708439) (lf 14429708439)) (node (lf 4228309023) (lf 16509747248) (lf 4228309023) (lf 4228309023)) (lf 1990771) (lf 918839886764048400)) (node (node (lf 3825606695) (lf 1107994370387132486) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964745) (lf 8781695104366632828964) (lf 48933166964745) (lf 48933166964745)) (lf 17248821441) (lf 7084369475098456277038))) (node (node (node (lf 13221798021) (lf 1130512367248523272) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 8560117987306438590472) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368585) (lf 972886377069412422) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 783705509597364358) (lf 1071941933532561430) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362543157) (lf 127552879132686) (lf 4362543157) (lf 4362543157)) (lf 16577847527) (lf 138551888470088)) (node (node (lf 118759605059720) (lf 138003205521456) (lf 118759605059720) (lf 118759605059720)) (node (lf 1441187619047702576) (lf 118760544075846) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 134705544077493) (lf 918828892587130910)) (node (node (lf 10920724719606016802824) (lf 1130538760896692312) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 128106595147913) (lf 9076689888258703278118) (lf 128106595147913) (lf 128106595147913)) (lf 3211543) (lf 1008911881727377460))) (node (node (node (lf 11208417415) (lf 738675560435449868) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 972852292208951304) (lf 64325255864341) (lf 64325255864341)) (node (lf 140752589668568) (lf 1098997064119550032) (lf 140752589668568) (lf 140752589668568)) (lf 112160789782558)) (node (node (lf 79724190736521) (lf 16846225512) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548459) (lf 127553416003606) (lf 1548459) (lf 1548459)) (lf 15906726091) (lf 138552827101251)) (node (node (lf 303139) (lf 101165472284728) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 17181638744) (lf 1613893) (lf 1613893)) (lf 1112522164304265398) (lf 116561924046878)) (node (node (lf 59926672416805) (lf 140754334679156) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713499443340) (lf 1062958370958917680) (lf 112713499443340) (lf 112713499443340)) (lf 3506479) (lf 123158994010166)))) (node (node (node (node (lf 1138823) (lf 963886881912307784) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 130851011411976) (lf 61026184060967) (lf 61026184060967)) (node (lf 972894631594852500) (lf 1044936275599687736) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227973)) (node (node (lf 1155085) (lf 1130494775464869902) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 9395634188) (lf 31339772698647) (lf 31339772698647)) (lf 7047258181) (lf 123156980588590)) (node (node (lf 14295670933) (lf 1107975678689460260) (lf 14295670933) (lf 14295670933)) (node (lf 12953559221) (lf 127554489745446) (lf 12953559221) (lf 12953559221)) (lf 16040943791) (lf 1135001673761390608)) (node (node (lf 88859811120685952352403462) (lf 1130537660042870852) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 7305739405685070168100) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1153060609606975724) (lf 918844286689673260))) (node (node (node (lf 4630618117) (lf 1130485978969063432) (lf 4630618117) (lf 4630618117)) (node (lf 1071952929991475342) (lf 8707610875103090622472) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076770979996205891734) (lf 1044942872669454404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309933)) (node (node (lf 25840603766799) (lf 1071941932995690510) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651925158) (lf 76971183046668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892455) (lf 963875884313002048)) (node (node (lf 118209782210711) (lf 1130534359494672422) (lf 118209782210711) (lf 118209782210711)) (node (lf 516127) (lf 12348686392) (lf 516127) (lf 516127)) (lf 16577880275) (lf 1008916277358034960)) (node (node (lf 7046897703) (lf 138004279394384) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 9076870031144286797860) (lf 44535120437257) (lf 44535120437257)) (lf 3350935) (lf 1135012670891098158))) (node (node (node (lf 4764803079) (lf 1044920334828765192) (lf 4764803079) (lf 4764803079)) (node (lf 7717953587) (lf 7969876220142187741192) (lf 7717953587) (lf 7717953587)) (node (lf 2056415) (lf 1107994367903793222) (lf 2056415) (lf 2056415)) (lf 3506559)) (node (node (lf 1187857) (lf 16845684774) (lf 1187857) (lf 1187857)) (node (lf 106115288719541) (lf 8781388847497343172622) (lf 106115288719541) (lf 106115288719541)) (lf 16577781927) (lf 15034056867)) (node (node (lf 1269899) (lf 138004547862576) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 134153707094086) (lf 141300197728441) (lf 141300197728441)) (lf 1103514964915290292) (lf 7379481342685233922078)) (node (node (lf 3154485291) (lf 1130534363923857512) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 101160438923312) (lf 128107668906121) (lf 128107668906121)) (lf 3490077) (lf 138552156782644))) (node (node (node (lf 1140924423) (lf 137998104920076) (lf 1140924423) (lf 1140924423)) (node (lf 93091568025198314593337364) (lf 1098953083654373384) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17181712600) (lf 1099005860212703312) (lf 17181712600) (lf 17181712600)) (lf 138551552622622)) (node (node (lf 9731948680) (lf 16846323828) (lf 9731948680) (lf 9731948680)) (node (lf 1564843) (lf 7305793441184017317910) (lf 1564843) (lf 1564843)) (lf 1639370194860933164) (lf 16913268803)) (node (node (lf 1368227) (lf 1130533261190987832) (lf 1368227) (lf 1368227)) (node (lf 1459221259480481796) (lf 17181802604) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7986913337) (lf 138552693473310)) (node (node (lf 90673421238059478307651620) (lf 8559919828922833928200) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449747527) (lf 17180524592) (lf 7449747527) (lf 7449747527)) (lf 3359031) (lf 1135024766056054838)))) (node (node (node (node (lf 1204363) (lf 1135024767264014408) (lf 1204363) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 738665108900970504) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 9002983986652628320312) (lf 1761367) (lf 1761367)) (lf 3162439)) (node (node (lf 112709673787531) (lf 1130504671069667342) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258007) (lf 135249326424076) (lf 65424633258007) (lf 65424633258007)) (lf 7852564549) (lf 864790095440904244)) (node (node (lf 47832447049751) (lf 828753601303609382) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 12348489776) (lf 16980091061) (lf 16980091061)) (lf 17248936173) (lf 7895990169053459496976)) (node (node (lf 1035927981531652258) (lf 138001997496390) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 7969885242734605287460) (lf 44535120453701) (lf 44535120453701)) (lf 1139548161054703804) (lf 123158993928236))) (node (node (node (lf 10000343173) (lf 1130494775062216712) (lf 10000343173) (lf 10000343173)) (node (lf 3288719405) (lf 891787497708060680) (lf 3288719405) (lf 3288719405)) (node (lf 5973401673) (lf 1107993268392165444) (lf 5973401673) (lf 5973401673)) (lf 3252619)) (node (node (lf 87420906365067) (lf 1130538755930636302) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653868811560468630) (lf 8707754992490189996044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449927719) (lf 123158390112320)) (node (node (lf 14564139159) (lf 140754334040102) (lf 14564139159) (lf 14564139159)) (node (lf 12819292335) (lf 17181376568) (lf 12819292335) (lf 12819292335)) (lf 2007157) (lf 138552156487696)) (node (node (lf 7046832165) (lf 135250333057104) (lf 7046832165) (lf 7046832165)) (node (lf 57730333810761) (lf 1044926379994775590) (lf 57730333810761) (lf 57730333810761)) (lf 3178761) (lf 123158993944622))) (node (node (node (lf 4765048839) (lf 1130534357481406472) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 9076680864566774104072) (lf 16308936883) (lf 16308936883)) (node (lf 1728667) (lf 1153040265150922822) (lf 1728667) (lf 1728667)) (lf 112163273441296)) (node (node (lf 44531361898505) (lf 13154607172) (lf 44531361898505) (lf 44531361898505)) (node (lf 105565532897460) (lf 108861583835156) (lf 105565532897460) (lf 105565532897460)) (lf 860263) (lf 16913104963)) (node (node (lf 157234323775502) (lf 135250333057072) (lf 157234323775502) (lf 157234323775502)) (node (lf 140750441922744) (lf 15570108496) (lf 140750441922744) (lf 140750441922744)) (lf 974903) (lf 1008905283181117470)) (node (node (lf 7181033515) (lf 140754334580840) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874296258696) (lf 891820483057057840) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3162407) (lf 138553498959924))) (node (node (node (lf 13490004103) (lf 85221547048972) (lf 13490004103) (lf 13490004103)) (node (lf 134702859493557) (lf 8707836055084459556872) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990885) (lf 140753998102608) (lf 1990885) (lf 1990885)) (lf 864785697394393132)) (node (node (lf 10134659219) (lf 2097403) (lf 10134659219) (lf 10134659219)) (node (lf 1466523) (lf 91270471270436) (lf 1466523) (lf 1466523)) (lf 16980484325) (lf 918821195066097680)) (node (node (lf 3557138469) (lf 1130538758749208632) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172896167502018) (lf 747687701318516772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852597337) (lf 7084333445201925619756)) (node (node (lf 130303739125925) (lf 7305586267904576503816) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416017) (lf 140753058463792) (lf 5436416017) (lf 5436416017)) (lf 3359035) (lf 1135017070145634368)))) (node (node (node (node (lf 1597587) (lf 123159665279062) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 8707601867903835865096) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426780905495) (lf 1153049060304551992) (lf 65426780905495) (lf 65426780905495)) (lf 3318163)) (node (node (lf 112711552835717) (lf 1130512367651176462) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104703966975552176150) (lf 7969732107153134878732) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15638241477) (lf 864791194952532022)) (node (node (lf 12282159251) (lf 1130512369261789222) (lf 12282159251) (lf 12282159251)) (node (lf 4362592303) (lf 14496235568) (lf 4362592303) (lf 4362592303)) (lf 15973843176) (lf 1008905282241593360)) (node (node (lf 3288653861) (lf 1130531063107223622) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 9076689887159191650340) (lf 48933703852103) (lf 48933703852103)) (lf 210014640652350) (lf 1008923975818592300))) (node (node (node (lf 11074117765) (lf 1130504670667014152) (lf 11074117765) (lf 11074117765)) (node (lf 3288719377) (lf 140746615554056) (lf 3288719377) (lf 3288719377)) (node (lf 123709622509769) (lf 8707908145663846449220) (lf 123709622509769) (lf 123709622509769)) (lf 3187075)) (node (node (lf 96217938927759) (lf 16845553686) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 91268994875406) (lf 3825655861) (lf 3825655861)) (lf 16040927463) (lf 112163609403464)) (node (node (lf 101165137297544) (lf 108862053597232) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581121) (lf 127556503011396) (lf 1581121) (lf 1581121)) (lf 139104664576181) (lf 1135024763505917968)) (node (node (lf 3825606665) (lf 1130531064315183192) (lf 3825606665) (lf 3825606665)) (node (lf 128106595147973) (lf 8560118003799113007142) (lf 128106595147973) (lf 128106595147973)) (lf 3244301) (lf 1135024765519183918))) (node (node (node (lf 13355786375) (lf 140754333794312) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 8560181037701221892104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101321431) (lf 1153049061244076102) (lf 15101321431) (lf 15101321431)) (lf 810737553727979550)) (node (node (lf 44533509398541) (lf 1269840) (lf 44533509398541) (lf 44533509398541)) (node (lf 417835) (lf 1098959680724140052) (lf 417835) (lf 417835)) (lf 128108541542600) (lf 16913170595)) (node (node (lf 999886538786652302) (lf 882806692436803640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 2097232) (lf 1614019) (lf 1614019)) (lf 135805189939383) (lf 954868684722536478)) (node (node (lf 11745452171) (lf 1130537662861443182) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 140750642249776) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3391789) (lf 7896107283534492270646))) (node (node (node (lf 13490069641) (lf 1071941932861472780) (lf 13490069641) (lf 13490069641)) (node (lf 134702322458773) (lf 9003056017858387312648) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 9076843038133824847960) (lf 1892547) (lf 1892547)) (lf 123156846370860)) (node (node (lf 1220629) (lf 828752501791981604) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 11006509092) (lf 2056347) (lf 2056347)) (lf 15906480301) (lf 6420241635954756255760)) (node (node (lf 810742502000967812) (lf 107762542051396) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 1153012775078117412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1693418338862825560) (lf 954862088592195628)) (node (node (lf 846771849111306380) (lf 9127198728) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 8560172056890246201400) (lf 14295916691) (lf 14295916691)) (lf 3375425) (lf 963886881375436864))))) (node (node (node (node (node (lf 1204357) (lf 138553499058240) (lf 1204357) (lf 1204357)) (node (lf 1062952877763625100) (lf 118756383326216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307415701) (lf 9076689898154307928120) (lf 119311307415701) (lf 119311307415701)) (lf 3547567)) (node (node (lf 11476787339) (lf 16845488142) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 78074720927756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990819) (lf 900815593925050414)) (node (node (lf 14295408787) (lf 1130531060825522212) (lf 14295408787) (lf 14295408787)) (node (lf 4094074925) (lf 17181212708) (lf 4094074925) (lf 4094074925)) (lf 7449960495) (lf 954857688666570768)) (node (node (lf 1368103) (lf 1130533261996294212) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 1071946878650023972) (lf 118210990497927) (lf 118210990497927)) (lf 2056435) (lf 918839888643096620))) (node (node (node (lf 2483101701) (lf 138553499238486) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 7231871349203642138632) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 9076689904751377694788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3342691)) (node (node (lf 918828891648401540) (lf 1044920335231418382) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802102669479) (lf 8560036924712169029644) (lf 135802102669479) (lf 135802102669479)) (lf 16443547845) (lf 900825483422752832)) (node (node (lf 12282159239) (lf 1130531060959739942) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 2097200) (lf 516151) (lf 516151)) (lf 7986913395) (lf 7896071233846752313360)) (node (node (lf 3288653833) (lf 140754334302278) (lf 3288653833) (lf 3288653833)) (node (lf 57729259986953) (lf 9076843009546522525732) (lf 57729259986953) (lf 57729259986953)) (lf 141304157438144) (lf 7896026214343152943150))) (node (node (node (lf 1105927) (lf 85221278613512) (lf 1105927) (lf 1105927)) (node (lf 4362477585) (lf 9076626821371245559816) (lf 4362477585) (lf 4362477585)) (node (lf 15101272265) (lf 1044943972181082182) (lf 15101272265) (lf 15101272265)) (lf 3408255)) (node (node (lf 783713206245908618) (lf 1130534358420930582) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362543157) (lf 129751902421006) (lf 4362543157) (lf 4362543157)) (lf 16040911047) (lf 14228750531)) (node (node (lf 118759605043336) (lf 127553751547952) (lf 118759605043336) (lf 118759605043336)) (node (lf 1441187619047669808) (lf 127556637229126) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1135041812513980628) (lf 954857689606094878)) (node (node (lf 10920940896786848202788) (lf 1062977065811017832) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 128107668906181) (lf 8707908129171172032550) (lf 128107668906181) (lf 128107668906181)) (lf 3375389) (lf 1008916279773954100))) (node (node (node (lf 13355901063) (lf 747682759690207244) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 1044909887320621064) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101313240) (lf 140751984590928) (lf 15101313240) (lf 15101313240)) (lf 123155906060318)) (node (node (lf 79724123619464) (lf 15838961772) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548443) (lf 135249997512726) (lf 1548443) (lf 1548443)) (lf 9224444023324234301610) (lf 138552827994198)) (node (node (lf 319523) (lf 138001057972280) (lf 319523) (lf 319523)) (node (lf 1459205866317692932) (lf 135255500439656) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 135805122822326) (lf 123158993813534)) (node (node (lf 59926672416781) (lf 76974940848136) (lf 59926672416781) (lf 59926672416781)) (node (lf 129756131049612) (lf 140750776483888) (lf 129756131049612) (lf 129756131049612)) (lf 3375413) (lf 963886880704348214)))) (node (node (node (node (lf 1204359) (lf 123159531028552) (lf 1204359) (lf 1204359)) (node (lf 61026184060943) (lf 135249057988616) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098997070630109332) (lf 1098979471933440056) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260741)) (node (node (lf 3020038157) (lf 85221681004558) (lf 3020038157) (lf 3020038157)) (node (lf 65424767508503) (lf 101164465455116) (lf 65424767508503) (lf 65424767508503)) (lf 7852630117) (lf 123156979802158)) (node (node (lf 117110136283269) (lf 140748495478820) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 129753513033766) (lf 12953559213) (lf 12953559213)) (lf 16040911023) (lf 7084333429808762830864)) (node (node (lf 100617059360903) (lf 1130538759554515012) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 8560118002699601379364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9445872513900345131196) (lf 1008916279237083180))) (node (node (node (lf 4630683653) (lf 10402988040) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 1153012773199069192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 1062957271447371844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3342701)) (node (node (lf 2080514063) (lf 1130534357884059662) (lf 2080514063) (lf 2080514063)) (node (lf 9076653869361651925142) (lf 972854491231944716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274535) (lf 963875879145463872)) (node (node (lf 7896026205551422750854) (lf 1130537658029604902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 118759604551736) (lf 12953575607) (lf 12953575607)) (lf 16577880243) (lf 116561923932176)) (node (node (lf 7046750217) (lf 130852286480464) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 828753594659766310) (lf 57730333745221) (lf 57730333745221)) (lf 3449251) (lf 918844286823890990))) (node (node (node (lf 1543626759) (lf 1130531058946473992) (lf 1543626759) (lf 1543626759)) (node (lf 7717969971) (lf 8560172030501967134728) (lf 7717969971) (lf 7717969971)) (node (lf 1826971) (lf 140750776565830) (lf 1826971) (lf 1826971)) (lf 3539327)) (node (node (lf 26939175854093) (lf 1269808) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 828740400520232974) (lf 12416639157) (lf 12416639157)) (lf 15503777959) (lf 15034056771)) (node (node (lf 156134677839884) (lf 130852286480432) (lf 156134677839884) (lf 156134677839884)) (node (lf 106115624304824) (lf 135253218738246) (lf 106115624304824) (lf 106115624304824)) (lf 1135041811574325428) (lf 954858789117739038)) (node (node (lf 3020251147) (lf 1099005862830047336) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874296258756) (lf 1044936275599491120) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 3359007) (lf 123159530864692))) (node (node (node (lf 4899086345) (lf 828747552983023628) (lf 4899086345) (lf 4899086345)) (node (lf 101716973740197) (lf 1107960283043332104) (lf 101716973740197) (lf 101716973740197)) (node (lf 106994141370981130044981282) (lf 1108013059601662032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 783720904101576748)) (node (node (lf 9731932296) (lf 16510050422) (lf 9731932296) (lf 9731932296)) (node (lf 1564827) (lf 882787995705966614) (lf 1564827) (lf 1564827)) (lf 16980484331) (lf 16913268931)) (node (node (lf 1400995) (lf 1071957876786708536) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 135255903092846) (lf 117111747322053) (lf 117111747322053)) (lf 7986815065) (lf 1008923974879068190)) (node (node (lf 90673421184014633310388236) (lf 78074452492296) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436399631) (lf 1044953867785797680) (lf 5436399631) (lf 5436399631)) (lf 3408183) (lf 138553498976310)))) (node (node (node (node (lf 1335435) (lf 138553499123784) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 6789140484234552836104) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426915254343) (lf 9076770962947600744504) (lf 65426915254343) (lf 65426915254343)) (lf 3244369)) (node (node (lf 95117487743109) (lf 882790748645785614) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633159703) (lf 17181016076) (lf 65424633159703) (lf 65424633159703)) (lf 6778560549) (lf 900818886352986164)) (node (node (lf 10256777031044682629126) (lf 1130504672680280102) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980091053) (lf 13153894448) (lf 16980091053) (lf 16980091053)) (lf 17248936169) (lf 1008901983706660880)) (node (node (lf 1035923583015338118) (lf 972886381565771846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 8560181053094384680996) (lf 48933166964805) (lf 48933166964805)) (lf 210014640652350) (lf 138552156717100))) (node (node (node (lf 11074084997) (lf 85221278351368) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 74772159791112) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622509781) (lf 140750642348100) (lf 123709622509781) (lf 123709622509781)) (lf 3424633)) (node (node (lf 96216999387275) (lf 140754333843470) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 1062926485121794060) (lf 1515577) (lf 1515577)) (lf 7986798663) (lf 138551351337024)) (node (node (lf 12416360585) (lf 101165472088112) (lf 12416360585) (lf 12416360585)) (node (lf 12819292319) (lf 108864805060676) (lf 12819292319) (lf 12819292319)) (lf 7852679221) (lf 963886878154211344)) (node (node (lf 3825508361) (lf 138005219033168) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852041) (lf 140748628820006) (lf 48933703852041) (lf 48933703852041)) (lf 3211529) (lf 963886880167477294))) (node (node (node (lf 9597689991) (lf 1130537656016338952) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 1153029265873731592) (lf 12282388627) (lf 12282388627)) (node (lf 2056395) (lf 8781695123058330501190) (lf 2056395) (lf 2056395)) (lf 138549405024272)) (node (node (lf 44533509398543) (lf 16845930564) (lf 44533509398543) (lf 44533509398543)) (node (lf 516157) (lf 135249863294996) (lf 516157) (lf 516157)) (lf 860261) (lf 117661971955779)) (node (node (lf 1288063580368977934) (lf 138005219033136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 140750441906360) (lf 15838576720) (lf 140750441906360) (lf 140750441906360)) (lf 7986667575) (lf 954863187164315678)) (node (node (lf 11745468587) (lf 1130534364192292972) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296242312) (lf 107757508788272) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3326247) (lf 7896071254737473241142))) (node (node (node (lf 9731907717) (lf 1044920335097200652) (lf 9731907717) (lf 9731907717)) (node (lf 101716973625493) (lf 8781623031379431981064) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876163) (lf 8707908156658962727000) (lf 1876163) (lf 1876163)) (lf 112161729118243)) (node (node (lf 12013707411) (lf 747687708499165220) (lf 12013707411) (lf 12013707411)) (node (lf 2056371) (lf 11006246948) (lf 2056371) (lf 2056371)) (lf 15906676909) (lf 954849992085061648)) (node (node (lf 88255274414894044026257412) (lf 140749837656120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 6789149506826970382372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852597305) (lf 918829993038299180)) (node (node (lf 103915460010125) (lf 675614716265152520) (lf 103915460010125) (lf 103915460010125)) (node (lf 184723389874192) (lf 140753998102576) (lf 184723389874192) (lf 184723389874192)) (lf 3391803) (lf 963882483328925760)))) (node (node (node (node (lf 7158066364012550996100) (lf 138552828067926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 9076536749378697986056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1540295949653041222) (lf 9076897063737167347768) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3514795)) (node (node (lf 774698310208405636) (lf 85221681266702) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407757334) (lf 8560027917512914272268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15638241445) (lf 900819985864613942)) (node (node (lf 14429642899) (lf 91269867634726) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 15570108464) (lf 4362592287) (lf 4362592287)) (lf 17181819116) (lf 918834389205827600)) (node (node (lf 3825524773) (lf 1071965573368102982) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 8560262117887677497380) (lf 57729796874311) (lf 57729796874311)) (lf 17249050849) (lf 1135024765384966188))) (node (node (node (lf 13221601413) (lf 882790748243132424) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622097) (lf 7231952413996934955016) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101272279) (lf 9003056050843736145988) (lf 15101272279) (lf 15101272279)) (lf 3219847)) (node (node (lf 96217938911371) (lf 738675561106538518) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543159) (lf 9529851918) (lf 4362543159) (lf 4362543159)) (lf 16577798375) (lf 116561654906947)) (node (node (lf 118757323341960) (lf 138001997414448) (lf 118757323341960) (lf 118757323341960)) (node (lf 11806208975238779568176) (lf 135253084520516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104664461525) (lf 138553498664976)) (node (node (lf 7046897713) (lf 1130533263338471512) (lf 7046897713) (lf 7046897713)) (node (lf 110514274869385) (lf 9076626837863919976486) (lf 110514274869385) (lf 110514274869385)) (lf 3457297) (lf 138553498910766))) (node (node (node (lf 10134610055) (lf 698136016963354636) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 9002902895471056437256) (lf 1482805) (lf 1482805)) (node (lf 15101321375) (lf 1153055658313941062) (lf 15101321375) (lf 15101321375)) (lf 864780749256523806)) (node (node (lf 44533509398537) (lf 2056272) (lf 44533509398537) (lf 44533509398537)) (node (lf 1414164371881738282) (lf 10066722838) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7449976939) (lf 16913170499)) (node (node (lf 999903581552459926) (lf 1130511270958104632) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 127557845188696) (lf 1630403) (lf 1630403)) (lf 135805928259798) (lf 1008911880250982430)) (node (node (lf 15772016811) (lf 1130538762373087342) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 108857020432432) (lf 130305886871693) (lf 130305886871693)) (lf 3457325) (lf 1008916279908171830))) (node (node (node (lf 900799099506311300) (lf 1098963530625744908) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936804533563976614036) (lf 9076842994153359736840) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1892515) (lf 9076897081329353392216) (lf 1892515) (lf 1892515)) (lf 138550009159724)) (node (node (lf 3556941843) (lf 882795697320525860) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150015983770) (lf 118758262374436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 139104127590605) (lf 6641602564839673528336)) (node (node (lf 1026919682631049378) (lf 138001863278660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 828752495148138532) (lf 1630279) (lf 1630279)) (lf 1693418338862825528) (lf 1008905284120641580)) (node (node (lf 1062952877763674276) (lf 101164197019656) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 8781532985775163473976) (lf 14430134419) (lf 14430134419)) (lf 3408193) (lf 123159530963008))))))
set_option maxRecDepth 524288 in
private def p19930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x355e55d8d511825355622f815c9827304c57e4d53881217526a8c05d0715353e02e8626996312f41b549039202240c22d4c99866a32c2641c4c7071d304e1f78afa959b128c1bc46458b4a0d52320c45f02c118fe1f783ed159918e631c8b85034a2de231cc1ad037e2dd231ac4c9032d18ce267838e8c4f13041c7462580ae333a30bc589190512de1ad84b68bf715a460940a78b0a029a0bbc16502ed0d9e1ac836686db0d641b642b9857232620c6c167031900062fd80008b7317ec2dc45d98c6617622dfc6330b7d17ae31c85ea85bf190416f45ed8c8a17b22fbc6350c2d16ee31f85ba88df189c23745ab8c4a11ba16fc5f705bd00062d580009a9b131c1c44d4b886e3462159c35f05650a261af82889a1b05ac68643fb8b0e0fea659c331196503ee0a580fa8a67161c299419782da065a0cac16d03290f761b083dc830b05ac0c2418382d6060a0bfc16b02fd06060b58180832705b40c9437786ba0dda1bec35d06f9139e2c484e68b2316142c8458f8b0a163a2c6c5850b190e3e1af838e84bb05c412e440386c6100a0bec16b02f905760a4815c82c705240b1415b8292056a2cac5850b290de61ae837886eb0d741ba44258996109266cc06519b118761ae861c840f046c00f420184020b941034d49877e333a698c05d072133d62638cce993f0f0c1af8421056508962518d3084430cd464f419980b605b467a84c9044208940cc4d4780b634a22ebc5fb0bad06660cc82a185420bfa6a2c4c50abd350e0b682a7099a0652694c16d1a5134562658d1487070d6c1c14d4180d2331a30fc16d0c3d0e0e20c83828c3f0a9430f4d3f80c60e42694c4cd1a5110961af8067084a0e3a69ec4c1071b0d7c02e838c9a77079c24884ec9a4b005406545f5893a101c69242658c8a17d416f410384ca040a69cc35f09820f141c64d3782da187a1bdc35d06f534d626e84750abd18f619782ab05c60d3a2e1c4c306d70f2c6954119805e03c41b581190c1218f42e14d3186ba00fc69844ed89be13b2699c47d08fe007a698c3e106f1188e31f862308dd34be0b681989a5b13041de8d2b893a1372694c2a7033134961ae8d249a4f14a42af4d258086349266cc4c319b134961e3837a9a47000c00984a7080a0dea217c44b07c510b62168449085d332e0348cca9a4310ec1fc842a9a3f129c20283c88bab0d742ea44b7896e10741c142b3899601741c742b185620bac1594d1d893613721c4c35f07110a26031838c850b0a2417182849a37166464581529a331174233461f80d2187a68bc12508c210aa68ac4210711344e0b5803d02f9153e22084668a97153c23a854a9a23167c23545df8c66177a687c1cd0431343625581849a1714a42a44d098a52129c2a44c65866a0aaa605cc0b18da31842bc8c0c981734246328577181534262bd8575181d341e2c285a68acf32bc17f852f04b9158e2b1847b0acd181e1988cc88bf3193c16f86070bf1341614d86490be318e42f84d0388be119a680c083014133fe0a680a087f70fec2994cfd8106030a67dc16f03b2007a63fc331069d307e0088488982f307c2bb8575182d307e60f857b18fd33e61ad80550705304e2b6856b182533de0b684c9091133d6264805b032d185630a863d0b6933ce4a989578ad2255a678c9b30ad226da677c3b9073e21121e4c35d079200e41bd4ced8912161c296845a8c6f0c741a045af8b5e18da1b4c35906d133ae31e861499d333a46758b0d033a2c02675c1b503522bd2674caf7163e068c5844ce788b20f92295c5870a55339647788e10ade238a671c359091a0eac1b4452b8a56116a670cce101ba033c5614ce1950e035c54840a78a861642051c0a3000a029a310c3370c41337e1b783e499bb0ca4059815499b714fc29d848882bf05240af435782d600dc254827903050d561ab82e106a933660b682a50331335e12c82fe99ab0d740b58045003d334e1de85d299a3075c0fe48ad915e22b422d461d895601141bc46118c3a18422e9c4c1199d16b62d685d281170534045438b86be0e2a667c35f0719332e1af8cca999b14141174ccb899e0e320cdc16d0335042e083810b003d33260eb822e87230d7c1c84cc786be133c1c846318c1a16f631a85bc8c1f0c441a945c18c1e18c42e0462b8c6a18aa662c5290a8d330e27c84fd0f41330618a85938b0a164a305c63f0c15187e26781988bbb19042ee461b8c3e186a30cc5af0c3132fe1878cac997b05240a680c28c87190c32285e69977075c1154cb988e2158265bc57316cd32d62b78b3299670c3c1a74c8785a6321a658c2b505e608ca657c16f02e20bfa654cca9068532b60eb8202995704a409f4ca98692166a653c585062e14042ca4ca580ae01fc00280c299330c6c64c4ca38bfe172632085c88bd319042f44ca186c20d8c22d4c9f84a232760eb831305fd326e18982029933092c14d46218292048c0af45d5894e0dea064c63d0ba9031e063800d0191181632783410b6716cc30245a98b5218842374c978432325632585e38c66178a2f0c6450bc103d607a801e82c305240b04c9387f2103a648c155191f17f42e7c6450b9d32360aa8c8b8c9a174630f85d0991319143214c87861a0d3a2e6c31303fd16c61a283498c8619142fe43478b62173216bc34905ae0d1a642c3d907c5320e27382f908b5) (ReplayFast.packedGroup 6 0xd9441881b50362213441d84c3093a34a42448533077a210c1f68846907f395c414892911d2008441f8e5d892234ec316861106d9395e49488e91cae01e428e85d311ba0fb446c4e57829a052417c82ef10f6030c117477d84ce1df2418ce57008a00e44184e57907e00dc47f487b90f6232472b887b1c9606cc0da81970986213272bc459125200e41f482e705f2080c43d88e90526395a72dc0cb115921ee43d88e89cb3130c0cb487b88b205340a58cd507d20b9c17c820310f6079c72bc50b0eed39560e0898290f705340a480cb10be0fc443a429392120a4c43d490983c6079c4844e539ca6083c105892a9ca711642278455111608344564e51829a0524065492985ce0be410184591252252c4358e5107ce23e40f4867a9ca30b9c17c82031c9f052c0a68e4e990b219c0ce81a910ca360c43b492992520b9c17c82030296053464281e503ce393c4324c8585ce0be41018459190a0fa433d4e4f830205ac23b801e9c8f0c7c1a1467b8296053433c867b003d321617382f9040632140a5814d19aa391c726ce490796392e725819d036620ca725c8f7034e20c2724ce49036a06a447b4e49920a06744924e47829a052c1ae801f08f21164725492985ce0be41018c85029605344948e47003e05ac7244e4b87ce0de2723c2e705f2080c64289291c8e39260ce89089c8f11dc0c04c8588b2052c0a6816d003e0d7423b83e9190a21ec72381811211391e0f1867a990b11641ae83e9190a11641ae83e903ca19ea642c477190a079c33d4c8583022192149c1e510c9085e2ce8293042d029e18a80a682ff09e40bf41f189f20fe421c836f03e2102c6428cda89eb077411744ef89ea13bc2444e458a7a1504244412d866e1184096815e9c8711ec238854c9c830f5c1e884c107212dee19b812302b50576230812502b90e16230812502bd04ae19b812b02b50b6627c83e883e3136c1c283ce83df07c416c81ee943b13941ee4231943a2e8c0d78b7a845b08c4176822c9c7f13e41f142198166142c10c4e3d8692166271dc45d087e119a64bc50b192e167271cc4cd032938de01a807e9c6b0c442d18db09c670c442c94e318622168c1a94351861a0b4c1a84e2f80c2064a716c32d0b3538ae252818095a315645684e298662321a2fcc555049617e42cc4ccd81523332713c5e504313896252817e8bcb17442f24e23861a36c2710c2dd04d5387e12582bd04d538762d083549c370b4c1aa4e19831e319270bc4f71c2b13c42444e1380ee03ba708c5531c1f0c842cc4b9d865e2e72706c32d1be137d618b8df49c13025c7044e0b8c6a0ac2704c093003d381e22583e69c0b0f94701c4a306f538062a88113056137fe0c382989bfb129c1bc4dfb80c208ba1fec3fd01f537e60d08bb49bef063c05d82288c77160c1a085b30c7537d62cf8dda9be7167c2364df18aa616626f7c1fd1bdb12940c14deb861e372a6f4c1890531379e125855503120a642f886491b891f762a985550fb9379622e843f08d1378e03980ca9bc335641f34ddf821a0a0a6eec061003d082610482989bb713ec2c94dd989fa026c1014dd788be18826e6c559049637326dfc3391b7d37561968c8d0b31374e265838895e7142c2cd4ad18a1602cc579812f15a1374604682008b0316046e7c5af0c9137362fc859c9b970cc41a94dc9866208ba6e3c5590b3137161938dc38aaa16626e0c449081536f622e8dbc9b7f02f43204dbd886e11a26ddc0bd045d186e30d864c871b132c1c64db9895205fa6dbc04102f936d60898551055d36ce24f817e9b630cbc16883509b5f127c6a7c037030134961e28d4e81eb017c07a40f781ee09720cdc061033504be02f8d25025d36b60318cf48c6b018431a4dab807a06026d0c4ab1b41367e0208d9e9b53000c0c1427d808212a413e81829b4f00fc1bb4da5895601141be4da3865e321a6d0c04506f535f60228d7c9aa7010c6a94d9f893e367613b81829b3701a46694d99892e0da2273c3d909cd365e12882ae9b2b130414443bd89820ef468e43c189820f0426e4d93899e065a0bbc25f02ed185630a807083ef09cc0fb4d918952060a6c7c251066a0aba6c6c471199d362e1898cac9b13026c1f5411f823e03ea6c3c11d19f5361601b805b1af9360e24f81809b0310346bfc44908cd07de0fb817c9afb130c24f8d7b9a5e065c0c18221030135e625581829aef12ac0c04d75806e05f26b9c05d078a01fa6b8c05d1a71355e01c83cb00fd304e27e851c8337089c264819a8c6b089c31a4bad866e0aba5d2c4010a5e03ea1c1c05307052bee57d8aba973b0b441a74b8d899a065a1fdc25907f52bfe0ef848895f72bf41f78afb15fe016c6634aff95fe2aea318c491010200b40f380910c620da257fcd5715fe0f146094aff95fa0fbc5c6813b15fe2e3409d8afd1aae2e745d283ce971b355c31c83cd078a2e325d2c05d07e22e941c8856f0996131c5d64b9d9aae0efc57d4b9b86620d425cac4c707212e3657e8b8d07de2e525c6cafd07de2e342bc85731736357c1f78b9c974b0fc41c884c71749338e0168ce29adf12541b44d6d85c20ad26b5c0391ad312741bc4d67897e13726b2c33302b5358e0df8af69a6b12fc69a4d6180b601fa6afc4bf1a4d357639181150e75356e12b80fa8c7318e45c78b7703522dfa6acc44b08cd)) (q (ReplayFast.packedGroup 6 0x1ecc3168079199d12de22c83e5096e16ec31680790f1a0e541d5899a8b7716ec4bc461783c21b1c30b868a8d8f00dc7274617889e11543638617099e1ecc0f18905037e23f430f8d290722333c1e1842a8f6721940da88768d8f0dfc25b81e307da242a345c87503c62bf2312c2f905de18542618023032e08bc312868791ba23641f688e88c7f23240d888d28c4b0f1431246158f66185230bc459089e115443981e31205185630a88cf004220a4467863f05de0be4114861705ce18540fe80230d0e11fc33781e312021a246a48ce68d0f233c30b861500461af434583931c92116422784550ba61a1a35ec14b029a0d7401c801e8d17233c31f82f90c2e0b9c30a81fd00461164227845507ca392434583c50d0f1a1c48d468b9c92116422784550ba621c4343c19d120518fe30a88cf10ce0674432461791ba1ecc35e82ef05f21ecc11484590d160b9c30a81fd11ba008c46780210c7e185c1f286870d8e078c3c680790c591a1e41f867a8c2f0bbc17c82290c7e052c0a680390c2e007c24186870a22394a41fc1e30d8f0fbc44446879c9a1a1a31fc14b029a0e543638039003e20fc2898e530cde078c31f483f85ce0bd41c9839f073a380c48289bb080a101c0f189cf11720a1c13386708d171a2c3d9c2f90c2a008446782ef1ca21ecc115468b85f21854010845906ba0f9446782ef04521a2c414ce530f67144c72446c787de225a35ec3ef10bd185646e814d0296335422c83e502d6008c01b801f0c2a233c0a6814b02d600dc00f8cd511aa11541ca86bd119606a40d288e311a60f346cf840d0d8d18561af88d8878305ac01b801e82ff14544dc402385f20bbc0a681490782008c4c9817f135e185411580cb07e6227a30ac023108e0f044c98843119e20a441f87b3009a052c0a681b3037a2bf44b28cd519b234a44be88c3136a0e6c30a44b7896e21ca421c14b029a210c66a88608047008c46783c1107e214c3d9417f919e008441f83c10a261eca011c8cf078211640a5844f08aa053401183a1075a25e466a81b31205008e467883f07821ecc011817f10e512de1f6887c82ff00841f6887a8047233c0d988cf107e0f043d9802108b2113c22a802312060fb443f4023919e20a441f83c10f6605fc0a6814b19aa25e401181a7037a246c4b08cd910b623020bfc17f119e20a441f83c10f6600840de84b7109a0fb41f7851308b20be422782ef08aa05340a4822b1cb521360a6814b19aa008c66c85130b760fb442d88c48b770fb44c444b7809a008c0d38915109a16ec04088930c6a0fb44b7417f8046233c010883f07821ecc24c81e103c623dc2db85b50c1633ac49484b70a2605340a58cd5117e0fb44b0897902fe35bc4d148bf931225bc6b7817f13b512de22c844f08aa240c47e804d1c96336469488bf096e2432494c1bd119d23de467883f07821ecc47b804d0096012448d88c119b223fe0de896091ef233c011882900e121fe289890a909b16dc03847b390ee21344d5899b105201341d08023029605340d9890519aa1ecc4c1486f8366241242dc0490f6701c42db860b06cd0f0641f88e3004212643d9844f08aa334c42d861f078234a42158e410c4d216e467802110a614640de897690a720cc010483b9ace10aa0a1c129028520ce28c885a8f6721fc419886f00421264467845905f2052c1778455029a0694725883b19aa367c1e083e5081a144c1158853041a1eca43fc02110de12644678459029611540a68829034e06f4725891519aa367c1e083e5081a03bc397487b8a2621f2438c8f703c61e32437c83f119e21340d3892490c3008c01488709087009c0118864907f233c0e0882e90631204281482981be036443a477d89c633da33bc1a311f1185630a84b68c2f052c0a68d328c2314644ac40218042233a048c3650c210086473892905ce0be410180210c2e19dc048877c8c5b0374382409188aa00e401a840d08b20fa431681e70f21020604080cf01211df630b882e8cef0b9c17c82031252008430b882f0c5a116401c83e903ce12ce01b84b300f20f343828e49019e037431a889e896712cc01b8e490c6a01dc6708704896700e401a84b3097a3472259c455096518b622c8829007200dc01a83e9052621940da8877097a18b433b83cd1a3919de22a840d0f2118b6430886505ce0bd422a887f050e10443be46178c2e218a314c0d9073618c230bc45907ce03640f3806b05ce0be410180ef0e09184622a8791088a1032259c4110f210ef617382f9040611641f380e90e090086494800900160b9c17c820308b2113c17782f508aa185c43d822b106206cc0e081bd0966008448589cb077a25ba259c2f508aa219443b886f077b127c2618d291085008622c8929089e115430b82f905de21ec1158831036607040de83bd07d20084004800b05ce080c25988e3089e115472e88ff12ba25e424f861f1a52331c1e0842a896712cc4c184911a760e6c2d4c62d0c220da2259c4b306b6079c26f84c3107e23f44ae849f092234ec24486290cee14942d4483f89860bd422a8cd91a5220fc24f8843891205fc299483f889e0dfc22a8431117e243420e8792877b002400582f508aa011448288fd0986127469484890a660ef448083ed15f920c617c82ef10f608ac227845908aa185c494800900160bd44748e57107e) (q (ReplayFast.packedGroup 6 0x34020b0c1610106218a456c5470505225e0bd889691570dbc1f548a790fa1d22451c2c11669227e0c482bf175d02fe05f801e9137041400f489783ae0c4c65d822f1b1607fc0b6808300c212dc0bc8d7b193a11f4449c253003d223e1898c9d195e0954244488b99ba0ca47134889845621dc1174885995e2bfc17f4881847e09143bc487f807a360a43ec31f108521ee0308d2890ef018469748758f5608f455f87ab0fb238bc439c189047a2c22438cce1151a2c6c0688abe81b7036c546486f84aa0bfa435c35d06be0f3a433c0ad02a9159623a84710ac9219605880af0ea1218e0af816100be03121bec03f06f914b6296848890c327f442d8b0890bf0f5c69883ce90b7016c0c9485386de0f8a426c36f088a104a423c26f05fd210e0578154907f11441f1483b83ae17320f7c17303dd05ee189817b106f075c0ff46318a1a143c24440cf819e18c2015c02b1b3120ce1938dc6905f00c46cc4829805e35ba0fbc03d03ed1ece1af8d148f1b305c2b485710ade30520c2c4a503091bce0228d768d8f0f2c6b5463380d218ca35ec0451a191a2e19983848d0f38840f5467b88be110c23446778c3a08940fe4655865a1662316c315021a150c141460f8b42183a308c45f0b4a11aa16dc123066e0aaa14fc22b045e020c6ee41fb89fa080a0c2c03d03f6061214ec29f05b60a7222ac4a503f206021dec3cb1a790bbe46a88e1072e2362166c4fd014105fe0098c1e80f3239c01ac079006a0ef40bf84b3004201a403c803502fe12cc01083bd00c20b340e088a713360fbc4d542cd80f200d41de817f09660084030893d111e0fbc4a0417f82fe251c0dd88f882ff07044374035806a20ba03cc513006a20bc0bf8079129e06f44b74079806a1844259882f02fe008403c806905de01841f982cc85df23fc49e42cd912606f4447417f85de126430884b30042000c0c18035105e144c6b386770c5a05fc1668563070e19ea177c2ef006a1844259882f00420194033805f0a2618b422a83f3127a069c48d4455911e069c44542ef8a3200d441782ef0986195203cc45500f2244222ac1a7035624da177c611096600840018d830932060c0098035105e0bbc17a8455055e1a1c28c86548d0f0be41778061032a144c117445582d6126417a845504f214cc70a44b3807a12ca308c0351066184428c890e8c2306cc308467785f20bbc6a18dfb1a5118fe725891111f2068441b461782520502259c4a503f6060201ac4b31196016c01a88cf00421a1c31f44b3806a234c0d288ce852712fc1b5403582761af41498d2919ca0be417781490932130c697819705a2144c26e803500fa33f41174293826204ec227845509660a4c24c83c510763492149c6bd09660d7c149861689671af42598cbd01ca0082259c6bd09661a2c03e807b029a19dc010468b893204c42278455027610a417c82ef05ea1a2a35ec131027601d402b805b00ba12cc227845508520be417782f509321a2e2898d6704660ad434588cb0d7a226c4d2899f132e084c14b841b0f4d1af647483f3114622cc20c82970a161e9a345c88111820fcc462468783f61b1a33bccff09fa027a30bce49128e19dc48844b785f20b9c0a680a1014600f40ff43c1806601fa149c14b029a0f0213bc277081d0246223843f071100d625b80eb0042000c0bf82e705f2080c01184b708b20f9c17788dd006a016c02e82290122321414988ab03ce1c12149c3ef1236082c38940918122223a01ac0210046052401a888f05261c4c05986f48527223c17c82ef045201a4048c3ef127900d6417802100060b9c17c8203012200d46c18292896f05fc17c82e70042080c02b80610042000c25b8c8510d512de4178021000612dc30b89091b06024230bc94b03d2185a25bc82f0042000c25b89110342185e47c8d83077912de4178035012105fe25b817f0c2d19ee33d81a7123e0fb448d467b92820fb449e465592b2069c499462d929e069c495462999ba189664783428c2f0be4177802100c208ac02b814901de031a30ac0691b2516ee694842a896f05fc17c82ef0042008c11784b700b603a430a85bb0e1e090437e84fd0e2516ee22c844f08aa052411d86f30166142c45644b782fe12dc41785bb0c2b223c4a083f1129d16ee0d3888b12560fc448f44b785f205fc177822f0046008422782f508aa052402c805d00e604ec03a8467085212dc24c8d67056a1bec38b87230e76357456844b780b612ce46788e30352232a1dec3bd1222070449243bd834e06bc4a3417f8a2a23ca048c0210006069c0d981c1120a249443b89c71aee01840348e55114e18a44cd403580460084001803500c20ef203cc1bd122900d66c18e4a804700844678863019e03644428057105d0086011807902fe0082011c14d029618540b68035003e233c03c863510c6037422c80230d7a0f940758654806b024446780350c2a008c03c8635006e06d444483ef1201024646780350c2a008c0b6814b029a0d7c00f8037036a232201ac0210c2a1164011816d0d7a0f9403c85130c6a233c43182f902960b9c0a68983096e0d7c00f8037006a07f448281e3012212cc3c683a9137512de45383ef133501e646e80230c2a05b40a5814d00f200dc00f835f0d0d01e646780230c2a189430b845902da1af41f282f905ce07f433d84b7099e) (ReplayFast.packedGroup 6 0x171c4534239847e08e43c548c3912e02ac3d545cb89f216522e3c30b011e07342e388c30b9523a66448654912f165c10a8315110316842c84215842a1efc0118881063a0c14433c89710ce17f244bc3210689171e18585c70bb6053c44b81ea8b970c2c140828302e603f42e548c384920cac13245ed86562bca108c323191217b41088264917307340f545cb8b96053a44bc0fd11d1085610a88068b2f225c2cb854301561ffa453c02301561e2a44bc597110b02ac403486799122bca2cbc2150a860c342d0890b10310856186859704290d1e1a3864c842b1efc1958865110a0cbc44b8239039a1dcc4a58867030e085244bc0230f4122163f7886511721dca2e5c5cb03d521d61998c8690e706e45da46b58ab22a522f2c8a7055d08562f282148c47289450981b914551166229840c822f22144ff8b0b035e2cc2079cca30685008e22c84fb022e02ac01182cf0a0e075c07984588a0f1eac0588874815b02b45c28df9147502b64ac81af03762dd2011c873015a045c22c858501561ad43588023022e02ac35886b508b202b42c28873019a188c65384fb112e362c25b85068c47045c311845890e70bac08b84590156218631687fe8c471f6429e82c30aaa2c545998561097e133459881a91615008e1288023024e3862056c117015a02ac31140ad822e257458a8861066e033405587ab0ebe02b44614861815625743d587d910c221ca4aec247047a1eaa079c31301e5241651e8bb703422e2a137c31304de24124acca150346288a08bc1170c1e116208bc95908b20bb41a584fb0626045c2c749599c3a11624a5c32d04a20ab448685510226346a4a3c5cf108525060d28a269253142c564491f8aa63752488ca81036a28823f5c5530fd5135e19684d6921f28bc51e81a91501243612882aa920b07d417f42cd859a07f2471cb09157e084c591421b8656086a468c8cb107a06fc42748cb907224e40e18948917f151c14048b98aaa3752459c0df1585188e3118313069e1eac35a823d11a22c54467886104a20bfc45982af099a065c030812b157e02b43af48b3962a2184032819709862c7c0dc8af702f2361a430c187032a218426181c3163d188e189834f0f560c4c1a786b5047a21cc4688b15119e2c243ec81ab04a20aac4fe8059023a188a453c4cd00c2065a201c40308b5223e44781b703562bd2447c9fb033e27e2442c885035a06ac5044885961a070c4fd45c5865637c210dc50b043632542ce445988b2201c16985c48047033411080c1029a01e4011801f09d2027425b45c58b8a11646d188068c470c4c17f88cb021233ea2e2c5c50ee611644038cb30c45135e0eb8229197602a428284d702a9188e3f787bf049e02b411e82c3117d171622c88070626165e199834e8aff08bc11484c90a13016c697450782f6143428786310b0e223a26bcc8b1c59116619e80aa82f713dc0bd421b8a1602c410d42d981fa252a14ec3050689093e48287ee83df169c59a416983ae0c5427d80f2822f09e40ff40ab848e0c8405582b7059e24342fe8c89022e370c3f2411791c602ac15b82cf064224342fe8c89062a13e42ca8543125102ae05588e3022e07bc1828321068a05a42ff41ef860a0c5419084f90b2a150c1a285fd191224a4190831504a20d142ff85c9122209fc19a85fd0b9e13e42ca85410a7a16140c086f3001600f416c845905fe22140e5819111720b6c453411781560c144718321068a17fc08b81698b920c1448881ee822f02ac18288e3022e094419083450bfe172418a84f90b2a1504488827f03021bcc01e83ea822f0c5427c85950a860c84165891f0bfe17242ee83050fd2243c0c48baf0aaa38e45e840ab848e246c471831509f6250405581d701e725640ff40ab89f60b3c15b83150642251c16b85fd0c02173c64485ed0b5e1f943da88330aaa062445988671bd2165c14e80ab049205a4079824f0a0e142408b85c512ba0a1c29a857f09ae1b3c311495d862a256613c85949283238c48d82cf194e150c15b8940929f15543f4494b811a053a4a3c2cb021a250619082d7127b17f464489299b861fa2108c2110b2d23ce16b85fd19120c846e148b3916617f245cc08f0bfa17fc13285c90bba092448888b903d5238e182832111c61e8412283450bfa17fc64485c91be2244441388250b3210ec2aa87ef059e185a471c5a711e60c1449487bf126e238c3f7493786420b04499c555125738f41a14929860a0c8411f83450bfa173c64488671be21dcc41381250b3215442aa87ef04a20b3c5d6492589fa080248fc2d7068a0b04181878492370b2c58a4915811e2a320f7c5dd062a20643ca8543011e07ba488c0fd021a053c047879a921f0c543bc808f029e1ee407e854303df165414284e903dd2436182833e921713e42c9490989fa07fa482c1890f7d240e2d38b26920310ec20948b38642155445948ff807e103247ec13502bd23de32a8db502a523a60b98284912705c444948e79c5a33340aa48e391ea0882470c5050a39081e090820691a7015c03f48cb86260bfc13f817919f5231608d83fc9187031c55f48b38bda17840c482bf116523060a3814100b201fa108c2dd04220a62060c14b04a6327205fc0c1017d22fe5678e2f175d22e60b9827e865302b419481548b97177c2e548b39bd20b7410a486382f2)))) (q (q (ReplayFast.packedGroup 6 0x377a211c57b0ac6108c4cc49738b0a15a46cb8973080a2aba459c8b31b41377e20285469bbb154c3d34dc79b8e26041d589a89b9b25a41d189629b8f0ebc1da897e9b7326dc2b889669b6b263c2b8895e9b5736ac1cf83ab12f536ae4ca839912fd35e66bc89689b5336a41cc83a3130136a64cc83af12f536662338d069b2f15c42b789689b2711c42af4d878b12161c0b5835d095612224bac57b0ade25d26bcc571138935de1f689670af626a468f89b2953b079454e484780b6211a506c517141a127c50283ed1406130426e4af591ee06ec0d78af48b2f17442cb49b5858226d235ac2790d6934ee0cf8bb699f312ec67c45a9805a16a469d4c0f95fa303c56dc26715b535be57c8b0b034227fa1e0c3e10781273e4e782d69ad709441678dde9abb0c3c5ce4d49862216844854d4382ea2bf25e5c4c1071113ce163860489cf13cc27344ff89fe14fc2ca48c5865a055a299c195032611c46d4410185a2040217cc1071189096e12d853285cf0be403c84e905ce080a013c02715f90a7e4bb829e8d0f0c1c3434bb9864e37322fcc3270bf104661ac81188f4b0c9c3d24a4d949a0eac5394bb18502354c13f4a3f85c20aba4f7c00d0006029206bc10501ad25064a08bb9034e28fa4a0c1bd128106ae5198bb103562f2a459c40505050f860068003013d0df6267848881ab0f841be40d381aa034c45989ee9a4305ac6904863862607fc431820291a308ec30241c3815a070c4a48839035e244a465c8d1119534f64fe8b1f035e2c22699c3b3185534c627d899a91a323440de81c112d534860b781fe9a37129428143ff9b420faa06bc3ff01ad32467178b8d1b2d2ade0f281e3156d2e3e20085c696f3126c24f8280963712741bd4831991e1b4206dc3151c8a165206cc0d901b509561298254880711d4418425585ee09542014b118132007a08fc4a51a9d035e129811e81a7035406980d714092a461898282913700ec44d4a1b988a31841d38a648e97128c1ba437d89460df23a0c7410e95279e5608b2d01a22a3a486c05d108f00dc03f40d5957e035458d4623863e3242139c03711a5070e1398846836f06dc0e1890d034606ec31141c3836e070c0d68622921b285c0d78b76836f24344f3819f036e188a4f3cbbd03422912486cb8f16f206ac50d40d9921a2a4406c8a04921b037406f89e6850f0bcc172828681b72c6c06d89fc8eeb094c08280fa80bf017c030890c8e1f067c57b46fd8dfa1c3a105c20f04162c42387cd1b0eea090c38746fd848e1bf2557c47b08e2151a45fc16b02e2121c23c88be8e971d2c11a8742915b2abc0f48b8286470c8c6f44741847609043a045c78b8e22b237ec23b04821bf268dc23d046a1c0a473cc890b9e075c19a88e68c0b0c843028df09a2b0aec6f34d0d8de63894682cd1307d533fe1258cbc98e312a42a448c38aee31c2002c005118514b6650852d08b501960c9885b00ca04f2676c2d106a9339e08a80fe99cb0aec1958de699c306bc5db4897866a225a1f4cdb91c4a344c35e8db707d1334e0ba8b06999f36e4712858e8573044c15c4ccd86020c0c3bf426d81fa09b2663c4cb19d932f60e6830705bd2b461838ad084db17a41364cb3862e0bfa654c7c1060a24ca651c25905593276125826a992b0c846544533880214ca646c015000e0282642c5cf1912239a60fc3010ab1305e1258210982b00cc0504bb584ae0aba5d6c30f06a508462aa8210939f273c2fe45598642156259ac4f90b192c8e2fe8c891be12b462aa8ad095ff11846904af38b9e32240aa8e2d015214141194ad1864e0af412586551baa17e432480a9039617c46ff8228950314dc29c846e938f1304244499f8a6a271a419c5291c8615822f2c3330c1d14be297899e8ab30b1c1a14101824618f207fc3270ab23414419400181fe040400042db96f6048c2f282da947712944e54a27831e08a2511c25705fd284e24f818293b704741fe49cf8b9e05524e5c0370305225e2e78c89112e0bcc47349c782e609aa4ddc5511a4126e62618876936b0c6c1a148e7865a239a4d5c4710a9126960228d78933f001c12e488589361522162c8850f820b143ec488585760afc3e24861840607fc35ac03d1b21085622583e4815700f401d827e8047085444289af0046094405582cf10c1008e4cf89a5042a26ac19c8023070a02ac40185630fb226d435a47eb8aaa1faa4dac08f0f15035606a89fc91d323a42fe49af8662183a4d5c9a5133e02ac3af87d90aaa37540548870934b008c06680a3133e02ac44283150b96150c3ff49a3865a054a4cdc3150a8616520aac32d02a9221644282d313350fa61f484510821266e4cd888492cb259401b827e933f0b4c4cdc215132f0c3463f40e181c60fc40704993893e126c1424933864224ca4c4c3491b89260e12382430f1525f628280a9045910e621c83f912f30dbc206497782de05b4115496f9c5a0cb4646496584fe171c0c0496187f210e41b7840a92b3252c032822890df161c437494b845e08a4283c4c91a5d085610a82cf0a0d23de50489fb034627e2461c0030189141e46180ab0a0d230e16982148c37186c20f46d186060d12366c6cd0da2007a453c5c71b5609fa44bc32d0b9e322447b45c784fe12a414145978c9a167211cc32d1085085644b8597042a230c0118239062a) (ReplayFast.packedGroup 6 0x12242548857046715a42ba88591c32212a109c4e911c1058e4d080370a0a011c17d844d05e2211c469807f123a2274119805904261c440b180af0e99083e01488da83f706a4466402d805226544e389ad005a00a44ca89c7135a0d7c2c4845705fa11340b584a9198e37fc6dc40558b12161468d402d936615a42ba89b71c3226a2014c8df091a16242c3816b005200b424f84bd0912002c6c1851300160bec174851704060fbc45b863503f620b442e404d8a2a23d2016c02d00520dfc026894910f20fbc4548635124e069c0d2884f12d603941e78272809b00a4016804d07de0da444881c1037e20ac44a8d4706ae22d42b488b0809b0dfc31a804d007a083c48981c1037e20d402a8916841f00f41bf81af035206b441c893900ab015c0728828809b21b40d48868805b00a43d3804d00aa0fbc0238587129a25244488491005a18d4304891319d606bc0d68cf9107224e420a83571a8a33ca02ac04d0f4e0fbc014804701ba0154671860d0bee0fda02ac587139222a4248802d0c6a18244938ceb19f210542a98d4513a501360148515094a00a4026893500aa06bc4b94055926a256c0d4884f008e06a40d2896b06ae09dc4e8820f117601544e94369915222440d4888c809b18d41f788b6805312342c4858502d60fb401489d7094a140c4a883ef115e013442a8369139a06fc0d48971125a0d5c6a389dc86d314644f0404d86fe161c2268453038206f40d389cd12e224b466c84c310f610c44638e1713be1074365402987da1e9c023849110922154026802906d2184c2dc895101be01c2424c4e907da123428e82fb05d236bc1f788af0406210601b882d81ca34023d3c7a7130a20b44c38519132120b64bf882d07da262a416c82d09d21e9c4c2849f0b120bec2c382e902d612f4244800b0302080c3d38985093e05ac2c38589097a12240058183030218d448c848d05f624ec0d3884101ca218a416c97f07de22623d3c93b037e07040d4895f1082246402d8d290f4d20a603f83cf82760f3a3d3c98d131d12b61f689cc88b327246af8b6a805b00b41b44055930a20a430480c919d61e9c25684cd098a249c4e6805519f2105422c85628f4f161c2af8561082a0a9c67c892688b30a2c0c6c50b03190586254816084ef01046ce420f93aa15a44f241618b0e161413e816083f724d40d3895a82c311642a340478726083c0b0861d008e07ec1d0839b12fd07ee42483951081011e107839302c2187402388451bf225ea0b0c277041e011c17d82e9089a0bc424686f31b0e130c25e81fb1bb208ac0b080c711b61e9c42483ef10551e9e1d088de891b115c210c3e509660f8a0fdc45703f61bcc1f241fb85f60ba40fd427791ca011c1078cef10920e9c4ca420f808e00dc1078a13134a09dc6d5899c84ef083c4d280371426011c6d5882c841f011c1078dab13020bc421080570026161c174858505ee239409d8139093e0d3c14185470886341c4d38931110d083e1c982e905ee36840868277041e250c1ce894502761232107c42100b60d941c984ab1b0e09dc4418da100ae01643d3820e910724841ce89230276229a107c39305e20bec11482f7110622841ce839f114a239409d8d67087612f4155820e8f4f09dc6c3836507de0fcc4d884bd11ca06b43d34277808e10846c38057132a227413b899d097a0fc44d049318b12161c0b588e5093e122425e83f311d509de210804700b624740d68963027609da453c2e905ee248c48c813909191e9e17482f704ee04ec09c895f091b347c1414277808e0e4c2298da91b9a36841ab8276841f083c44681a51129083e2468917126224b420e828f041e1e9a246c3f3034a25c2210c037008e10841ae847708fa060c1c982e905ee26046d5848d1a3a2674416c985072a26b2210c2e905ee10844cc8e25134910861c9803700fe108400a804705d20bdc0b58981027204ec4168e09114e05f2416c0370726011c22b82fb00fe10844c0813b02660bc404580b7105a32446da88d7072a236a6dac94312ce06944904421806e0bdc229816b003e10844ccc393006e01fc02382fb05d2389c4c0c9811b6a26641ca89a89b6b0ea41cb8994930325ec4bf839d130120b617d82e902fa060c2528202884304cc09c80fa808f011c210882d1c4238bc6e3813b193e36d2717c393084220b448682fb05d2389e3798dd90c39389668f848c8843011c4e38421130a37ee4e3816b09560df46c6c92712e7069c4a44421808e0ee41dd84211b0e36342b8856912e637fc4d94d8d889a0d7c0b5858908ae0bf42558cc7136d10862c38981131a10844c7498d8ae215a44af8dff131927764ef856913b920b60b58047108212ac226835f0b12115c17e8cc710b2271c4278849072636841da884b080a12be2b48856808f388402383ab095d175e41a81a9107112be0b5837d128606a4490448d827201a609d8282808f38841d783b3072612a42528471091a0d641448d8d008e019c034805d105a20d4425885110ae20ac2578dfb10aa137c10981671c3221620b3c1670a4e0a5c23785d70319388647289c782d6127c4e3437d8b12161c1af837c9c33161c210c4cb0842157a70ac56916d537fe2c3858504f231c26fdc58905f60bc42638dad045214426fcc3ad1329271e2c4858706be271a6efc5771365365e25585870b0a)) (q (ReplayFast.packedGroup 6 0x3b200ec0291af5006618b8dda802705d41208b7e80171bbc1ae800b003a006400986cc88af0734059888a88a70b2457c443189f620da203c321080d0a5e14b8c06884f2c4c5078423834e2c9220dc4d9167a2d1c1cd8a08882f27fc594839b1655101e1808b230ab10fde12582bd19cd0fbe18b84fb0b1d0f3e4478d6e86c30cbc5d6435d86c20d7471f42fd8596234213bc46d0b3e0bf428b84671a06117413b866d0dce154c5ad8b6f07e2375217ec46d0b3e21ac17e86c4878f06b457143918496339a1becbe5170207a4555436986720e121b1c1e315710bbe59d8b450736281a150c45f0cc60fbc1f6896e84e70d7c1ae827306c60a8417788d9072a0a8a1b1c35f11b60e641b488e485430a841b0836305fa118c22d42fd86be0da402342a184e60d7c5a882fd072e0a8c5b2427385420d7c1ae88d716822cdc46a839d04e62cea1b4c39308fa11dc26e42fd86be0d745a0839516a10bde17b8a49073a292a17bc3a9072e2962178cc890bd90a8e46e88df04e62d72150c35d167109de23e84850abd09ce2318ca084670c841a141ab928206aa109c3b7074a3082107c2a30541070e1fc840c8373117c23441af8a8635aa023c04716be2d4c1cf8b44835b06b4570841b169d06b620c841715cd058e1f78aca82c310346fe840e81bb03740b08cb71661058665a81bf0ae62c9206ecb5f163a06fc597406996aa06e459640558c3a026c3794047808e2d541d18b42808f0ed41ce8b46805b00b458f81b9162900b60da81b1166100a6023802d135200a46c389a500d2259c13c89b30aea15ac02a40698ae615ec02ac9b7097e26b2023c047005a01544d64047808e00a44d282e905ee0f1c2fa88b280ab011c01689671bbe365c0144047805a00a46c389a504f2011c2668cf10052361c02384c3005a26b2023c02d0052361c37989431242011c4d684bd078e187427e851f0276069c5064047808e00b401489b7134a09e42b489b2808f00a46c384bf005a250c49081a9135900b601489a505d20bdc016804700aa347c203806880ab058406e85630052361c0b084c500aa134c4d285211b4606ba06ec0291b0e058426284cb01ba0154016844d08a610a42ae816312c60fb44b841638af615dc2118d771381058602a80dd12ea01546bc80dd808e00b401484ab08a60d5c0b0404780523694255802d0792011c37980dd09fa26fa06ec0290956369402a80470de6161c2c285470aea13f44ec4055805a00a402a83cb11c901560168e21008e00a46c389a50de618746d08055021a0ba422682f708a60a0c68f80dd097e109c27e845912da15cc4df40dd92d625244de81a5124e13342b989d280ab00a46d0802d0956114c1ab82770276103a016c029005a015406e8dfb0052361c4ce84c30359037602a802d01ba070449f40dd8052269402a816b09560df426980dc80ab00a44d2805504f200b44228857138e08cc4274055805a00a4255816b00aa21144e3837d0bae213a02ac02d005201546fd893f037a258a02ac4d3119500b60148d87005a13342c4835d0b0e12ac67b84c300aa12b41f689df0ae225c202ac029134a09e40168d87098623940148d87005a13342c4835d0b0e12ac67b83ed13b900b60148d8700aa00b44a484bd07da2542016c0291b0e01540e18163097a00b20b1c1a702c5070e42784bd0385015602a81c309a600a406e89a482c70fb4496405589a600a44d280dd0052361c26289a510b215c441e8279095d011e0238163041e213c41c805502c600a427484ab06ba16242c38cf70a39083e0b180290de613a417d82e90406361c10982730992083c4ce893f03522472107c27300521bcc27482fb05d2080c1078d870992058c1f7836884e713a40b1851c841f00a44d2804506ba0bdc229816b041d084e01486f3077e243404d861c841f015c072808319fa3354103889b01f5058e01486f309d20bec1748203008e361c4e384bd041e0f2c363809b04e6058c1f783ed115d083e42281c387da21520d7c44d1b3106b649f81a71239058613b840e81bb01ac17d82fd05e2232c0e081c2808f13a40148d87008e271c263851c808f011c47583ed11b5011e0148d87097a13240234029841e271c472816b041e03741be84a91a6e271c014806b0382254c46582a712ad0376014820f138e011e6c681af0382244a016c1a7124d00a6016848d00520bec1748047138e21146d78161040606b44d0884101b906b628b89a682c300a44e38519134d011e023820e81bb0fc444e404782d606b406e804710a212941be85d680ab06a441a4047808e0d7c246858702d6058410985750ade27644f180550996385a109c35f0b12115c17e844d02d626fc4e184a50ad2331c4e24047891a011c17882f70786327c1e781331a6e22f43ed88cd052e23c206ec1ad06be00b424680470b120bec2c382f102d6272442784b3094a21e41be84891292249c26380dd139a08ac10687af00fa1c4a0d6c21311ca0bc417b81ad1a6e0e441e7cc9f026604ec1574391835a0e440b5837d095223b21c8c1ad00ba133c1c883cf0aea25140df8968879f1134229861f0b7506b6274835f091a011c2c4858702d614742638489095206b449783cf0aea248a1e7c453078604e42088808835b06a40d68953127215d409d89448427084c1af85890b0e05ac4278855098e) (q (ReplayFast.packedGroup 6 0x1ada0d2c04d08ee11f40d2465b84761a4223ec4fd08f9195e2c28cb288fb08ec34441a588ee13ec35b404d88ee0694026847c8907004435b404d88ee05b42548699009a0bea23ec6b702d602820d2c47702d6091c0d280a10cad0696182816b069a06940508668834b05b40b5843106a60b8415b81a503623484242851916f911de00d86750cfe08ec328866f003619d41a683050cb605b4165835386a6391a218c16d02de08ac114850508ed08362238d028417082c106420582da11f41028bb703462fd2102c19d036a2f22062c16d02d612340ce81b3144900d601a801a818713ec6904011818619e4008816b014203340048017013e1ac433e82451229028618b84308023033400480170142030c00880b10d19004610280cd0022005c2418671018a2a1a241c205019a120c23f801102d6005c27c80c5158e2aec54381e90a2224a4337420582de05ac18b84fb04091a661988034841b2af4564820d157d1a4e0b6816b15322a940cf8aa88cff091c121867485df05b40b885510aaa154c34e86ad02520cd415a40c38b3e0bbc0668011002e11ac22f80c28cf30bbc0b7816b062207f400d42ef819a002400b80a1813e0bbc05040219a42146401046319c7618c2338c08f0cf11976047882a8c6319fc190848708fe157c0b681710c620adc16382b1055a044c17083370ce2197434c8df11916268a338c17102d619c2318c3210c621b8a341c3210c6119fe1908683046617f4644867e8d070b0435246818886340a33fcdf11b8a1a821a9c5fd0b9e32241a9467384821812338c27f021a22fa2f3cdc108cd0f3e3be8a930e9a1c44544435382aa25f4716434d82da05bc19c882883f7023c0a7401b83f60b4c0b5801b05c207ec0b8827f050211e42438e1d021a151a186c16d02d62e2c69d8bd28577155415e824b197a17bc6f441fb83f6006c198832f06320c3433786810d060c1c1258175057609ac2f38c891b861a0a186c01b065e0d4c349830d06990d4e243801b065e11fc2b083191a2a19c42aa823516490d360b5867302ea08d45c5430d80360cbc18c8d150b421a920fdc53500360b84440801b06620cbc33f869b0d4a1a44055c307039a17e200dc01b0156161437540ab80360ba42d28352804305b40b58021129223ec0d18912804305b40b581fb0156241a00dc00902de00440b8801700360c4417f80211a92029200dc34d079e006c186813708fe11e40b6848702d604ec2a486dd08260dac674401b8cfe006c0b7817105fe05ac46481e5119d0f3e33f834f061a05b40b7816b090a0d5428b822b0d361a440ba823505922dfa1a6c01b069a0f3a415c16d02d62a944f581a115310f3e0b6816b0cfe24140f28a21034e2df21a6c16f02e20d3417f816b02da18fa1a6c34d02d605b41e7427384e602b2414c0bd0451006e03c801b195d11f60b6816b08f9006e186801a8fb712343d7ca3103422eba00dc16d02de05ac67487af0ce2006c5818af70a2608d41158680803719c40b5816d19d200240b7801b0fb606740f18235161e2a2c3408513053d1f6e0b5816d19d22c8428c8b268f5f05ac0b68ce902de19fc0ba8b0315ee144c11a822b0d21030e0618870806b05bc0b8830f1a4200d417f42ef8a020c5c69042cd861e00240b7816b002e0b34690421384260bba3d3caf511ee2c340d08b008e230794546470f8e1e1c423bec74d1606078c590474d83d2079c57b42ab85c20aaa389c16d161205ac57b816d19d2002400881a113fa04c409d807f1ae6355c56f8b1d072604dc58c8b1700a21064569849702311c460b6816b15f22c2c0ce8b148e1f05b40b5870f16111bbe2608d3e8dcf155439146d180461cb2366c22f12ee02fa006c00d00060282365c3331c61189631281528d8b094416782828c830ce432044e783be139a336c339017a056a331cc8f19b913ce18084f28c6f08dc31b463989363312318cdf106930d24119455983ae33241148cad0ab207f22c8c0af139d07e618a859080f707d40fc82fe807701ec03a801e8017020c01d800a89cb1bcc08f83ea87bb018c1c540f5823a049c2b5408589ca02141ee400b801603d206dc00b01b5187e0058892840f002c10340bf801602fa14fc00b053d184e0058e168bef002c318410b8016042a277c00b09dd07c600581f08beb002c72245d7801638222ddc00b19f512260058cda85ef002c244401f8016007a109c2f70762084a2dcc03906ed16a65c682af0325163e2a58d09081915de26185088ae300a447d40ab836a0674493405f80160cd40eb8251044203040a682e70156007c02f8a268ad7002c04a8b108ab3002c252877c8a071fe43e584071039131e69e84c71412069c58644c7838206a44fd44c58bda322c66e44bf859e363a25ec2cb048e0b5a20ec41d168912be18289b4895b02f45bd449196b212445a144ab867236ea119c3050465082e054820a89530cc465d420b8416238a242c639090a06c40da819d17791216242819f10e512461f98ac286bf07a40f18bea854712442d442a185a2191213bc0af123d09ce0d9819d036a28aa005c00b04ee0a8c0058277088e0a842cf82730d890a860058277088e11ac1af827305422d42246cb7716fe069c50b4485975e068c5e7447d97162ea40d48b7c88ef02a44b742fb80520bec17481fe88b30904368435d80fa) (ReplayFast.packedGroup 6 0x8600485f4803f00242eb401b8012122200bc00905ed004600f8009801208c4008870e801305b40b58011090a068c00b80090036146469040098012005c0b58011034611e4243817104fe0a0408685470b421aaa00bc2e105d200d400b83150d6d005e17082e9006a002634a800902da05ac008848508fe11e426e807d0592014a004c0110012005c1668652802f004400482cd090500260048017003619d404f86530486023c3494011834611fc23c800902de05ac00b802100220a7c28c84dd0b9a009404f802b07960fac35481a3053e11fc28c801102d605bc2e68009002e009404f847909ba00ac1e583eb04622a340de86710e0900ae008816b02de068c14f85190b9a0094010802b0012005c04f86750ca6090c32e402b84620682012c16d02d611fc23c8011053e137403e863f02de068c28c85cd059e00840048487002e03b407780a5009600942c283150b9632bc2b0827b009a04fc0ac833b034200ac11882ee809b068c14f8021002211fc23c84dd00fa03bc28c801702d605bc2e68009014a012c355847f08f2004414f84dd0866005c0b5816f034614642e6800900fa03bc05282b70042012c01283150b9614d4066816309a608c4182863a8097043422282f0804b1adc31886d8802300840088231009a08d4342824303c208141a6865f03ee0b52010c1a300360c3c01080248023004415186b6804b068c1a580348023004415181a30b42194c137816b061a0a8c0d185a10d2a030c33a817515b205b45ba82d50516004423f8479015a285428b84dd009600945c3839300e212d42da80c903190c3609b81a085e3214c228897885470a8c0d0c16d02d62bdc58481a113f90a8e19e82d5051609bc389429f82d605b467441f58a16115a0d1c1a303e909be23f847902da05ac03e84dd19d108c6120804c844706cc517421f834e2882102c01b0ca6090432841f583ea006c0f0804d164d07d60fa804d04821ada0fbc335086107d60b6816b120a0c341028bb7171611fc23c84dd06d60e4c1e683c517ba2fcc5f3882f09761824675838302622baa0dec16b079d068e061800902d6005c5938b07009a078c0f28a9716da13e405241998aae00720b1c3210ca60cb4195865f069a1a120a9c45f1a2104661188119178e068453d41198376068c51640df85e217f2067c06f0702286202dcc890b9e016c0a940c58aaa0072040c5530039016e700865480af0fe421b842a80a705b40b5848d018a1eba020c6f30082104a027c52109c6148a024c43d1a3100ce0bc861e803b00ac5b38057167e00741d58b5a803b00cc00e8a0e806700ac3348b66803b00ac5b3869900922dac0198b1300b6170c5b7802b16ce23bc47884a5006e047c5928183003a11540fa81bf099e2ccc5a7826f041e0fcc42d8223159501260158b6700ae2cfc59281c1035206d40df8a0f16262c145998049152a033c1518acb0c6a2dba024c35716e201240158b6711de23c40fb819916de19fc5a783c30ae901265928049141e00ac1de404980562d9c34c804900562d9c02b8b25037e15ec5998b6306ae04c409b81ad082610b4406404982c600ce015868d16cd00ae0158a0f16b635c43448b4e8057108c5ad802b009200cc0de404996b6283c06f8b24806700ac5078cd915ce012402b8b3f075a109c56b802f00e216dc305805706ce2cfa015c057167e109c56b802f11de0f7c5828033009e2c945658a9516b6015c59f81e3010216f40d8860d166600ac09d83a916c5013e02d863516de2d6c1f6837e8067015c59f88ef07be2c1424b805b1cb2130c28483350516109c56b8033009e18d410f80e5053e35cc6b08b4f07260f3408e8b6315ce014c08c404f9596016c5ad8691009e0dfe69c8b4e809f2b9c0278057167e23bc1ef8b05092e130c284828b084e2b5c1bf839502322d8c09d869c823306b408c469191de0f7c5828cd90d35109e35084270d42367c3488b048d431a740deca0f037a2cca34ec8ef07be2c1434dcb3303622c9234ccb05036a2c920dec1bd16491a460d98b248d1b06a4592466983822c922bac57516c5109e09b8a0e80af015c592416399962c4a02bc05716ce109c0b1857b837e19a20b1c05716ce109c5b1857b160a058c1ab868c82c7058c5b3468d8aea2dc2213c427141d170e28a8b728af7015c0da8b66884f015c1dec1c116cd058e2bd8b6280af2c9402b8b4f077a283c6cd869080af2d6c0b185c300ae0184213442388462c4a334c13b1665170e59285c3160a1a3450788ef0cd21a460d38b128d1b0ef45a7867f19622dba2e1c68d16262c942e181b3141d1a360ce8b248d130fb45b7851716e519fe1f68b5a8af715ec59942d98896112466f82d912f119f624d84990b1919e613c8d908127024c2eb810b13b5052e0a585d705cd07f60fe8e468cdf26941f54559887e04e45d2855e80d301a457e435f866a075c114818f0b0a0c5c1af85d70296288a1afc3170b0a0cd40eb82e719ae156203dc35f155900a6014807a86db00bc1b64669805235f224fc30f173506be18a81ae87bf00a46c2408587be021217ac49f1395095617a82548cb70b04479426f805209ba23ec32b192d11de197860e83fb225c2fe40c3862e030a0d2c09b1249013623b804d061e348427d82cd02de05ac18781fd01361b4a026c04d08ee069469083170cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x12a60158592894f262460f4347868e37c2252c3090bf10d2e2aa834a893f0c5c2ca899b10c112666168c610762299a1a6c1d7066a0d3224ac3d709820f42246c1dd0021122611a88b8890f07fc4cf859482d30bcc172828280bf16140b4805e890702f44ac866c88ff158c0404479803e0d5a237c0b701760042234c5a106220fbc27d82030d6a07fa230c6f31b6e103222bc32b19fd0e4e176860e822b010c1c940078006001a060c5190181040e1928114805f00bc081405b80a2016a1abc31706ad0db624a836c887b0c7c312405b8972016a02fc31300bd10c618b84fb0b2910ae1818636884f007c07543cb80f20f2c17344238f1a31ea209c1bb17150fce2ad8ca287bf187433b81fe879f07040d38bc8879b07040d98ba884c7098c56d43bd83220ef2003c00706d50f2e27484b6878b0bcc07d85ba878711d465c43bd8aba0ac21c9cacd1aa616521c6cccb071a0ac21c1c1d7061e37bc65f437f8a42013c28841a993da06a44f4437987760ebc52541f7824a11840fb8d1686eb00e456643718ada31d21b5c25d08f634ba1b3c251056905fe2ae855b02fd0d7e190832b0f490d6e1b8840a86b304a425f435789f632b21a6c2570cad0a7616183228447183c27d85a107de0bb40ff835504f221820bdc22316f903ce06285a101c3031407080f302f637d427c859f0b1a053c236846b0896381c1f183e11a3e33f4069417b818a054c07040f381c2053c0628df5053a028c2cf8a9681c3200c062814f00461f4440e80e103461dba070c0230fa20c040bd87bb04721e741228321011e0b1c60f80f3192a17fc30180fd0bba17a42df882301c20d3429a81750d0d0d36426806f102505ee01187d1060205ea0b6c8ab10a60bc41f0816c8473329c050831709f232b401e809d1b2103160a78239018a090c3cf40c5869a0c3c5ce80c4869b08e40a7824710090d2e47484ae847f15543eb4239904e08fc32282d10189068e11c85cf034508fe413814f100a08fc6eb80c48693062410d434582ce13b217dc5551bb90b6e2aa87e2853b023c3c9423f8ee20c8416d829c82cf18ac11f405b80b6059a177c05b1501000602d8000847f016c2d5420f80b611ba0bdc31d047e219a060c4e900f21264187849f03ae181c25484f1098621dc00b8587041d027619c814909fa0c4c0eb817b1b1621bc17d809d0096030436640c5818a1fb216dc9470bf906e612882da80a70ce4320815f0236014a0a7c14f0df21cec39e86cb0e4e117c2cf82ef0e2a0ce46eb81b911fa228c39042ef8e7a1cec6fa8709029e1be4365872705d30c8418185ed046e16c2151c31f046e20c466e414f829e131438a414f8546053a110c1d7066a088426b886f05f6064402642a385de1c9c15182410e11053e174871b065a0c2439d83490e4e0d142fe87370e7a0cb4644859b0a0a167c39884f91216139c28d82e105ca053c2618af286930bdc39d430d999e334a17bc5a5164d0bbe4d7873c818b158c06242e98e761cf418a859f12161cc2151c73b1bea1cf20d0c4a706e9053e00d858c80b7053c0d086b3060a0c8402d82b7054618941198c95022617f428285cf191205547078df1015215442aa86e10db61bb436786a3087610b466e868f059b32640128cca8547016c15b814f03420a8c359405b829e068435982cb00b60a8e15185fd04650a8e0a7866703421acc1908c891c1e37c42a885550dc21b6c351812915fd016e0a781a10d660b2c18283210c4a08cc64a81130bfa14146448e0f1be215442aa86e10db61bb436786a30876016c2168ccb0c2a133c4b084e700350a7e1a48e0e8343053c3768d490d9d045618281150c49066603e80ee82e30be40b7807102b505be05c80b5002104ae05c812a829f06640d0814f0d7205c41ad819902de0a2c353414f8c2206841ad82a3086a0a7c0a78664853f18446a4829e854705bc35d8d490d850a7e0d0816f06b61b0c335828b886a053a0d0c1a10dae06840cc86af0503110c0b541a1887e068213fc45d1a2109ee71683f102a906860b5819908ba07c435c419f8b4611a20ccc27b034238ec0cc8321033e05bc1ac835b0dca13e42cf858d16a22d0469185d30a4509ee71d81990642067c236859f0dc906860cc8321033e1b2422e843f03e21b520ccc16f033210cc21f81a10d8106660b7846708ba1b0420381990d2e1a7c35f81af0d8509be2cf80a680af117402b4231806a00441b9840c840f00fc2ea420587120e2c238800306f1067e21a819e83ef10a4265828883e3167c2344199851606620dec5630039068e2fe8c1e82df111c0b7820d1be619aa0d0c321033d06662b18198833f0d6c2a9861b1be106362d28bac82e3054c330416f82de111c6f9416f82de0cb422e86e5088e383432685d11086196403e8171015203b20b8c32d08da383432685d10c9e16cc0ab8113028a169415b82330d7105be2a786de82db0f6c01a416b8b4a11b20b1c44708d9053e2a9841f0c32192470640f381e6053a0acc0630c4d01ee55b807a8297067c0d88bb282171b443e340f583ba022a004c00906bd024e004809281b700240a5400b8012002a01dc0090075032600480f480bf002402f40c3801215aa05fc00901b5027e004852c80e300241034053801202fa026c0090c25012e00485f6806b0024085402b801213ba012c00903e1) (ReplayFast.packedGroup 6 0x7d618a890a82030b440918b9d02020b8c2d441ed88f626aa0f5c53104b9076e0c482ee8353154c11f41a7818603ba0c7c09b09fa0ffc0d241718ac60bec00e407181360c4c27e807082bb137c1a240df813613f433781a481af032408380c2817306a40d381c1154d02d621d8616816704745da402181260082055c2e31ad9024e04983790931024e1d483b5076e293a022ca6714360e8c52c4021949a2992009c74902ea1d52004c013062e13ec0048ca7034a37640ed8d89008a34c401082791b42136c60984c900fa045a022c0130012069427d8d89008a3644653400980260c5c111800880e30804101817905da0764038815f02b6112405c81050789002600980091a622062004c01309f6024c050817300120b1424180b30f8a1f643af855506120c9c12580ab0ca902ce3f287cb002610c429a83010aaa32743218e0e8013002405d847901b60d32049c01309f6024c1af8819093e072c05987ab0f8a1f64184855504960c8a059c01309f6206424f81d905da0bcc049831701661d9c17c8171016a000c00f40b584060bb41c284b48127004c27d8819093e0bcc17681d9016a1d9c0958092816b1fe4059c15105961ed4182831c81570424323404b8b420d541c984688027004c05584f91336012c3cd40ad865a073428580b305be0a4410e404b8156012c0098315015a12d406b815d02de01dc04c80ee8097004c05584f9133635243ff830b002602ac05a80df009624dc3ac404b859e04a402582e90ea1037e00980ab09f2266c06f834b0fd1037e00980ab09f2266c1678129009613143dc404b862a172c29e854109f2012c1de80bf89ce02fa05ac013015613e44cd876b002602ac27c899b1046154c165823681571e5400980ab0b42386a055c0ab0ff102b61288b7b024604ac16780b5020a02b2055c0ab05d21ed42568368815702ac3fc40ad92ca04f2055c76701560d2c3f240ab802606bc40c401380261dfc05585a106220d543078dcb173a0adc18c87791bce1e12055c0130efe1e2c180879501560c843cd80250f3a154c17e8df10ef21924256866d0be20ae43c240ab80261e543bf878b058e0c043a484a7183e12fc11b8c950f0a17f409485510a0a173c0aa80a90f3610ec21684c5059a1de2009c013015635243e540ab83d6004c18587c50f9602ac3aa8025059609aa055c0130f8a02ac1628ca88157004c0f587c50f9613143d1830b059610f41a98113031e041c2674013802616841888d490c1e372c5ce831901560aec3da40ab8b4238cc27485e5060e1d643d481cd02ea08d40f682170bb5004e05682c501be004c3ec824b060e0c9c2aa80ab0f5619b4089824d0535009621d83f9004a07da06fc0ad058a07ac009875f0fb20c9412580df09f215542cc8ce70c92200c2f8843b07f2009414c835b030e0b54155848502ea359c5c840df8ff2004e05680df09f20b1416a82ab0025037e25387e4815b07ac05684ad16f6048c096812b0152041c26780df0f6a08d440181cd0aa611f206fc4bb0f6902b606f81eb03ea1eac19a826509f205d415182ab015a0ff422b80c9020e0dcc05d818f045a08a4286850f05ca006c2e5445795fa13e41f588ab0fe6136454f85171a5a2a841f68a9a87fb2bf427c808d03ce0fac45587f309b22e8c28b8d2d17560fb45cc42ab8d7a3412151c58d0a3e14fc29d804a815b13e415180c9020e0dcc03980bb031e02b428b822c85472bf427c83eb11561fcc26c8b850a2e34b45c383ed06f909960fa87f8814b27bc052803511fd095e05b84f483eb07ac1838321058e07d427c8257095e05d412084a508760fe4012860308c21d8c2ec8b8315fa13641db81c884af0b1c1838233087a32542fe81130b9e041c0aa8373000605f415141f5858e037c0f587b50ece307c28182370996180c21d83f9030e17642308175048209940e340df8592037c11a81f50ebd086617182aa820f095c08383fc842f178410c41eb83d6168418883551a92372c5ce82b7042e1f2a191c2df0bde0a72177cbb71c722fda10bc7b50fca092c22b85550bde0c8a0f5c1eb058a135c3e287c1042e1e8c2aa82ef046f23a411942178f8a1f0418d8303058a073411b842b042e17f226bc7ff03d6129c3f441eb8f9e07ac26b84ad0f71135e40c84f90ffe0b1c3b58307046632542fe85050b9e14740aa8db305470fc46a141eb8546188409684d709f2381c04681eb0ffd135e3ff84bb846e13cc40e42a389760a8c3b544cf89f20dca265c30506a61d9a1b9c0c306e512fe3bf84070f3912ee262875e84cb15bc5c1421986560862028c05103160002073cd131aea039a10bc50b1912178410b82648973125400d437387d60f9c1b983db00210d6e29f835a83730b3c19b81b883ef07dc0ae431d8cc60c72084c5e905be072c08440938126384c0b844b78aa616042e2436986d212d62b187eb003912be18186730edd0bbe18182c50eaa0da4135c6730fa109362f785f105be19240e5859d0a0a12aa107c035027d037e06f842a83d7073411b8301058e10ac2ff85dd02ea07aa000c001041e0bbc126826a8907075c25683390905121e039801082130c5c2434105820a042400841038582040a18ece4706860c743a8441f8702107a252c24105960d02148c291118908262aa82bd094a092c104422186260882015c53d0055)) (q (ReplayFast.packedGroup 6 0x17e414c829b039e074402840ad816e1e8471488750f7e1dcc18580ac816f0c3c05b8c8705da376441040b78faa0af412580df0aaa0c9c1878ce50f7e120c19881d70ee60e4432a88270c9219342f885d1053220940c3843b02ae08a41ef80b7017600d40e1409d813a00246a48732813b0024391872906361b9c707864f0b66027422c870a813b002439487230dce0c141a0831b1c1e191c27d809d0e3a092c084409d80121ca439186e706820c6c1a5809d0df508ae39486e7033d02c605887aa844f091c1a4422381462a3410fc3d10f29080e4998806811b1e840468203198620820bdc5ed0cb61ea2022c045056a09341dd8a5a806f0d54198846d027603b41a88deb006e00b40bd8877098608fa0bdc33106a205ea0aac4751b2500b6150802c827b07b469340bd888e066403e800b01d900b66d180090faa00b42a88331173a0b9418787a102ea04f422982a7017a08a4115877301521414196859702a904f65ce830f1b4600b46d98db71aea131c15482a7027906762a987d2805b0b44016417b844636cc0bd8905033a087a05ec335017a35941528828806f05f4689803701dd039e0f68d1c805b00b463f82e51b9202a419a82e3055e044c255831106aa16943b988c50ba219347068129104d00b61aa8c7f061e368c19a82e3055a089c0738517005a2c046b18af887f70cd46fb430180461f54066880707f61dcc1a08247063e0c04179c2f3067d0fee403824700461f54066880706820b5c41285fd1912048c2798e0f01c2154457f43d1811e1cca195c32106561eaa0bdc17b176d0f3e4ae872904761c5a1e6c7f90f6a227c3f243bb856a0e7c53942b5808a09341da839d14b909361dc83b7049905fe03382b502fe374a022c04514360eec1d28c46878b380c6f04143859e050a00dc01b002d0ef60d28800872711ac703844b1c09085610a8466870f043405a419f864224aa093c45d087e067a088c03f01dd00ee3d080090e15002e072800a8023004401d812702210e162d28dca86f30c3c484434185961ca4011834482b712742518522813b1ca41828e0f0c9e16cc1a0823b0e2e075c04e815b10c613ec39f4367955e347212ecb8f0ee9065e039819683f72d7c20c8b4683770cd42ae825c836b0c2c0fd41b3836606d40dd88388367213c0d989488517020c0728c1482f3201c1b38179087e20120bcc80705161d846df87ad06ce10cc0bc87f50aa617143248619083d0d9e1bc876106ce2014145c1790fea0e0414543799a06201a1b3cd19100d05e64038049100a200440384150882153c236844b00fa1fec429836f0a32125442f415780fa0d7405480bb016e05e40ab42fd8b0e162400b42f980ba0e3a148c1a50012201a135c335016609aa0d2c367034a002441341a586ce069417e81531b7e375c3e98681058e0c0c3db842b0bfa0be43f641a586ce0bf41c281a5052237cc221876885230b1c18182330bfa173c1c38393069608dc64a89a302aa1f9c2a88505022602a464c829106f10e4e2218df2870f32246f984430bda1eda0d2c2fd06ce0e141638771046617f440f85cf191209ec0d243858fa637cc22384431a22167c10387c886cf0d9c17e437380c62e521b3c3211be2193c2d98458835b06b420e801c85fb0d9c1b987d5104e0c041c287a109060bf43df43858aa60b1c11b877286f33504248437386ce0dcc3c080df0f990dce1b38373080e1e7a1b9c0df06e6101c16383010ee20d2c11987ed192a17f428588e70f790dce681844310350db61b788530b16102a1b4c553046d0d9e0048df50b3e34446f9816308860d9c103c4f9166a10bc1038e0686cf1dec203879886c70d8c211878d183215cc64043638a6a17ec3c68c7d0af2306a1afcd2d06b7359c21640938e3a129c39140218042024c1ad8499075a30e21adc3b91a650d363c581750f890d263c582430e510d1616582c90f890c763f9872d0b221d8a18cc7f3058e1f1a10dc7bf049e086a17dc95d0f560d243ec405388be014a17cc2bd182d0bce2fe85cf10f9006e00d83fa85df13ec174c43103ae2182118c4c30561083e7218d1c83d70b8c51f41a583d6350a0bcc113088a083a04dc4fb093d01c627e81a503d6026c0bc83e700e203ac07783db1bc505e627e81a503d6026c6c5414d829a08c2020c1790081024e219809283d7037c686400782f2001a060c513018106e625681b881f303e40f542a380fa11141b782a307a21bbc1eb407b80f62bf2166c2cd115a079c54e42cd97420d8c5f8400b8016051a10ec061043908d62aa8189046a0bba15dc2c902ea090c34342b989421522155c30702ea387a08ec43b195504460a2813d088a0442083c11d020d0a462e78c8904f505360a68290854701f41b7843907a20e1c01a429188b60f6c118416d880e1c0a08dc44502d903c608d80f084f304b4070426b8116085c05d80c31c26004210ecd371a5e130c1ea412196f2137208dc66d0242046c25680bd067201dc10e40f1817a03b2020c279008100be078836d0b8200ba132c5651acd09760c8836683bb2fb457e81b314e1022e0ee80b707b60254045424d874231420adc33912b2056a11fc23f079a244211fcbf5082628f2111c90f079e33845fa421d891a252a10bc0ed01d601cc06141f780ee121a005c00b028902b62f686470c9619342f185d10159) (q (ReplayFast.packedGroup 6 0x33416881a5031101461d8805083e70ecc02841e9875e0142037c06f00a1079e1fa805083c70eb402841df875601420edc3b700a1076621a805083ab0e9c02841d3874a01420e8c3a300a1073e1d0805083970e7c02841c5873a01420e0c39b00a106f61cc805083770e5c02841b3872a01420d6c3b900a106561da805083271364028405f80be0bba06fc30301bd06466888008831737cc004418982f21caa0c2c26f0211054e0a98008830704cc2ac409f85fa027a0bdcd51179600820b8c3a900a1059e0d683c682af03046d68520824f082c0b84047808e0142092c08901d5043e1098050802b105c028400f802a003c065410b9bea0022010c02107ae0142014c10f0051042600480ac81ff0e0402840f986fa03e454d81e5156903e60f181e7173101161ea804500a103de0ad837a819f015443f80c0814702b4070855303c2006c3ff80f701460f8427c811b00a20f041c58d13069a033a07bc0e1015a07841a687f909f222ac1f4805115460e046e98a9a81bf091430240d38efe101c3c540c187a6106c02840b7804602741888b9d0001014606080510fea014406087f3016e110c3f840b7818201446f987f280a302dc028812701a636f440840b781a633b405b405181a6205c188805081a7169440585a51a92205a063c55301c1030606980c71c760302069c0c71a22167c6f98443040e2022063c817018e1cb406982450216008c19e8319080e204c407880b004a0c72069c0c70e5a042c3c788170642307c2fe880b0b9e322442185ed0ec608e43d840c78012205a02bc32d0b9e32244d185991c1a044c2a8805701c1030640a80bf8aa60b2c14f40bb9b422ec205cc0ed01a6006a05bc7dd037902b6011801a814300242d3409d85921f52049cd5d000101b62aa81da80a336c4000401b8002014400d806d0e7e024c3858311061a1c72049c05100360d82036c0510036388a028c0510df60d0439482330bfa173c644801b04f62d7200dc0510df601b43948341063e0c1404e801b0e3a01b41a080510df61ca418f8305068617f464485cf0b4e0d2c7068c9513461c8c0708505022606ec39984f9017d006e036872904be024c036834100a21bec394831f060a006c04ec6290e2d006e19a806d0682014437d8729063e0c141a187390e7e17f41a98c85112e0a9c0c882e503be006c27f873280db168439f405180da014439483050682067c2a9827880db01443948305068208aa028c3330c1e1cfa025cde5034900f62d281628053150c143400180020144014806d0096014406680010052008c03684fb062e00f417483ce811b0c2418287c4807b014400080290046033403684fb007a08041ab853305aa0f3201ec2c509f60c5c006803d014207fc0c981d9182a0b543ed403d858a13ec01e81f30306127c23a84710ac20b544a78bd080db1e540668243044500a60008d4900a200a401182c500da329c16a84b5011a20cc4a7801c811b329c01180cd08760fe404680a1018e2194560408d934a09f4206406d80a200040668d4900460b1416a8227162900a60118d4905aa01b405682c5005204940468239194e25744198e4305ae1fa40ca85fd0f7206245df8ae9052a0c14108408d86420b140668227013a24f419f40299a9203340708029044e02746a482c50c0901b60568d4900460b1406684f9004a0b543f5856316d600a404e811b07d22e44046806d03d22acc1e0806f148d00a66a482c50472257401482d6815b352401182c50fb202dc16a8555004a158c056823905f502de6a487fe815b0d341f48b90813b333418487c4811b03341a0878b12661e12036c7f312661f7a014c5fd191205ea003c0cd0146087c54740018fde014404e800105a6265c3df8555047a086a000c051013a1fbc0668555015a078418780010662075c046882500da02dc00381ff19a20de406084f7001a252c041828b1a0200d401f80290ac6342c4804029974e070450f400780a2033404e87d50fde1554056800103c20c3c0eb808d04960b0c412806d016e0cc418483270dd2001c0c2803d0306122c23883c311122dac282859d0c8e19242f482df0be2327427082990a6e13ac0c58166800f0cc41738cbf070600a40608a3b000e02e205bc1d706620c3c2b880b701760b9c65f8383156214bc01440bb934a061401e8861030611d41e1895505fe03e407b8410816f15c40eb8331061e334447c8379171232342b3406d83ae0cc4187817303fe33441bc80c1191a00341e5894b051606cc17f836b04e500063ea80ad061202743f78555064e092c37487bf049e08f414e83230bde17cc0e581d303aa17a42ec800102e60de441040018612092c1618c9d04d2071c0e2853909aa01b400040ad8fde1f542aa824b0f420c1c0ba80b70f7e023c05640b7813a1fbc19880b7104e1a2c3b987d515a21e8205bc7d50f4205d412187ef0aaa10542b18b89011e344c55840ad853a12242ef85f2813b1fbc1618807048e008c16a85a717a5014604e80510fde201c15f83050405014604e873f0fde02dc3d080ad0faa014441382bd049603fc19383911be2044c3b986490c96359433685f10bc602a43df850b0412343a028c09d00a219243f785550d1619543b94051813a1fbc39f80ad0faa02dc3d0868b0ee61ba42f585f1055614e412582bd02ea0c1c13483250aaa) (ReplayFast.packedGroup 6 0xc841808341067e17f42ff8603191217242ee85e90bb2206411c84f90f9e071c0c38e0e838f1e6c04782ba830f154429a85950156061c3cd81b50f9e15a413381c6806f006c011808d00360d040fa87ff06420cfc2fe85cf10fa00da068caa9179a03445674247848e2ce211fc23f14d507060e08a288497092c5eb419f833e30da0e0cbc103822f0a11fc23f1861092e51b81c117bd091e50281c11685091650081cf166d090e0f18a0a81bf037c3c3422f8a420dcc060422985ca0b842bf822f1a8a02ca0c2c229030a28040ef8a08830b06b40c2423f8382078c6244185967a078c0c2423d83822bc211bc2370366073c52b423794c6078c614417382e6312c53681c1186508d62a98df11b9e15f2119c1e303b630ea115c993050a2abc26e42118b7200d410840318926125c617402795fa009c0188a4a82e705cc61281cf14a505ce0f1817284530614502405196822d940288a1082cf369c2dc80ee82a3059c5ec8be903c628e2045c151011507a60f48229167a06cc5a3422983be072c59b422783b2064c2c142238c4608ca10fc0090035086e6068bfb037a300a0f4cb43167206f45aa419f94e20704627416f833e05bc0de81e917c108561a08b1484170854056801b00021fe4281812d04150856049801b03ea088a02fc05f0ff1084e1308adc83f32abc1b141f58002026c23b809304861e8204dc95d0002260c0fa81d701360c020fac2470ffd07362a980f2838729540d98a60831b30d462681c114dd06165aa81f3167105ce52f81b314d900ae01581f8829b327c0a6416b809204fa0b3c16703b605c45194167946e01445eb41098a523314084854c829b18cc158413d80060dea09bcd4b16a62d7c08581cb1689022e59e808b16bd04c609d813304b9042e6a883dd01d9017e06f882100020cf408487cb0216006c18b8503183e17f42e7812d0ece0ca402f87b481bf1e443ca87970b3e06143bd82c701be1e5419e867b0e8a08cc07ac0570bf9038e2a980c481bf037c3bb80f501c61e0a07ac34b0e8a054c3cb40e38f2a375c262874481bf03c4165874501be1e0c07182cf060a07f2071c0df0f0603c43a282cb0f2a069411b845d025226ec3c840df81e20d2c3a2406d94fa31b40e78c5880971bcc21040378eda012c3ae80370dee1dac6fa8747059609fc06f8768809700dc37b804b0e8e090c17b876a80971dac2d2830f006e1bdc0c68385065e1d3c3ab823d00d900de01b80e30e8d00de3b580f50262012c3ae80371c461d3c11a8756826304c43b540f58ed603d4098c59f0ed903d607a875d0097012c3b640f58ed600dc3a781cd0ea60c1c3b6860f1bca0cbc3b4850b17721d5a025c7650ed6167c0fa804a81c71dac6fa876c80ff37c4401407586de16141b6814d08160f6403a84b880e310fc0d24049800a01ac09d816a800b01ac09d8d1901c6084c01c800500fe01740358131027604dc070816708ce112409e8172800b084c01c80e3000a01240358131027604dc039846d1ab235fc10881c300e2030c0fb8e3b1aa2378407a85190e822c7c58e81d11631084e002804900d604ec09b8d811c760adc3ae86830ed105ce0708d510ac6059a071c13702760124002806b02c6167c0b98d7f01c505ce09d806b1afe058c2cf807d000a01240988137077e084c07081670ac60b3c2c7840f0ed9038e206876c800b01ac098813b026e35540718005041a234a063c0c7003905460a881df03d22d4a0a8cb3b032a2ce2045c17116a901260a88049042a04c409d808b1aa234d40b34151809208546a8806b026204ec09b808b02e6059c10f803908ce11242b1813d82aa11b4167837b0b3e04f4207408b842a086c0a880e101161fda10fc21f03a207a459b421f968a06f459d421b809208546a88049026204ec10d856302aa0b3c6b381a501c2064c0b9421b82a204c409d8167003a038404581a5059e0b6a10ace3b00d50126035807d0092038410a82b706d108560b1859f01c209dc0c44049809201aa109c45d077e35fc2144211807205841bb41fb839606f461940f9973e2e5c0dd8b9280f701ec16681c501f103d623780f4811701ac09d846708ba113c226844900e601dc03e8131026e062c0e181f70186022c0e4840f01d6021c0fd8209859e07fe0d2817883f70b5419d827104ea0bfa0e4c3c50429070e3ba8d5b05a9067e5ed8be303762fba0b7cbd903a22f52002c137027604c403580e308be057c19c80051aa9038e22f815f05d6355403b816f1afe03ea035c13b026e0adc00082cf05a201ac03e80e3025a18840708449011a067c3ff89790ff1038e15b8001059e0b44035807d011a006c07187c50eaa091c0d1c31f05e5038e00082d100d604ec09b80e30ffe201c3fc84f905e105ce0fd8ae481c701ac03e82b700020b3c168808d026e05cc3b580e30ecd05ce03e81a30035038e21c80af833e0382035c001059e0b440ff801b041204b4098813b026e0adc0358193042232940578247097a17f430185cf0b7e17640e4817310fa004c0f3877301c614046e840af8ebe02bc56287ff1926126c1af81c28423006c09687f9041712f42fe85cf10fa1d9a104c00105a207fc070813b03b2064c2a98b5f040734d400e419f8aa6067a0ffc00900020b44167813b026e07fc2d38193001220945b480e7192507fe00082cf0012)))) (q (q (ReplayFast.packedGroup 6 0x31140de8c60817b06cc0ef8c5080e306c40df80f8800301c4000403d807a000205dc1c9000102e605e8000816f0e4c00040b59afe0002059cd59000102c61068000815f058c00040ad83e20002055c183000102a66f08000814f179c000409181220002050ce3b000102766fa80008137375c00040938c8a0002047cd4b0001023622e800080ff118c0004075886e0002037c443000101ae21f800080c7111c00040618b3e000202fc45f0001014e2d2800080a311b4000403f88d6000201dc465000100de0b88bf8805b00b45a181bb167100b60e28171166d006e2338000802305ac0a0400f800204dc0078b43032a2d1a007c1c503a22d52004cb5916c207145a54007800e002453781df14fd00260f981e318dd001e6208a55035a30d2002c1cb03aa29ba000c001000a368c003821f10420024003821f0ee6001c10f8005003600b43df832f0bda193416885d1069e004400780eb01da085c06480530165003e1718009000e006c054800f118a044c10c82af00c213340cb81a680230024003801b03320d7404c8095001e0042012c5230a4203b40778373045e011406a8445044900160128007043e006c0bc8001060a00243b981a5000a01f401b82b70b4e088c64a80a90a0a0fc4074851f0966077201bc0070036009410f81790faa000418280090ee6131416381fd0f7d0096003821f003605e4000802500760904003821f00360b3c48d8178804b0004003821f003600243b984c50f7e075c11083fb01b5008e58d80198072044200bcded1426148a009c1b313e9001e00381f500020b4400b40078046009400381e1011a026c0668341006e0c84481833f09f600642188601000214d42d7810700be004c002822701c100960038001019a00dc083880709f600642188535004a004c1054025804a1d7c19680050326200c0ec8234802711141b7883f085e01d2003c0cd006e001c0358013069a1fe41f489f9100e01bc27c811a8027033400382d5006e004c3d080d300be13e4070811b0009004e04d80cd000e0b54046834106420cfc2ff85c900d600dc0da80fd023a18140704007813600fc00480cd0682023401b800707d22be40d18012807f026c0668037069a1fe41f48af6802f02dc58a4009804a0002002c0171bca001400b800901da03bc0288057007e03da02bc0a31b2a055a028c0ef01da020c094843b023a00d4028806302b60d6c02240098036079c5ae400580ae005c002804900fe002400d834107de2cd4003407f8092015c41280b5021a0d140f7405799da005e00b843b087e015c2d08824809f13746b38230802f01fc0948017085a013c022855d000a0fe4695840a80ff04a4027814505a238ec02bc0a1006d013e0948017085a38ec02780538092014c039802d171a18f2029c0490126009400d8ca5078207d405b80d0809f38ec0128049000a169c004801b068200dc65280b513ce38dc21883e0802f04a400b80490719005e0948ccb009e0ac416880ab1c7604fc02980210982005a029c0050b4e172c08a404f8aba38ec00bc2890171001671d8005002e0024027854b1b46169a027c009025210ec2d38da3005a0b4431e814503da065a00bc129003607d405680170876013c1a08b1500d604fc2048150809f02b400b82d1065e001409485a1009e0e3466583f300a5013e21d812900ae10b200bc0050a96168401b40058252379400b82d1000a013c01b843b027e1024028404f802e0b4400282cf1bca00242a580e703da10ec290808f06fe013c0228cf508ea096419a8ccb02fd005e00b8de500fe00242a58251155e04a404e8359056207ac0cb8ccb0176028e11b819e813b042431c84a10a4501fe01b832f06a211dc2a540179bca04a421d809d199610b42ad855d002e006c0fa805709520c4410a4017825210ec216855d0ab60fe4676807f021a15140a1840d002e0a4c027407f80123424442834500fd027609482190562156c2ae84a9011e0944632812106fd023e44282b90a45015e21d855b003607d41c38d09110a05ba029c88518e206da020c73500821c6402987250036168c053872e80a70b2c02986f5060a0cf400d8e470bfa015c39740418e5e006c02986f5011e0104392408f80361cbc22187350b4611b2029c01b00a61c94365873480a7006c1828dd7126e1c7a014c2010052006c2cf870c805300a40a7801b1b7a1c1a020c0f5183d00a638380290e060a0400d40298e1a023c37f80290e0206bc3834029811e1bfc18a858500360c6c160855702061bc40a4845f1c2219242f8809d0672014c0af81130536092438382ff0c5a110c0208028813b0cf418286fd0c09023e0b6870d003638d4365870107ee1bc203fcc1d180206f46044025804a03c4056801b03ea0b4423b809d16290096057807f004a201a03fc0f10415009607880ad0f8a0c2400d81f502a600940708553003613e405687c50682023c3c58431047214d419587ab016212dc03f847d0866076432382dd04da0bc2047c01b011e028a057c101015e03c4056812d0a0502be0788341015a02340a98025015d04060788301003503c6096812301e20cdc095810082a7054c0668037066e183c41241538036054c412412383720a4201bc0010ffe02b400d81f5011a00dc1a0832b067e17f464485ed0f7100de3ff8037024602b400d808d03ea) (q (ReplayFast.packedGroup 6 0x2bb2027c04f0112300c0d68c04811307540e78c0c800b00146378a7f039e316a009c01313e501f650481cb1405013e5218a410396291201dc04f043500c601d824a804f000c0608afd0496009c11f816500620794258815d09da1494293862f02e616b424d81770a91019612281b300c901d602e807c809f022c0d981df180900be1418285062636ba00cc06300d601bc0178075009e006401180370126099400e81a90112145c5a0408985962fe41f68bfe8033013c03a806f00c6006403980891b420f242388d2f09090226031806b0105021617c81e88033018c035806f005e01d402780ed010a0064701851d0336045a042c0c10c6606aa027c04f00ea01bc0358063010a02440478088812300641bd4085809e01d4037806b00c6024407780ed02aa02140b384a30192382c28e409188e611c4027807500c601bc03582f903d2059c251851d0a220554135408b97fa072c5fc404f80ea024c0378063011604e4099804f13260244000c00110010246030867c8117018c035803700de008c045408f826605340f4407580c604ec037807502ce01ac0128037011700bc122402581da03040128dad000e147203ac13b01de01bc031809900ea022c046c05301ed022e03a813b01da018c043c05300ad01d60378063010e368403a408980c601ac0424087827603bc04c806f00d6018c03a8b1b00fe06940128061100101fe031813b01de0264037837b08e22c6c07682cf10ee1e9a03ac13b00c600bc035810b048900be03580630366078c085802f0276280a017c36500ea00bc1f58099012a20fc6c4806300d6042c0f181b3140601bc0358139026603940fb80fb0eea0b8c175817d034a0d3c57d878902ea1f0a017c06300d6042c0ef81b3168e018c0d9806b021601940998ae1027604e403f849b15aa2d340178b2a80ff018c09d813300de13746b3804f09861f8403f828f051a2f1203fc297177501d6031806b021601d403183650182146411b407580ea04e4031806b021601dc09d81df036613e427e80931c562d1c037806b00c608ac1de407d9a4a320c290407580c6001c03580750216077c0d98c5c80eb018c00381b300d600dc5a8406583c6280a01dc03b0366078c51a403b9466073c5ea40038006282c0e78b5680072d24001824316ad000e032803b00ea000c03c8c7703b631a2001c0751796174c001808f163501d60328c3d098200ec6178091046500ee0328a5114f6130424e8bcb0ba60a24046800313e20dec03a8a690076145c1f88a8280cb01fc528806514ea0654534406580ca01d46d084d319960462032c065080a01f4542407f835a2d5a03ec7b31c2901961c58065071101e6035806f01220e2c032c471027900160028a61035a313202ac18d0386078c0e78c268037002400d40358a3202a2019c033006a298c0e28a70806b076c0e98c4e8067319c53c81cf18a9006e028801b008a145c0198035168a073c5a9403594ca29dc1f68a5a806700cc00d8a0503a62d0a019c01b03b60714501401b8036023408540078a3200cc01a80a100de04cc3a580c1084a001c1ee80ed039900ce01a851900fa00cc02a80a1027607a4319890d0909015603e8054801b00341c5405581421464060804d8c66131a019c0a1021600d4037807d00c2146402980c100aa2004039813902760284274807900c201fc019856302aa01342af80ab0902100c0fb84270112027a026c4cd04321b140d24033827204ec037851500c2146403f8087000201dc0398285023e115402685c70d8a1344175803304ae0192043c0730142100c12d81f7084e069404482551521015603784e900f2018403f84a10a8e0154295407180e2021c0ef81b318b1021e61281cb187d021608580c08107042c0f4407d806a01bc3a5407198da07ec625405f989a31bc0de8c3480ab02140928a1c806b00d428c808a806b0dd428c8045004200d43a5404183ce010201bcd2502b203b201ac08f040a05ea007c2630425002e0cc808301d9002603e8049001e01cc00d808d0716002c0048505006a02f40b7803700e212cc28e403580fa089428e400b80121414024800f0016006c03e807700e600d43638b1b01ae15dc116808d024d00de02a81c5006d01565fd81bb180500b60168054806b01cc03e801b011a0e2c01a805596762d140d98b52806b006c046807300fa0e2c016400980360234028803500fa145c039838b001100d6039807d003602341c5805f00a2018400d808d00fa00d403b8073071607a41bd8155009217541b1403580a2014c007801b011a112403e8077006a02540b0810d03fd00d603e8073003602341c580510a2a0124007844b089207dc069810707c6141c02a8484801f01f400d8077006a062c0078051089214647038d6902c2029c08680e6801f00d403e8073003602341c5800e80bf017c0438c6303a23122043c1950396314a02fcc7918ae0714635403580fa01dc05d816700e6006c046838b03d2062c028805300fa01dc05d80eb006a021c039801b011a0e2c28c83bd1936360c03d80de806b03ac028807300fa006c046805f0892012403b80cb00a6062c06a85191c0e00d41de81051b1608ac4c98d4e81ab006c039807d011a0e2c224807701a6003c05d40d3842207a201ac03502c1034615981f9071d02f605e8c2b1846072c61c40bd817a) (ReplayFast.packedGroup 5 0x6c71b805d005900360878021028a019c3134005800200146a980431816001e00080b300a2000c6b4851907cd001600d814700722302001c0010006011c0508d350142006c028808101e5000e050800300360f841c540038142000c6a68bcb1825000e00d800c8003000c03c800300020014030801c800b0014001800100c601bc003874b0342163400e400780060004031806f01160072002c00300c60194123400382760004001806300d601bc64f8155079207a403580631a69000e049806b018d0006031806f00d60064001813b00ee00140b3800100ea001c007801700d234d41078012801f0274660802b1c562bf40348b2d0986052a003c06300d6000c000807500de00140b3813b0032001c0078d35002730441b88088801f00ec46180708003018c037800502ce000c09d8139003201ac030800101ca004c2a5808305ea080c57d800f0339004e0018001000a018c030806f02ce04ec039813900d6001c0418285005e36bc129801e800f018c037806b002900060028063000e01840378167000604ec04980770272006403580010026005655783670109004e1428169193606046c18155021600ec02f856d00e10016001813b012601dc039813300c601bc035818f000a018400984e503fe01dc09c81330276018c03782850baa0f9422883db0eea07da009c13900c601ac03b8073026604ec03780e5012a030c000861f0eea04c4228840105c2012c11485a904561212000c06f00010016031806f00d600fc05b8449040e030c3ba83bc8007018c0378003000a01841038190800b018c035810b01de000c04c806300de01ac009802306f6055401380048027018c001806b0182009c69a80548007018c035806f02ce009401b8003009e05ca001c00300c601bc0b3806b004a00dc051806100a60ef2001c06b00c601bc0b38025006e028c035806300de059c01280370032014c28b8519047e000c26f848f00c601ac01b803101da006469a80550ada005409a82cf002606a44dc823b00b60702027c06300d601bc0b380250216013c03080a2809f018c0378366804f018c035810b003201bc047802702e6312c536802303aa01b2013c06f00c601ac08580ed01de026403e818f003215b41de80271b42008c03f804e804f030402b85170a32033c013407d811a021a00ec06300d601e4048801d018a03fc5a18d3500f9024603580e280f3018c035807917960612047c06300de01ac0478aaf07120d9c0c9807d16a9023e031806f00c2022e103803e805700ac660407d80fa073c0d68b468113310c62f81b318e5003e0078c0e8027004c577823d13ed004e00981cf03c6))) (q (ReplayFast.packedGroup 3 0x4050803d01c202e4031818b04120004050803d01c2018c0c58771000a1ff41a587e6800b0284000803d01c2018c05a800906ba087405c82d50332002c02882a3014a043404b8011081e04bc33c883b0a321e9a001c001007a000c05f81888007000403080ae80030014000800300a20034024810f008a146405480d90c3a001a006c0a117963544050804c800f006c03d8028800b0004050800502f6004c002c0050002006c020800d0002011c0078039000d003e0008003001a011401a8032801b00040508dd31a5a0372002c0a10002014405a8061000a00340078141081a01640098d2501a1004e000802c801f) (q (ReplayFast.packedGroup 2 0x1c004800b0eb60024006832d000e000401e8761000200f40028003000e0334007400d800a0d1c006400f813a13e408d875c801b002400680090016001c000803d00c60c2c3b0875d05b202b2006c007000200f40058743013a1d82005c00504ee000a004c0bf0009001e00280a1013611fa002c0010162) (ReplayFast.packedGroup 0 0x1007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19930 : (runProg 6 (evenMask 217) (s19930,get4 s19930 0) p19930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h46 h60 h63 h64 h76 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s19930 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5736 u42 42) u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),(R (R Z6783 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),(R Z7696 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3616⟩,⟨⟨(R u1 Z195 1),Z6106,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,(R Z6873 u64 64),Z1355,Z1355⟩,⟨(R u113 Z2515 113),Z7840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4370⟩,⟨⟨(R u14 Z476 14),Z6366,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1501 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2780,Z4801⟩,⟨⟨(R Z932 u84 84),Z6544,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u39 Z1770 39),(R Z7503 u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R u60 Z3075 60) u64 64),(R Z5441 u62 62)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5809 u38 38) u48 48) u62 62),Z35,Z35⟩,⟨Z1187,(R Z6805 u64 64),Z1187,Z1187⟩,⟨Z2223,(R Z7733 u104 104),Z2223,Z2223⟩,Z3765⟩,⟨⟨(R Z295 u78 78),(R Z6140 u104 104),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1388,Z6955,Z1388,Z1388⟩,(R u113 Z2553 113),Z4490⟩,⟨⟨(R u76 Z543 76),(R Z6420 u104 104),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120),Z4843⟩,⟨⟨(R u20 Z992 20),Z6588,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,Z7547,Z1825,Z1825⟩,(R u120 Z3305 120),(R (R Z5501 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5992,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1212 20),Z6830,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2279,Z7757,Z2279,Z2279⟩,Z3875⟩,⟨⟨Z343,Z6258,Z343,Z343⟩,⟨(R u60 Z1420 60),(R (R Z7071 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2604 113),Z4567⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z6462 u88 88) u104 104),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1628 u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2990,Z5208⟩,⟨⟨(R u20 Z1008 20),Z6640,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1852,(R Z7589 u104 104),Z1852,Z1852⟩,Z3417,(R Z5593 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6034,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,Z6854,Z1321,Z1321⟩,⟨(R u109 Z2421 109),(R Z7797 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z4211⟩,⟨⟨(R Z374 u16 16),(R (R Z6322 u16 16) u80 80),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2688 49),(R Z4675 u48 48)⟩,⟨⟨(R Z774 u80 80),Z6498,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7470 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3047 u124 124) u127 127),(R Z5266 u62 62)⟩,⟨⟨Z1095,(R Z6700 u64 64),Z1095,Z1095⟩,⟨Z1969,(R Z7653 u88 88),Z1969,Z1969⟩,Z3536,(R (R Z5673 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5754 u38 38) u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1149,(R (R Z6787 u16 16) u80 80),Z1149,Z1149⟩,⟨Z2182,(R Z7704 u64 64),Z2182,Z2182⟩,Z3632⟩,⟨⟨(R u65 Z233 65),Z6114,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,(R (R Z6932 u16 16) u80 80),Z1359,Z1359⟩,(R u113 Z2521 113),(R Z4386 u38 38)⟩,⟨⟨(R u76 Z499 76),Z6382,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u63 Z2805 63),Z4807⟩,⟨⟨(R u20 Z941 20),Z6554,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1812 u103 103),(R Z7510 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u109 (R u93 Z3151 93) 109),(R Z5457 u42 42)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5954,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1195 u88 88),(R Z6810 u104 104),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2237,(R Z7740 u64 64),Z2237,Z2237⟩,Z3810⟩,⟨⟨Z300,Z6148,Z300,Z300⟩,⟨Z1406,(R Z6971 u88 88),Z1406,Z1406⟩,(R u113 Z2557 113),(R Z4518 u38 38)⟩,⟨⟨(R u76 Z548 76),Z6430,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1567 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2921 113),(R Z4854 u48 48)⟩,⟨⟨(R u20 Z996 20),(R Z6604 u104 104),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1829,(R Z7556 u64 64),Z1829,Z1829⟩,Z3318,(R Z5527 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6000 u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z6839,Z1254,Z1254⟩,⟨(R u109 Z2318 109),(R Z7772 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3883⟩,⟨⟨(R Z351 u103 103),(R (R Z6294 u16 16) u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z7078 u16 16) u80 80),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u113 Z2614 113),(R Z4599 u38 38)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6472 u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7456 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R Z2994 u124 124),(R Z5217 u48 48)⟩,⟨⟨(R u20 Z1015 20),Z6656,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1859,(R Z7622 u64 64),Z1859,Z1859⟩,Z3452,(R Z5619 u38 38)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6052,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R Z6858 u104 104),Z1328,Z1328⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7803 u104 104),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,(R Z4246 u62 62)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z6334 u16 16) u80 80),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1488 93),Z7321,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2734,(R (R Z4701 u48 48) u62 62)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6508,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1735 u38 38),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u60 Z3054 60),(R Z5292 u42 42)⟩,⟨⟨Z1114,Z6718,Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R (R Z7660 u88 88) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3564,(R (R Z5688 u42 42) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5772 u42 42) u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1161,Z1161⟩,⟨(R Z2187 u110 110),(R (R Z7711 u64 64) u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3639⟩,⟨⟨(R Z270 u38 38),(R Z6124 u88 88),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1374,(R (R (R Z6938 u16 16) u80 80) u104 104),Z1374,Z1374⟩,(R u49 Z2528 49),(R Z4414 u62 62)⟩,⟨⟨(R Z510 u78 78),(R Z6402 u88 88),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1530 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2839 u103 103) u127 127),Z4816⟩,⟨⟨Z980,(R Z6568 u64 64),Z980,Z980⟩,⟨(R Z1817 u103 103),Z7520,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z3207 u110 110),(R (R Z5474 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5974,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),(R Z6818 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2241,(R Z7744 u104 104),Z2241,Z2241⟩,Z3823⟩,⟨⟨(R u39 Z310 39),Z6160,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1410,(R Z6980 u88 88),Z1410,Z1410⟩,(R u49 Z2586 49),(R Z4534 u48 48)⟩,⟨⟨(R u76 Z599 76),Z6444,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1581 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2939 113),(R Z4870 u38 38)⟩,⟨⟨(R u20 Z1000 20),(R Z6616 u104 104),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1833,(R Z7568 u88 88),Z1833,Z1833⟩,Z3337,(R Z5546 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6012,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),Z6843,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2322 109),Z7776,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3990⟩,⟨⟨Z357,(R (R (R Z6304 u16 16) u80 80) u88 88),Z357,Z357⟩,⟨(R u76 Z1445 76),Z7168,(R u76 Z1445 76),(R u76 Z1445 76)⟩,Z2626,(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z724,(R Z6480 u88 88),Z724,Z724⟩,⟨(R Z1655 u80 80),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2999,(R Z5230 u48 48)⟩,⟨⟨(R u29 Z1051 29),Z6664,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1866 u104 104),(R Z7641 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3465,(R Z5638 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6062,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1337,(R (R Z6862 u64 64) u104 104),Z1337,Z1337⟩,⟨(R u113 Z2506 113),(R (R Z7807 u64 64) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4318⟩,⟨⟨(R u1 Z408 1),(R (R Z6344 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),(R Z7362 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u120 Z2764 120),Z4769⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6520,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R (R Z7486 u16 16) u80 80),Z1755,Z1755⟩,(R u60 Z3061 60),(R Z5301 u62 62)⟩,⟨⟨Z1121,Z6743,Z1121,Z1121⟩,⟨(R u39 Z1987 39),(R Z7668 u88 88),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3575,(R Z5710 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,Z6797,Z1172,Z1172⟩,⟨Z2198,Z7720,Z2198,Z2198⟩,Z3719⟩,⟨⟨Z286,Z6132,Z286,Z286⟩,⟨Z1382,(R Z6947 u88 88),Z1382,Z1382⟩,(R u113 Z2549 113),Z4446⟩,⟨⟨(R Z536 u12 12),Z6412,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1553,(R (R (R Z7425 u16 16) u80 80) u88 88),Z1553,Z1553⟩,(R u120 Z2877 120),(R Z4829 u38 38)⟩,⟨⟨(R Z986 u84 84),Z6576,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,Z7534,Z1821,Z1821⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z5488 u42 42)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5984 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1204,(R Z6822 u88 88),Z1204,Z1204⟩,⟨Z2270,Z7748,Z2270,Z2270⟩,Z3861⟩,⟨⟨Z331,Z6210,Z331,Z331⟩,⟨Z1414,Z7017,Z1414,Z1414⟩,(R u49 Z2590 49),(R Z4547 u62 62)⟩,⟨⟨(R u76 Z606 76),(R Z6452 u88 88),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1593 93),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u60 Z2961 60),(R (R Z4884 u42 42) u48 48)⟩,⟨⟨(R u20 Z1004 20),(R (R Z6626 u64 64) u104 104),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1837,Z7578,Z1837,Z1837⟩,Z3359,(R (R Z5567 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6024,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),(R Z6848 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2326 109),Z7784,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z4043 u62 62)⟩,⟨⟨Z365,(R (R Z6314 u16 16) u80 80),Z365,Z365⟩,⟨(R u29 Z1470 29),(R Z7203 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u60 (R u20 Z2648 20) 60),(R (R Z4654 u42 42) u48 48)⟩,⟨⟨Z767,(R (R Z6490 u64 64) u88 88),Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z3018 63),(R Z5253 u48 48)⟩,⟨⟨(R u93 Z1076 93),Z6680,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R Z7645 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3512,(R Z5658 u48 48)⟩⟩,⟨⟨⟨Z180,Z6080,Z180,Z180⟩,⟨Z1348,(R Z6868 u64 64),Z1348,Z1348⟩,⟨(R u113 Z2510 113),Z7819,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4334 u38 38)⟩,⟨⟨(R u65 Z452 65),(R Z6354 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1496 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u120 Z2774 120),Z4778⟩,⟨⟨Z926,Z6534,Z926,Z926⟩,⟨Z1761,Z7495,Z1761,Z1761⟩,(R u60 Z3068 60),(R Z5426 u48 48)⟩,⟨⟨Z1139,(R (R Z6779 u16 16) u80 80),Z1139,Z1139⟩,⟨(R u109 Z2110 109),Z7688,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3596,(R (R Z5720 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5738 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),(R (R Z6784 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2133,(R Z7697 u104 104),Z2133,Z2133⟩,Z3617⟩,⟨⟨(R u65 Z221 65),Z6108,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,Z6874,Z1356,Z1356⟩,(R u113 Z2517 113),Z4374⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z6368,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u29 Z1502 29),(R (R Z7406 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2785,Z4802⟩,⟨⟨(R Z933 u84 84),Z6546,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,(R Z7505 u88 88),Z1789,Z1789⟩,(R (R u60 Z3078 60) u64 64),(R Z5445 u38 38)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5838 u42 42) u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1191,(R Z6806 u88 88),Z1191,Z1191⟩,⟨Z2225,Z7734,Z2225,Z2225⟩,Z3767⟩,⟨⟨(R Z297 u78 78),Z6142,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1391,Z6957,Z1391,Z1391⟩,(R u113 Z2554 113),(R Z4495 u48 48)⟩,⟨⟨(R u76 Z544 76),Z6424,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1564 29),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z4844 u48 48)⟩,⟨⟨(R u20 Z993 20),Z6590,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1826,Z7552,Z1826,Z1826⟩,Z3306,(R Z5516 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5994,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1213 20),(R Z6831 u104 104),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u76 Z2281 76),(R Z7767 u64 64),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3880⟩,⟨⟨(R Z348 u103 103),(R Z6262 u104 104),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,(R u113 Z2605 113),(R Z4583 u62 62)⟩,⟨⟨(R u76 Z615 76),(R (R Z6464 u88 88) u104 104),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2991,Z5211⟩,⟨⟨(R u20 Z1009 20),Z6644,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1853,(R Z7597 u104 104),Z1853,Z1853⟩,Z3422,(R Z5601 u42 42)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6042 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R Z6855 u64 64),Z1322,Z1322⟩,⟨Z2467,(R Z7799 u104 104),Z2467,Z2467⟩,Z4216⟩,⟨⟨(R Z379 u16 16),(R (R Z6326 u16 16) u80 80),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2708 113),(R Z4686 u62 62)⟩,⟨⟨Z776,Z6500,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7472 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3048 u124 124) u127 127),(R Z5272 u48 48)⟩,⟨⟨Z1107,Z6704,Z1107,Z1107⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7654 u88 88),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3540,(R Z5674 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5756 u38 38) u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,(R (R Z6788 u16 16) u80 80),Z1154,Z1154⟩,⟨(R Z2183 u110 110),(R Z7705 u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3633⟩,⟨⟨Z244,Z6118,Z244,Z244⟩,⟨Z1360,(R (R Z6933 u16 16) u80 80),Z1360,Z1360⟩,Z2522,(R Z4388 u38 38)⟩,⟨⟨(R u76 Z500 76),Z6386,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7412 u16 16) u80 80),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u63 (R u39 Z2807 39) 63),(R Z4808 u48 48)⟩,⟨⟨(R u20 Z945 20),Z6556,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R Z1813 u103 103),(R (R Z7511 u64 64) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3195,(R Z5459 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5960,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),Z6812,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2238,(R Z7741 u104 104),Z2238,Z2238⟩,Z3813⟩,⟨⟨Z306,Z6150,Z306,Z306⟩,⟨Z1407,(R Z6973 u88 88),Z1407,Z1407⟩,(R u113 Z2558 113),(R Z4526 u42 42)⟩,⟨⟨Z555,Z6434,Z555,Z555⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2927 113),(R Z4857 u62 62)⟩,⟨⟨(R u20 Z997 20),(R Z6606 u104 104),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,Z7557,Z1830,Z1830⟩,Z3327,(R Z5537 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6004,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),(R Z6840 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2319 109),(R Z7773 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3884⟩,⟨⟨(R Z352 u103 103),(R (R Z6298 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z7080 u16 16) u80 80),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u113 Z2615 113),(R Z4600 u38 38)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6474 u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,(R (R Z7457 u16 16) u80 80),Z1639,Z1639⟩,(R Z2995 u124 124),Z5224⟩,⟨⟨Z1042,Z6658,Z1042,Z1042⟩,⟨Z1860,(R Z7633 u88 88),Z1860,Z1860⟩,Z3455,(R (R Z5620 u38 38) u48 48)⟩⟩,⟨⟨⟨Z141,(R Z6054 u88 88),Z141,Z141⟩,⟨Z1329,(R Z6859 u104 104),Z1329,Z1329⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R Z7804 u104 104),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,(R Z4247 u62 62)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z6336 u16 16) u80 80),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1489 93),(R (R Z7342 u64 64) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2756 u56 56) u62 62),(R (R Z4702 u48 48) u62 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6512,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1736 u42 42),(R (R Z7481 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u60 Z3055 60),(R (R Z5293 u42 42) u48 48)⟩,⟨⟨Z1116,(R Z6719 u88 88),Z1116,Z1116⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7662 u88 88) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3566,(R Z5693 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5774 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z6793,Z1167,Z1167⟩,⟨(R Z2188 u110 110),Z7712,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3641⟩,⟨⟨Z276,Z6126,Z276,Z276⟩,⟨Z1375,(R (R Z6941 u16 16) u80 80),Z1375,Z1375⟩,(R u49 Z2529 49),Z4422⟩,⟨⟨Z512,(R Z6404 u88 88),Z512,Z512⟩,⟨(R u93 Z1531 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u120 Z2867 120),(R Z4817 u38 38)⟩,⟨⟨(R Z983 u84 84),(R Z6570 u104 104),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,Z7525,Z1818,Z1818⟩,(R Z3208 u110 110),(R Z5475 u38 38)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z6819 u88 88),Z1200,Z1200⟩,⟨Z2242,(R Z7745 u104 104),Z2242,Z2242⟩,Z3830⟩,⟨⟨(R u39 Z320 39),Z6162,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1411,Z6990,Z1411,Z1411⟩,(R u49 Z2587 49),(R Z4535 u48 48)⟩,⟨⟨(R u76 Z600 76),(R Z6446 u64 64),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1582 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2942,(R (R Z4871 u38 38) u48 48)⟩,⟨⟨(R u20 Z1001 20),(R Z6620 u104 104),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1834,(R (R Z7570 u88 88) u104 104),Z1834,Z1834⟩,Z3339,(R (R Z5552 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6014,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z6845,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2323 109),Z7778,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z4006⟩,⟨⟨Z359,(R (R Z6306 u16 16) u80 80),Z359,Z359⟩,⟨(R u76 Z1451 76),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u76 Z1451 76),(R u76 Z1451 76)⟩,Z2628,(R (R Z4614 u38 38) u62 62)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z6484 u88 88),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u63 (R u60 Z3005 60) 63),(R Z5240 u42 42)⟩,⟨⟨(R u29 Z1056 29),Z6668,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1867 u104 104),(R (R Z7642 u64 64) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3496,(R Z5641 u62 62)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z6066,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1344,Z6863,Z1344,Z1344⟩,⟨(R u113 Z2507 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4322⟩,⟨⟨(R u1 Z420 1),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1493 93),Z7393,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2768,Z4773⟩,⟨⟨Z883,Z6524,Z883,Z883⟩,⟨Z1756,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1756,Z1756⟩,(R u60 Z3062 60),(R (R Z5305 u48 48) u62 62)⟩,⟨⟨Z1127,Z6769,Z1127,Z1127⟩,⟨(R u39 Z1996 39),(R (R Z7672 u64 64) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3577,(R Z5712 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5800 u38 38) u42 42) u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1173,Z6800,Z1173,Z1173⟩,⟨Z2199,Z7721,Z2199,Z2199⟩,Z3722⟩,⟨⟨Z289,Z6134,Z289,Z289⟩,⟨Z1383,Z6950,Z1383,Z1383⟩,(R u113 Z2550 113),(R Z4462 u62 62)⟩,⟨⟨(R u76 Z539 76),Z6414,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u120 (R Z2887 u104 104) 120),Z4832⟩,⟨⟨Z988,Z6578,Z988,Z988⟩,⟨Z1822,Z7536,Z1822,Z1822⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5489 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1206 20),(R Z6823 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u76 Z2272 76),Z7749,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3864⟩,⟨⟨Z332,Z6212,Z332,Z332⟩,⟨(R u20 Z1415 20),(R (R Z7068 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u49 Z2591 49),(R Z4555 u38 38)⟩,⟨⟨(R u76 Z611 76),(R Z6456 u88 88),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1604 u127 127),(R (R Z7446 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2978,(R Z4889 u48 48)⟩,⟨⟨(R u20 Z1005 20),Z6630,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1838,Z7579,Z1838,Z1838⟩,Z3373,(R Z5572 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6026 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),Z6849,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7785,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z4194⟩,⟨⟨Z366,(R (R Z6316 u16 16) u80 80),Z366,Z366⟩,⟨(R u29 Z1473 29),(R Z7240 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u120 Z2660 120),(R (R Z4655 u42 42) u48 48)⟩,⟨⟨(R Z771 u80 80),(R (R Z6492 u64 64) u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3041,(R Z5259 u38 38)⟩,⟨⟨(R u93 Z1077 93),Z6690,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R Z7646 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3527,(R Z5663 u38 38)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6082,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1349,Z6869,Z1349,Z1349⟩,⟨(R u113 Z2512 113),Z7820,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z4336 u38 38)⟩,⟨⟨Z455,(R Z6356 u88 88),Z455,Z455⟩,⟨(R u93 Z1497 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2775 120),(R Z4779 u48 48)⟩,⟨⟨Z927,Z6536,Z927,Z927⟩,⟨Z1762,Z7496,Z1762,Z1762⟩,(R u60 Z3072 60),(R Z5434 u38 38)⟩,⟨⟨Z1140,(R (R Z6780 u16 16) u80 80),Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R Z7689 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3613,(R (R Z5723 u38 38) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5741 u62 62),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1146,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1146,Z1146⟩,⟨Z2176,Z7699,Z2176,Z2176⟩,Z3619⟩,⟨⟨(R u65 Z227 65),(R (R Z6110 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,Z6875,Z1357,Z1357⟩,(R u113 Z2518 113),Z4378⟩,⟨⟨(R u76 Z488 76),Z6378,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7409 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,Z2787,(R Z4804 u38 38)⟩,⟨⟨Z934,Z6548,Z934,Z934⟩,⟨Z1799,(R Z7506 u88 88),Z1799,Z1799⟩,(R u109 (R u93 Z3141 93) 109),(R Z5449 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5845 u42 42) u48 48) u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1192,Z6807,Z1192,Z1192⟩,⟨Z2235,Z7738,Z2235,Z2235⟩,Z3769⟩,⟨⟨(R Z298 u78 78),Z6144,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1394,(R Z6959 u88 88),Z1394,Z1394⟩,(R u113 Z2555 113),(R Z4506 u62 62)⟩,⟨⟨(R u76 Z545 76),Z6426,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1565 29),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2893,(R Z4850 u38 38)⟩,⟨⟨(R u20 Z994 20),Z6594,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1827,Z7553,Z1827,Z1827⟩,(R u120 Z3310 120),Z5521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5996,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1215,Z6833,Z1215,Z1215⟩,⟨(R u76 Z2283 76),(R Z7769 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3881⟩,⟨⟨(R Z349 u103 103),Z6278,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u20 Z1424 20),(R (R Z7076 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2612 113),(R Z4584 u62 62)⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z6468 u88 88),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7454 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2992,(R Z5213 u38 38)⟩,⟨⟨(R u20 Z1010 20),Z6648,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1854,Z7603,Z1854,Z1854⟩,Z3424,(R Z5603 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6046,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R Z6856 u104 104),Z1323,Z1323⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z7800 u104 104),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,(R Z4219 u38 38)⟩,⟨⟨Z380,(R (R Z6328 u16 16) u80 80),Z380,Z380⟩,⟨(R u93 Z1486 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2713 113),(R Z4687 u62 62)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6502 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1712,Z1712⟩,(R Z3049 u124 124),(R (R Z5278 u38 38) u42 42)⟩,⟨⟨Z1108,(R Z6708 u64 64),Z1108,Z1108⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7655 u88 88),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3542,(R (R Z5675 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5768 u42 42),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R (R Z6789 u16 16) u80 80),Z1155,Z1155⟩,⟨(R Z2184 u110 110),(R Z7706 u104 104),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3635⟩,⟨⟨Z247,Z6120,Z247,Z247⟩,⟨Z1368,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1368,Z1368⟩,(R u49 Z2525 49),(R Z4402 u48 48)⟩,⟨⟨(R u76 Z501 76),Z6394,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1527 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 Z2817 120),(R Z4811 u62 62)⟩,⟨⟨Z962,Z6560,Z962,Z962⟩,⟨(R Z1814 u103 103),Z7513,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z3205 u110 110),(R Z5464 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5968,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1197 u88 88),Z6813,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2239,(R Z7742 u104 104),Z2239,Z2239⟩,Z3816⟩,⟨⟨Z308,Z6154,Z308,Z308⟩,⟨Z1408,(R (R Z6974 u88 88) u104 104),Z1408,Z1408⟩,Z2575,Z4530⟩,⟨⟨Z557,Z6436,Z557,Z557⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2933 113),(R Z4863 u48 48)⟩,⟨⟨(R u20 Z998 20),(R Z6608 u104 104),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z7562,Z1831,Z1831⟩,Z3328,(R Z5540 u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6006,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1261 29),Z6841,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2320 109),(R Z7774 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3885⟩,⟨⟨Z353,(R (R Z6300 u16 16) u80 80),Z353,Z353⟩,⟨Z1440,Z7091,Z1440,Z1440⟩,(R u113 Z2616 113),(R (R Z4602 u38 38) u48 48)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6476 u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,(R (R Z7458 u16 16) u80 80),Z1645,Z1645⟩,(R Z2996 u124 124),Z5225⟩,⟨⟨(R u29 Z1044 29),Z6660,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,(R (R Z7635 u88 88) u104 104),Z1864,Z1864⟩,Z3456,(R (R Z5623 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z6056 u88 88),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1330,(R Z6860 u104 104),Z1330,Z1330⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R Z7805 u104 104),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,(R Z4248 u62 62)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z6340 u16 16) u80 80),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1490 93),Z7353,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2757 u38 38) u56 56),(R (R Z4703 u48 48) u62 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u60 Z3056 60),(R (R Z5296 u42 42) u62 62)⟩,⟨⟨Z1117,Z6725,Z1117,Z1117⟩,⟨(R u39 Z1983 39),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3572,(R Z5696 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5777 u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1169,(R Z6794 u88 88),Z1169,Z1169⟩,⟨Z2189,Z7715,Z2189,Z2189⟩,Z3642⟩,⟨⟨Z277,Z6128,Z277,Z277⟩,⟨Z1376,(R (R Z6944 u16 16) u80 80),Z1376,Z1376⟩,(R u49 Z2530 49),Z4426⟩,⟨⟨Z531,Z6406,Z531,Z531⟩,⟨(R u93 Z1533 93),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u120 Z2868 120),Z4820⟩,⟨⟨(R Z984 u84 84),(R Z6572 u104 104),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z7532,Z1819,Z1819⟩,(R Z3209 u110 110),(R (R Z5476 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1202 20),(R Z6820 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u60 Z2250 60),(R Z7746 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3854⟩,⟨⟨Z328,Z6164,Z328,Z328⟩,⟨Z1412,Z7004,Z1412,Z1412⟩,(R u49 Z2588 49),(R Z4536 u48 48)⟩,⟨⟨(R u76 Z601 76),(R Z6448 u64 64),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1590 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2946,(R (R Z4874 u38 38) u62 62)⟩,⟨⟨(R u20 Z1002 20),(R Z6622 u104 104),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1835,(R Z7572 u88 88),Z1835,Z1835⟩,Z3351,(R (R Z5554 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6016,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z6846,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2324 109),(R Z7781 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z4016 u38 38)⟩,⟨⟨Z360,(R (R Z6310 u16 16) u80 80),Z360,Z360⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z7193 u16 16) u80 80),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u60 (R u20 Z2637 20) 60),(R (R Z4615 u38 38) u62 62)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z6486 u88 88),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u63 (R u60 Z3006 60) 63),(R Z5242 u48 48)⟩,⟨⟨(R u29 Z1057 29),(R Z6672 u64 64),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1869 u104 104),(R Z7643 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3498,(R (R Z5645 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z6070 u104 104),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1346,Z6864,Z1346,Z1346⟩,⟨(R u113 Z2508 113),(R (R Z7817 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4326⟩,⟨⟨(R u65 Z434 65),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u120 Z2771 120),(R Z4775 u38 38)⟩,⟨⟨(R u20 Z894 20),Z6528,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1759,(R Z7489 u88 88),Z1759,Z1759⟩,(R u60 Z3066 60),Z5420⟩,⟨⟨Z1128,Z6770,Z1128,Z1128⟩,⟨(R u39 Z2037 39),(R (R Z7677 u64 64) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3589,(R Z5715 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5802 u38 38) u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1174,Z6801,Z1174,Z1174⟩,⟨Z2209,(R Z7722 u64 64),Z2209,Z2209⟩,Z3756⟩,⟨⟨Z292,Z6136,Z292,Z292⟩,⟨Z1384,Z6952,Z1384,Z1384⟩,(R u113 Z2551 113),Z4470⟩,⟨⟨(R u76 Z541 76),Z6416,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1555 29),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z4833 u48 48)⟩,⟨⟨(R u20 Z990 20),Z6580,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1823,Z7537,Z1823,Z1823⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z5494 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5988,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1207 20),(R (R Z6828 u64 64) u88 88),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2273,Z7754,Z2273,Z2273⟩,Z3866⟩,⟨⟨Z334,(R (R Z6236 u16 16) u80 80),Z334,Z334⟩,⟨(R u60 Z1417 60),(R (R Z7069 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2602 113),(R Z4556 u38 38)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z6458 u88 88),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1606,(R (R Z7447 u16 16) u80 80),Z1606,Z1606⟩,Z2979,(R Z4892 u62 62)⟩,⟨⟨(R u20 Z1006 20),Z6632,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1847,Z7582,Z1847,Z1847⟩,Z3375,(R Z5575 u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6028 u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1304,Z6850,Z1304,Z1304⟩,⟨(R u109 Z2409 109),(R Z7786 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z4202⟩,⟨⟨Z369,(R (R (R Z6318 u16 16) u80 80) u104 104),Z369,Z369⟩,⟨(R u29 Z1477 29),(R Z7269 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4666 u42 42) u62 62)⟩,⟨⟨(R Z772 u80 80),Z6494,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3045,(R Z5261 u42 42)⟩,⟨⟨(R u93 Z1082 93),Z6692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R (R Z7651 u64 64) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3528,Z5666⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6086,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1353,Z6871,Z1353,Z1353⟩,⟨(R u113 Z2513 113),Z7821,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z4350 u48 48)⟩,⟨⟨Z459,Z6358,Z459,Z459⟩,⟨(R u93 Z1498 93),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u120 Z2776 120),Z4799⟩,⟨⟨(R Z930 u84 84),(R Z6538 u104 104),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1763,(R Z7500 u64 64),Z1763,Z1763⟩,(R (R u60 Z3073 60) u64 64),(R Z5436 u42 42)⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2116 109),Z7691,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3614,(R Z5732 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5745 u48 48) u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),(R (R Z6786 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2177,Z7703,Z2177,Z2177⟩,Z3620⟩,⟨⟨(R u65 Z232 65),(R (R Z6112 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,(R (R Z6886 u16 16) u80 80),Z1358,Z1358⟩,(R u113 Z2519 113),Z4382⟩,⟨⟨(R u76 Z489 76),Z6380,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u63 Z2802 63),(R Z4806 u42 42)⟩,⟨⟨Z936,Z6552,Z936,Z936⟩,⟨Z1800,(R Z7508 u88 88),Z1800,Z1800⟩,(R u109 (R u93 Z3150 93) 109),(R Z5455 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5855 u48 48) u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z6808,Z1193,Z1193⟩,⟨Z2236,Z7739,Z2236,Z2236⟩,Z3774⟩,⟨⟨(R Z299 u78 78),Z6146,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1395,Z6965,Z1395,Z1395⟩,(R u113 Z2556 113),Z4515⟩,⟨⟨(R u76 Z546 76),Z6428,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2895 49),Z4853⟩,⟨⟨(R u20 Z995 20),(R Z6600 u64 64),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1828,Z7555,Z1828,Z1828⟩,(R (R Z3313 u124 124) u127 127),Z5526⟩⟩,⟨⟨⟨Z88,(R Z5998 u104 104),Z88,Z88⟩,⟨(R u20 Z1218 20),Z6837,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u76 Z2286 76),(R Z7770 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3882⟩,⟨⟨(R Z350 u103 103),Z6280,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u60 Z1426 60),(R (R Z7077 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2613 113),(R (R Z4596 u38 38) u42 42)⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z6470 u88 88),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R Z2993 u124 124),(R Z5215 u42 42)⟩,⟨⟨(R u20 Z1011 20),Z6654,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1858,Z7618,Z1858,Z1858⟩,Z3451,(R Z5612 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,(R Z6857 u104 104),Z1327,Z1327⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z7802 u64 64) u104 104),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,(R Z4235 u48 48)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z6330 u16 16) u80 80),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1487 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2731,(R Z4688 u62 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6504 u104 104),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z7477 u16 16) u80 80),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R (R Z3050 u124 124) u127 127),(R (R Z5280 u38 38) u48 48)⟩,⟨⟨Z1111,(R (R Z6716 u16 16) u80 80),Z1111,Z1111⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7659 u64 64) u88 88),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3563,(R Z5687 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5769 u42 42) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1158,(R (R Z6791 u16 16) u80 80),Z1158,Z1158⟩,⟨(R Z2185 u110 110),(R Z7709 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3637⟩,⟨⟨(R u14 Z261 14),(R Z6122 u88 88),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1370,(R (R Z6935 u16 16) u80 80),Z1370,Z1370⟩,(R u49 Z2527 49),(R Z4403 u48 48)⟩,⟨⟨Z505,(R Z6398 u64 64),Z505,Z505⟩,⟨(R u93 Z1528 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 Z2820 120),Z4815⟩,⟨⟨Z979,Z6564,Z979,Z979⟩,⟨Z1815,Z7516,Z1815,Z1815⟩,Z3206,(R Z5468 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5970 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R Z6817 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2240,(R Z7743 u104 104),Z2240,Z2240⟩,Z3817⟩,⟨⟨(R u39 Z309 39),Z6156,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1409,(R Z6975 u88 88),Z1409,Z1409⟩,(R u49 Z2579 49),Z4531⟩,⟨⟨Z564,Z6440,Z564,Z564⟩,⟨(R u93 Z1580 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2934 113),(R (R Z4869 u38 38) u42 42)⟩,⟨⟨(R u20 Z999 20),(R Z6614 u104 104),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1832,(R Z7567 u88 88),Z1832,Z1832⟩,Z3333,(R Z5542 u38 38)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6008,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1267 29),Z6842,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2321 109),(R (R Z7775 u64 64) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3886⟩,⟨⟨Z356,(R (R (R Z6302 u16 16) u80 80) u88 88),Z356,Z356⟩,⟨(R u76 Z1442 76),(R Z7107 u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2617 113),(R (R Z4603 u38 38) u48 48)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z6478 u88 88),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7459 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2998 u124 124),(R Z5228 u42 42)⟩,⟨⟨(R u29 Z1050 29),Z6662,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1865 u104 104),(R Z7637 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3460,(R (R Z5633 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6058,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1335,(R Z6861 u104 104),Z1335,Z1335⟩,⟨(R u49 Z2505 49),(R Z7806 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z4314⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z6342 u16 16) u80 80),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),(R Z7354 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u120 Z2762 120),(R (R Z4704 u48 48) u62 62)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z7484 u16 16) u80 80),Z1749,Z1749⟩,(R u60 Z3060 60),(R Z5298 u48 48)⟩,⟨⟨Z1118,(R (R Z6733 u16 16) u80 80),Z1118,Z1118⟩,⟨(R u39 Z1984 39),(R Z7667 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3574,(R (R Z5700 u48 48) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5781 u48 48) u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1170,Z6795,Z1170,Z1170⟩,⟨Z2197,Z7716,Z2197,Z2197⟩,Z3691⟩,⟨⟨Z285,Z6130,Z285,Z285⟩,⟨Z1380,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1380,Z1380⟩,(R u49 Z2532 49),Z4431⟩,⟨⟨(R Z534 u12 12),Z6408,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1535 93),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u120 Z2871 120),(R Z4821 u48 48)⟩,⟨⟨(R Z985 u84 84),Z6574,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,Z7533,Z1820,Z1820⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5479 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5982 u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R (R Z6821 u88 88) u104 104),Z1203,Z1203⟩,⟨Z2269,(R (R Z7747 u64 64) u104 104),Z2269,Z2269⟩,Z3860⟩,⟨⟨Z329,(R Z6168 u64 64),Z329,Z329⟩,⟨Z1413,(R Z7011 u104 104),Z1413,Z1413⟩,(R u49 Z2589 49),(R Z4546 u62 62)⟩,⟨⟨(R u76 Z605 76),(R Z6450 u88 88),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1591 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u60 Z2950 60),(R Z4883 u42 42)⟩,⟨⟨(R u20 Z1003 20),(R Z6624 u104 104),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1836,(R (R Z7577 u64 64) u88 88),Z1836,Z1836⟩,Z3352,(R Z5566 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R Z6847 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2325 109),Z7783,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z4042 u62 62)⟩,⟨⟨Z363,(R (R Z6312 u16 16) u80 80),Z363,Z363⟩,⟨(R u29 Z1468 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u60 (R u20 Z2643 20) 60),(R Z4651 u42 42)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z6488 u88 88),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 Z3009 60),(R Z5251 u42 42)⟩,⟨⟨(R u93 Z1070 93),Z6676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u104 104),(R (R Z7644 u88 88) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3506,Z5657⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6078,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1347,Z6865,Z1347,Z1347⟩,⟨(R u113 Z2509 113),Z7818,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z4333 u38 38)⟩,⟨⟨(R u65 Z440 65),Z6350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1495 93),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u120 Z2773 120),(R Z4777 u42 42)⟩,⟨⟨Z908,(R Z6530 u64 64),Z908,Z908⟩,⟨Z1760,Z7490,Z1760,Z1760⟩,(R u60 Z3067 60),(R Z5422 u38 38)⟩,⟨⟨Z1138,(R Z6771 u104 104),Z1138,Z1138⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R Z7687 u64 64) u88 88),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,Z3591,(R Z5719 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5805 u38 38) u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,Z6804,Z1186,Z1186⟩,⟨(R (R Z2210 u41 41) u47 47),Z7730,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,Z3763⟩,⟨⟨(R Z294 u78 78),(R Z6138 u104 104),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1385,Z6953,Z1385,Z1385⟩,(R u113 Z2552 113),Z4475⟩,⟨⟨(R u76 Z542 76),(R Z6418 u104 104),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1556 29),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z4840 u38 38)⟩,⟨⟨(R u20 Z991 20),Z6586,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z7546,Z1824,Z1824⟩,(R u120 Z3304 120),(R Z5497 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5990,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1209,Z6829,Z1209,Z1209⟩,⟨(R u76 Z2275 76),Z7756,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3868⟩,⟨⟨Z340,Z6238,Z340,Z340⟩,⟨(R u20 Z1418 20),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u113 Z2603 113),(R Z4563 u42 42)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z6460 u88 88),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z7451 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2989,(R (R Z4896 u48 48) u62 62)⟩,⟨⟨(R u20 Z1007 20),Z6636,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1848,Z7586,Z1848,Z1848⟩,Z3395,(R (R Z5579 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6030,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,Z6853,Z1307,Z1307⟩,⟨(R u109 Z2412 109),(R Z7795 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z4210⟩,⟨⟨Z372,(R (R (R Z6320 u16 16) u80 80) u104 104),Z372,Z372⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2682 49),(R (R Z4667 u42 42) u62 62)⟩,⟨⟨(R Z773 u80 80),Z6496,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z3046 u124 124) u127 127),(R Z5263 u48 48)⟩,⟨⟨(R u93 Z1083 93),Z6696,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R (R Z7652 u88 88) u104 104),Z1960,Z1960⟩,Z3531,(R Z5667 u48 48)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6090,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1354,Z6872,Z1354,Z1354⟩,⟨(R u113 Z2514 113),Z7830,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4362 u62 62)⟩,⟨⟨(R u14 Z465 14),Z6362,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1499 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2777,Z4800⟩,⟨⟨(R Z931 u84 84),(R Z6540 u104 104),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,(R Z7501 u88 88),Z1765,Z1765⟩,(R (R u60 Z3074 60) u64 64),(R Z5438 u48 48)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),Z7693,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3615,(R (R Z5733 u42 42) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19930 ok19930)
