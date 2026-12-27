import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s39455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 7231952421693516349462) (lf 57349)) (node (lf 1324114368627269666) (lf 15033565280) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 44535120453641) (lf 864786791067549742) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 10402529328) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7305658333200028598407) (lf 138549405024380) (lf 135253218738246) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 900812294651969560) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 972862740790706184) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722499121) (lf 140754334302278) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96216999387271) (lf 13422362691) (lf 1044926379994775590) (lf 96216999387271)) (node (lf 855785096216887446) (lf 1134992876326453276) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 123709622509769) (lf 1071941932995690510) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 8707601867903835865096) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 900818892459933748) (lf 8707755023276515573828) (lf 10330428896601853558792)) (node (lf 16980091053) (lf 94569274900524) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 14496784472) (lf 827427) (lf 827427)) (node (lf 3326245) (lf 118756785979406) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3342703) (lf 134151425392676) (lf 1335435)) (node (lf 128105521160359) (lf 1080958478233501740) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 1008905279020564532) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 1130511270958104632) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454789) (lf 900827138058944536) (lf 130857453863016) (lf 92918464454789)) (node (lf 1466419) (lf 8264952076524132401176) (lf 1466419) (lf 1466419)) (node (lf 16443449541) (lf 1130484879725854732) (lf 16443449541) (lf 16443449541)) (node (lf 7852679219) (lf 1130531064315183192) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 107213927809068) (lf 972878680487821360) (lf 12013707411)) (node (lf 12416524441) (lf 95669054717996) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 828747553519894548) (lf 1810587) (lf 1810587)) (node (lf 141304157569248) (lf 891787498379329544) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 972878684850667656) (lf 1135014321366990912) (lf 1062958370958999622) (lf 972878684850667656)) (node (lf 1441187618913452080) (lf 1135012670488936512) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 137999715532836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 882783597659455502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 655408) (lf 9463472261)) (node (lf 15772000427) (lf 1135012668878323776) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 8855401035659521736776) (lf 1925323) (lf 1925323)) (node (lf 139104396091621) (lf 1130512371275055172) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 92369916755996) (lf 7305658340891777351716) (lf 1006739467)) (node (lf 64324987297813) (lf 109961632350236) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 85221547048972) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 1071986464089030764) (lf 16443547829) (lf 16443547829))) (node (node (lf 86321931657349) (lf 878297596391964716) (lf 135247849717808) (lf 86321931657349)) (node (lf 1548443) (lf 138550143057966) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 10403102742) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 90169349013516) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873420) (lf 1135030262339436640) (lf 140753326932048) (lf 990895282651873420)) (node (lf 1728707) (lf 783720898263105580) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 17181081620) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543626759) (lf 94567664214060) (lf 17181376568) (lf 1543626759)) (node (lf 130303739076749) (lf 702645109854011416) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 10402988040) (lf 16040648847) (lf 16040648847)) (node (lf 132507192090799) (lf 140754334285892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95117487743109) (lf 1134996726765027356) (lf 8560118002699601379364) (lf 95117487743109)) (node (lf 9002839869819446395028) (lf 8855211860285916020764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 16845488142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597305) (lf 6124994647185017716744) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268893319) (lf 1135014320024813612) (lf 1153029269094957112) (lf 10268893319)) (node (lf 4362575901) (lf 123158724870216) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 11007123492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162391) (lf 891789697402585100) (lf 3162391) (lf 3162391))) (node (node (lf 99517413531813) (lf 92369446895644) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 900814488574951468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 1130531060959739942) (lf 7986798631) (lf 7986798631)) (node (lf 3342673) (lf 90170020102166) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 1098960780235767830) (lf 548871)) (node (lf 11745435815) (lf 95668787085358) (lf 11745435815) (lf 11745435815)) (node (lf 48933703852101) (lf 1008901980485681198) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474212521) (lf 127553751547952) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9740205143286557491204) (lf 10201096216) (lf 15838576720) (lf 9740205143286557491204)) (node (lf 1071952929991475342) (lf 6641602569237720039448) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 1062934733338279944) (lf 16309215443) (lf 16309215443)) (node (lf 13577312604388730732592) (lf 138004279394384) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745222791) (lf 14362001475) (lf 1153022670817132582) (lf 11745222791)) (node (lf 1107989974287171734) (lf 8855446047466539712540) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272217) (lf 1107970730014720014) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345131196) (lf 882780298319101960) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84122774184073) (lf 963869287243235380) (lf 1044942872669454404) (lf 84122774184073)) (node (lf 532543) (lf 1135001675372658732) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 15838961772) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 135249460641806) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 107763280150566) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 95667175915566) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 9298167918430513791028) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 138001057972280) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110512261111941) (lf 963859940656201752) (lf 134156257230956) (lf 110512261111941)) (node (lf 16308936883) (lf 7896107267041817853976) (lf 16308936883) (lf 16308936883)) (node (lf 14832672917) (lf 738675560435449868) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056519836713138) (lf 1130537661385048152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 109964250382408) (lf 972885277557686320) (lf 7748434236364146507923)) (node (lf 106115288604825) (lf 11543347244) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826971) (lf 891797948303196180) (lf 1826971) (lf 1826971)) (node (lf 141303352131776) (lf 972852292208951304) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1269907) (lf 1080973874818842696) (lf 140750776565830) (lf 1269907)) (node (lf 1153027620231151800) (lf 1080973873006903368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130511269615927332) (lf 7047258181) (lf 7047258181)) (node (lf 3522875) (lf 8707908115977032499214) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 15972810800) (lf 10000375941)) (node (lf 26941055131661) (lf 1135017066924834888) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 1135024762163740748) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399416036) (lf 1130522266879852612) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 828752495148138532) (lf 13624270987)) (node (lf 101716973740197) (lf 131951865233436) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1130531059214909452) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 1130537662861443182) (lf 974951) (lf 974951))) (node (node (lf 10268876933) (lf 864785697394393132) (lf 1071984262045827120) (lf 10268876933)) (node (lf 1564827) (lf 117659824472116) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 85222217875478) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 9395896332) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 10201727000) (lf 140753998102608) (lf 352291)) (node (lf 11953832472922519257092) (lf 7084360466799689891884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547813) (lf 91269867372582) (lf 16443547813) (lf 16443547813)) (node (lf 3227975) (lf 1044916484390125588) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 98966986424372) (lf 127556503011396) (lf 4764917767)) (node (lf 1062944631225090188) (lf 94568200896536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130855441318030) (lf 747682759421771784) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040943791) (lf 1130522267014070342) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 11544059948) (lf 8560172045895129923620) (lf 702640716170477700)) (node (lf 12416606359) (lf 8855220867485170778140) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348809) (lf 85221681004558) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862694456) (lf 9127198728) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14429642887) (lf 900815593925050414) (lf 1062950674377605176) (lf 14429642887)) (node (lf 8389107765) (lf 15033172044) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098192) (lf 1269808) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490073) (lf 1071933684510752780) (lf 3490073) (lf 3490073))) (node (node (lf 125906229469349) (lf 900805697045331996) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 9298059827641410191404) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 135249997512726) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 101166076067876) (lf 1204357)) (node (lf 15503532199) (lf 117659019640918) (lf 15503532199) (lf 15503532199)) (node (lf 48933166948361) (lf 9298122879135705120814) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855486620552901755048) (lf 130852286480432) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1188989885655097348) (lf 878296495538143256) (lf 2097232) (lf 1188989885655097348)) (node (lf 62125695688749) (lf 8264916047727113371672) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443449555) (lf 1098963530357309448) (lf 16443449555) (lf 16443449555)) (node (lf 141303419347177) (lf 138004682096720) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724123619464) (lf 15033983072) (lf 972868784883367974) (lf 79724123619464)) (node (lf 4362543157) (lf 12080971828) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 9932333076) (lf 778333) (lf 778333)) (node (lf 210014640652382) (lf 1071931485487235080) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 101715094446217) (lf 900825489529700416) (lf 1107993268392165444) (lf 101715094446217)) (node (lf 1564847) (lf 1080959579355742254) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 16846323828) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 6789140487533087719438) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 127554489745446) (lf 2483101701)) (node (lf 1044928033423917192) (lf 900818891184865332) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258756) (lf 963875879145537600) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722466349) (lf 1071957876786708536) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 110512261243017) (lf 1080953530968047640) (lf 135255903092846) (lf 110512261243017)) (node (lf 1482805) (lf 8855401009271242670104) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691476) (lf 85221546786828) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566517) (lf 1062977065811017832) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 117659019796566) (lf 108857020432432) (lf 29139004497941)) (node (lf 516147) (lf 138550008840236) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 972862741596012564) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 1107960283043332104) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 123156241842252) (lf 1062968266563715152) (lf 10478164980977407000588)) (node (lf 140750441906360) (lf 131952670539852) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693605) (lf 1130522264732368932) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 107762072190996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 83572547936280) (lf 107764488110136) (lf 13221666949)) (node (lf 59926672416781) (lf 138548129792076) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 9298240000213807661152) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 1130533261996294212) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42333143932939) (lf 900805692213452828) (lf 1062939679261065252) (lf 42333143932939)) (node (lf 134702859493557) (lf 963862689703706652) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 1130534357749841932) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 1130538762775740532) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12147990677) (lf 94568939356204) (lf 140753326932016) (lf 12147990677)) (node (lf 2056371) (lf 109964048269376) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 135249326424076) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 810731505474502680) (lf 1400995) (lf 1400995)) (node (lf 15369576645) (lf 8264952087519248678956) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167)) (node (lf 3391821) (lf 9002839851673342902292) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 109964250185800) (lf 135253084520516) (lf 11208302727)) (node (lf 26941189349415) (lf 109961363914776) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395977) (lf 828747552714588168) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1130533262130511942) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 774704907479523460) (lf 13087653934) (lf 9002902910864219226148) (lf 774704907479523460)) (node (lf 16577454265) (lf 864776895462899740) (lf 16577454265) (lf 16577454265)) (node (lf 5973401625) (lf 891797947900542990) (lf 5973401625) (lf 5973401625)) (node (lf 2056435) (lf 9127460872) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301653) (lf 1008901984982138926) (lf 8781623057767711047736) (lf 31337759301653)) (node (lf 12953559221) (lf 131955757547606) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 13154607172) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473693) (lf 9003074034455920082956) (lf 3473693) (lf 3473693))) (node (node (lf 125905692565637) (lf 1376400) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 1135001672419475500) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1130538757541249062) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 7231862349700968775702) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 118758262374436) (lf 1204359)) (node (lf 101716168335525) (lf 864785696119324716) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 138005219033136) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325703) (lf 864780748853870616) (lf 134154915053656) (lf 92919001325703)) (node (lf 11216124835161333678124) (lf 783709903146827800) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443400341) (lf 140747891343368) (lf 16443400341) (lf 16443400341)) (node (lf 140753663541480) (lf 138005219033168) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731932296) (lf 16912769148) (lf 140748629082150) (lf 9731932296)) (node (lf 12416622761) (lf 14362673238) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 1130493676355878932) (lf 1827037) (lf 1827037)) (node (lf 141304224686305) (lf 882780299124572168) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 828746454143238280) (lf 1008911880586788928) (lf 8781623064364780814404) (lf 828746454143238280)) (node (lf 11806208975238779568176) (lf 1008905283852566580) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 2097403) (lf 1925315) (lf 1925315)) (node (lf 3309873) (lf 9002749776382260445198) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 17181229094) (lf 4630618117)) (node (lf 3154485291) (lf 900825488254632000) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 9298239982621621616704) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016382146554406048989228) (lf 1130538758749208632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7379454317793297612932) (lf 1135014318682636312) (lf 17181884534) (lf 7379454317793297612932)) (node (lf 31339638464533) (lf 94568469331996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 882790748511567884) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 1099005862830047336) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268876947) (lf 131952670957680) (lf 127550328799280) (lf 10268876947)) (node (lf 11584834534455200006170) (lf 11677564974) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321741) (lf 1071941933398343700) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 8781713103371979554824) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 138549404860492) (lf 1071984262045827152) (lf 103914386137229)) (node (lf 680003) (lf 1135030262674980960) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130533259848810532) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 1179715) (lf 127555697705016) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 85772107743256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040681671) (lf 698139315229851656) (lf 16040681671) (lf 16040681671)) (node (lf 7584210991) (lf 1130537660042870852) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 963856087936163868) (lf 140748494602276) (lf 86321394720907)) (node (lf 134702322458773) (lf 7379472334386467536924) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1130538755796418572) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815065) (lf 8707502788712033533960) (lf 7986815065) (lf 7986815065))) (node (node (lf 47830433718291) (lf 1080958479508570156) (lf 140753998102576) (lf 47830433718291)) (node (lf 9224227824150015983770) (lf 131954281152576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 1071941933532561430) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 76971183046668) (lf 3244303) (lf 3244303))) (node (node (lf 10773348927599370608674) (lf 963853892805378072) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736550504451858498) (lf 864785691555921964) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 137999850012710) (lf 7986864231) (lf 7986864231)) (node (lf 3178833) (lf 1062930883168305172) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355835527) (lf 123158389719136) (lf 127556637229126) (lf 13355835527)) (node (lf 61026184060943) (lf 131951596797976) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716473473078755400) (lf 891797947497889800) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913457) (lf 1130537660177088582) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 148437156880394) (lf 12886237248) (lf 8707908128071660404772) (lf 148437156880394)) (node (lf 12013854871) (lf 8265042150715703230492) (lf 12013854871) (lf 12013854871)) (node (lf 5973286937) (lf 1130522263255973902) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585663037500) (lf 130851011411976) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 48932092846103) (lf 1080971124630487086) (lf 1153052358839484472) (lf 48932092846103)) (node (lf 12685058221) (lf 138554572243056) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652184) (lf 16845946950) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195173) (lf 9529851918) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 12886081600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 7379508373079091216430) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 107762541953072) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 8781388851895389683734) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 882787995705966614) (lf 90117)) (node (lf 10847144907794593103878) (lf 16107307120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 8265006131814288850990) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 16844980272) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1122313) (lf 138551552508028) (lf 17181491270) (lf 1122313)) (node (lf 131403384938639) (lf 92369177903128) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761491) (lf 1130522262853320712) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 118757658394704) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956871) (lf 13423370312) (lf 7231952430489609371686) (lf 9731956871)) (node (lf 1107989974287270054) (lf 8265105201110486532124) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622509721) (lf 1130534357884059662) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224719069) (lf 7305658325498614562824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330573028832560988180) (lf 98966985867316) (lf 9002902928456405270596) (lf 10330573028832560988180)) (node (lf 16980091037) (lf 963864889532268588) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 16846094424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 127552879132686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3375473) (lf 135250937036836) (lf 1597579)) (node (lf 128104447402121) (lf 1135001673762045996) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 1080962874132234292) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 891813891691561016) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499205) (lf 89620398833688) (lf 134155988795496) (lf 110510650499205)) (node (lf 11289920812058490978322) (lf 8855247886883911794712) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14564237461) (lf 698140415009931276) (lf 14564237461) (lf 14564237461)) (node (lf 16577896691) (lf 1130533263338471512) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 95668787241006) (lf 1062950674377408560) (lf 14161191059)) (node (lf 106115288703145) (lf 98967589650476) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 1130504671472320532) (lf 1827027) (lf 1827027)) (node (lf 141304157569216) (lf 7969885227341442498568) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 972878684850651272) (lf 109964249628744) (lf 1071965570347958342) (lf 972878684850651272)) (node (lf 141300197744825) (lf 109962437689416) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 828752501791981604) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 972855590743834638) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 14496235568) (lf 10000343173)) (node (lf 11745452171) (lf 109960827076680) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 9298167929425630068808) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 107762542051396) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 774708756574732316) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 10469605404) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 137998105182220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 1130534364192292972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339658901) (lf 810742501865848876) (lf 17180524592) (lf 99516339658901)) (node (lf 2056381) (lf 105565196386356) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 16845553686) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 9395634188) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 1135039058432458864) (lf 1099009158747635792) (lf 8117414155484147122316)) (node (lf 1613893) (lf 7895990184446622285868) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1107975678689460260) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 738671705970737172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 107213927612460) (lf 108864805060676) (lf 2617368583)) (node (lf 130304812884109) (lf 7895909108658213191704) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845455) (lf 16845438984) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 108862053679174) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293082253) (lf 1135014318951071772) (lf 9076626836764408348708) (lf 95118293082253)) (node (lf 9002857884217955877012) (lf 7379481341585722294300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 738675560569667598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852466233) (lf 7305586267904576503816) (lf 7852466233) (lf 7852466233))) (node (node (lf 118207768879239) (lf 810743601377476654) (lf 891813886658396216) (lf 118207768879239)) (node (lf 8389140541) (lf 131954818023496) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348696) (lf 16845668388) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277079) (lf 972854491232206860) (lf 3277079) (lf 3277079))) (node (node (lf 95119098552453) (lf 774704907478728732) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430052551) (lf 7896107278036934131756) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 1062940781927301158) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 108861718052886) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 140747555340310) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 105564391735360) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 1080959575597350958) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 138004279394352) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1188989884648439812) (lf 13087473688) (lf 15972810832) (lf 1188989884648439812)) (node (lf 1071961176664260750) (lf 7379472332187444281368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1130533257969762312) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 129752774836304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783705509597364358) (lf 14362894422) (lf 882796791798988838) (lf 783705509597364358)) (node (lf 1107989973884518550) (lf 9298239962830412316700) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564270233) (lf 1130538755930636302) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345000124) (lf 74772159791112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094462601) (lf 1008905283517022260) (lf 1062957271447371844) (lf 101715094462601)) (node (lf 516143) (lf 900815594260594734) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 16846258284) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 17181032462) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3375481) (lf 108862791794726) (lf 1089541)) (node (lf 128105521160329) (lf 1080959577745129518) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 9298239976024551850036) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 972878684984377400) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 92919001391241) (lf 963853888912908312) (lf 135255768875116) (lf 92919001391241)) (node (lf 1466515) (lf 8855337958876459368472) (lf 1466515) (lf 1466515)) (node (lf 16443285653) (lf 1130493675819008012) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 1108004265991782488) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 11274911779) (lf 1062957271447273520) (lf 1220629)) (node (lf 864792845361676440) (lf 117659287601196) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728715) (lf 1130512368053829652) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 1062924286098538504) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269899) (lf 1135017070347386952) (lf 1153040265150922822) (lf 1269899)) (node (lf 1153027620231151800) (lf 1135017068535447624) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 891802896575283236) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 90169885884436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 16375513136) (lf 11074117765)) (node (lf 59926403964941) (lf 117657408553036) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 1080987063388209228) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167084) (lf 1044942876092203076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 882795691481890852) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 138548935098396) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881943) (lf 1062934733606715404) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 1108016360619688046) (lf 974935) (lf 974935))) (node (node (lf 12147957909) (lf 900814494413422636) (lf 1099005860212703280) (lf 12147957909)) (node (lf 2056383) (lf 123157382692916) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 137998776008726) (lf 2072797) (lf 2072797)) (node (lf 3227913) (lf 118756651761676) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 92369178460184) (lf 8707908156658962727000) (lf 417827)) (node (lf 97926681079912863791333380) (lf 7379508371979579588652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 137999849750566) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 140747420860436) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 107214464483380) (lf 129755526299716) (lf 4765048839)) (node (lf 1062952877763674252) (lf 95667712540696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783528078) (lf 1130494775062216712) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 1044943975603830854) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 11543273516) (lf 9076680879959936892964) (lf 774698310208405636)) (node (lf 16577405107) (lf 810733699934355484) (lf 16577405107) (lf 16577405107)) (node (lf 6510288983) (lf 828747553117241358) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 101164197019656) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 963853893275631750) (lf 900827139535339566) (lf 1071957873766563896) (lf 963853893275631750)) (node (lf 4094009373) (lf 16107044940) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490649) (lf 2056240) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375389) (lf 1107962482066587660) (lf 3375389) (lf 3375389))) (node (node (lf 125905424130181) (lf 85771571265564) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909063) (lf 963864884029259820) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 1098969578946330662) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 6125057705276382412822) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 107763145932836) (lf 1335429)) (node (lf 11745419399) (lf 131952670802032) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 8855446057362144362542) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 138004682096688) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84122371432583) (lf 783715955561054232) (lf 127557845188696) (lf 84122371432583)) (node (lf 62126769446959) (lf 8855211858086892765208) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564352149) (lf 1130537656016338952) (lf 14564352149) (lf 14564352149)) (node (lf 1153054011731837160) (lf 134150821412944) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724123619464) (lf 16107462768) (lf 1062940778772955174) (lf 79724123619464)) (node (lf 3825639449) (lf 12886278208) (lf 3825639449) (lf 3825639449)) (node (lf 761883) (lf 10403086356) (lf 761883) (lf 761883)) (node (lf 210014640652350) (lf 140746615554056) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119307280490633) (lf 900827140743299136) (lf 140750642348100) (lf 119307280490633)) (node (lf 1581121) (lf 864790095776448564) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 16510050422) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 7231862345302922264590) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 129753513033766) (lf 4630585349)) (node (lf 1044936279962468488) (lf 98965710798900) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 972888033719779464) (lf 1008911876090331200) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792233005) (lf 1130534360702631992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6198790635083801870468) (lf 1080971123154092056) (lf 17181818990) (lf 6198790635083801870468)) (node (lf 31339638579221) (lf 9298122867041077215256) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098997070428668052) (lf 137998104920076) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7852564533) (lf 1130533264412213352) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 117659019165763) (lf 1071965570347876400) (lf 10182836929063844724740)) (node (lf 516139) (lf 98967723868206) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1044920335634071572) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 140746615816200) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038606868) (lf 123158389325900) (lf 1071975465952673872) (lf 10478164998020038606868)) (node (lf 565315) (lf 138549740404812) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 108861583835156) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 107212585435160) (lf 108863999754296) (lf 13221798021)) (node (lf 59926403915789) (lf 1080981567977685078) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 698134917183275016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399366828) (lf 1071964473856475204) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 42334217805837) (lf 900827138327379996) (lf 1071946878650023972) (lf 42334217805837)) (node (lf 101716973625493) (lf 1008898685977493532) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1098963530625744908) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913385) (lf 140754334679156) (lf 7986913385) (lf 7986913385))) (node (node (lf 12147925125) (lf 107213927055404) (lf 1108016358136594480) (lf 12147925125)) (node (lf 1400987) (lf 12885524544) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 85222218137622) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 17181016076) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 864774701003046936) (lf 1466531) (lf 1466531)) (node (lf 13490495621) (lf 8855247897879028072492) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 891803996086911014) (lf 7986815079) (lf 7986815079)) (node (lf 3457357) (lf 882786896194338836) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 10939924556) (lf 17181474884) (lf 13355786375)) (node (lf 61026184060971) (lf 10201169944) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843418185) (lf 1130504670667014152) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 1071965573368102982) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 12080930868) (lf 9076689887159191650340) (lf 1171471)) (node (lf 12416508055) (lf 8265006121918684200988) (lf 12416508055) (lf 12416508055)) (node (lf 6510288969) (lf 85221681266702) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 118756383326216) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346069) (lf 1080959575597105187) (lf 1153049060304551992) (lf 48929945346069)) (node (lf 12953559213) (lf 138552827412566) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 16845930564) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 666610815545278478) (lf 3490077) (lf 3490077))) (node (node (lf 6641602578041397330052) (lf 11543904300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 8855401020266358947884) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 140748629696550) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 7305649325995941199894) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 127554355527716) (lf 1335431)) (node (lf 92919941079177) (lf 900814493138354220) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 8265006135112823734324) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164705535279146) (lf 17181138992) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 110511187370119) (lf 878307490654584856) (lf 135254426697816) (lf 110511187370119)) (node (lf 1369155862660497452) (lf 7895990173451506008088) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14832836805) (lf 140754333794312) (lf 14832836805) (lf 14832836805)) (node (lf 140753663525096) (lf 17181139024) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 16912449603) (lf 8707908129171172032550) (lf 1543675923)) (node (lf 12416622745) (lf 15033761888) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643)) (node (lf 141304224686273) (lf 7969876220142187741192) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 972861642219094152) (lf 1080969474624847936) (lf 1153040265016705092) (lf 972861642219094152)) (node (lf 1441187619047702584) (lf 1135006073419169844) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 747687708499165220) (lf 1925283) (lf 1925283)) (node (lf 3162419) (lf 9076536752677232869390) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 12348489776) (lf 2483200005)) (node (lf 7181033515) (lf 105562780565568) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874296242312) (lf 1008916274136842312) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091627) (lf 140749837656120) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7379454317793767399558) (lf 10940022812) (lf 747687701318516772) (lf 7379454317793767399558)) (node (lf 64325255864357) (lf 95667980976156) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 1130511268005314572) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549861) (lf 1130537662458789992) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626131) (lf 138549740724348) (lf 129749620490288) (lf 99516339626131)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1130537656821645332) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 9003074032256896827400) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 138546787221571) (lf 1099005860212703312) (lf 846763051944411276)) (node (lf 1614019) (lf 1135039058768003184) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1071946881670430756) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 130851816718356) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 1597584) (lf 129754720993336) (lf 1543577607)) (node (lf 130303739125925) (lf 756690509505986584) (lf 130303739125925) (lf 130303739125925)) (node (lf 13624729743) (lf 1130484879457419272) (lf 13624729743) (lf 13624729743)) (node (lf 7449927727) (lf 1107993270875504708) (lf 7449927727) (lf 7449927727))) (node (node (lf 95117487743115) (lf 1008895937198424092) (lf 7231952429390097743908) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 774704902915325980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 140747891376140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815033) (lf 81372987424776) (lf 7986815033) (lf 7986815033))) (node (node (lf 10256777027746147745798) (lf 1080958476085649452) (lf 882806687403638840) (lf 10256777027746147745798)) (node (lf 1548349) (lf 138551351017536) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1130537656955863062) (lf 1843423) (lf 1843423)) (node (lf 3195157) (lf 1098955282677366796) (lf 3195157) (lf 3195157))) (node (node (lf 10773348923200854310916) (lf 1080947483117223960) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027664485213765386246) (lf 7896071249239915102252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 972868789379727398) (lf 7449927751) (lf 7449927751)) (node (lf 3211601) (lf 140747421122580) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208417415) (lf 131951059927075) (lf 129755660517446) (lf 11208417415)) (node (lf 61026049777679) (lf 138548666662936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884082760) (lf 1130512367248523272) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856716849) (lf 1107994370387132486) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 148437156880390) (lf 12885450816) (lf 8781695104366632828964) (lf 148437156880390)) (node (lf 12819161239) (lf 963856087936237596) (lf 12819161239) (lf 12819161239)) (node (lf 15101272279) (lf 1044920335231418382) (lf 15101272279) (lf 15101272279)) (node (lf 1711436585662906428) (lf 134149546344456) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 31337759285257) (lf 1135002774548742190) (lf 891820483728162884) (lf 31337759285257)) (node (lf 12685058205) (lf 783720904437121068) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1269840) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 101164599672846) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 13422952520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 138001863180336) (lf 7584161895) (lf 7584161895)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 1044917583902015510) (lf 90119)) (node (lf 1324114368157466630) (lf 16912613500) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48933166964745) (lf 900815588086579246) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 118757658394672) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 40133852209159) (lf 734172511369134104) (lf 14496235600) (lf 40133852209159)) (node (lf 855780147877691534) (lf 1008898685709058072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990867) (lf 1044920334828765192) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 138003205521488) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745239183) (lf 622659) (lf 828753596270444582) (lf 11745239183)) (node (lf 1107989974287270038) (lf 8855401011470265925660) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441666201) (lf 1098963530759962638) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224653501) (lf 747672310303211528) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573028832560988168) (lf 98961147322420) (lf 1153030369411907652) (lf 10330573028832560988168)) (node (lf 1564735) (lf 1008900885806055468) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 15570526312) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 129751902421006) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3457393) (lf 17181212708) (lf 1335443)) (node (lf 101716168319113) (lf 810743600102408238) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 1135006070465986612) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 1130512370469748792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001325701) (lf 83567984533528) (lf 135255500439656) (lf 92919001325701)) (node (lf 1482931) (lf 864774696439644184) (lf 1482931) (lf 1482931)) (node (lf 16443449493) (lf 10403020812) (lf 16443449493) (lf 16443449493)) (node (lf 16443662515) (lf 1071975468972752984) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 98967322124340) (lf 140749836845104) (lf 12013723795)) (node (lf 106115288703129) (lf 105564659515436) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 882790749048438804) (lf 1827019) (lf 1827019)) (node (lf 141304157438144) (lf 8707754990291166740488) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 237595) (lf 963880282359513160) (lf 1098987168514834502) (lf 237595)) (node (lf 141300197728441) (lf 963880282695057480) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 1130504672546062372) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 1062927584633421838) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 15570108464) (lf 11074084997)) (node (lf 15772016811) (lf 963880281084444744) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 9298239987019668127816) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091565) (lf 138001863278660) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 8781397866791225835556) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 117658213859356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 972862741059141644) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1130537662727225452) (lf 2023543) (lf 2023543))) (node (node (lf 10537345173) (lf 810742495423397932) (lf 140751984590896) (lf 10537345173)) (node (lf 1564851) (lf 109963242962996) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 738675561106538518) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 101164465455116) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 1135039060579942512) (lf 1108016358136594512) (lf 303139)) (node (lf 42336097181701) (lf 8264925065921484406828) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 1130538757407031332) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 747678907372978196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 95668451541038) (lf 13153992772) (lf 4764852231)) (node (lf 846771849111306380) (lf 8855139800492854706200) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783528134) (lf 738675560167014408) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192058031) (lf 138001997496390) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 1376419) (lf 7305793448880598712356) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 7895990175650529263644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1130493675953225742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047159865) (lf 90169080578056) (lf 7047159865) (lf 7047159865))) (node (node (lf 14429659287) (lf 864786796906020910) (lf 9002902921859335503928) (lf 14429659287)) (node (lf 4094074925) (lf 138551887888456) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 11141341222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 1044912086343876620) (lf 3408153) (lf 3408153))) (node (node (lf 125905692598437) (lf 810733704497758236) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 8265042159511796252716) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 1130533259983028262) (lf 16040927463) (lf 16040927463)) (node (lf 3424599) (lf 10066984982) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 91270471270436) (lf 1106053)) (node (lf 127005338443943) (lf 109962438246472) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 1135002771931103278) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461640) (lf 129752774836272) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9740205143286557491204) (lf 774708756306296856) (lf 16375513168) (lf 9740205143286557491204)) (node (lf 1071961176664227982) (lf 774702703892070424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 1071941932593037320) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 138004547862608) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724190736521) (lf 15033172003) (lf 7969876236634862157862) (lf 79724190736521)) (node (lf 1515577) (lf 11544100908) (lf 1515577) (lf 1515577)) (node (lf 123709622395033) (lf 698140415546802196) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445872513899808129212) (lf 972852292208689160) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119307280507017) (lf 1080962877555081268) (lf 1071964470836330564) (lf 119307280507017)) (node (lf 1581247) (lf 95668786528302) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 15973179502) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 6125057700878335901710) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3424633) (lf 11140726822) (lf 872488965)) (node (lf 828755251310133384) (lf 1135002773273673774) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 900825483691229248) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 1130522266074546232) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 110511187435657) (lf 963877532842246168) (lf 17181802604) (lf 110511187435657)) (node (lf 1990835) (lf 963853888912982040) (lf 1990835) (lf 1990835)) (node (lf 1098999269854691524) (lf 747682759690207244) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566579) (lf 1130538760896692312) (lf 8389566579) (lf 8389566579))) (node (node (lf 15944596496403) (lf 11275624524) (lf 1071964470836232240) (lf 15944596496403)) (node (lf 516157) (lf 123156845821996) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 85222083919892) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 1071931485487497224) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 117653516156995) (lf 9003056051943247773766) (lf 1286173)) (node (lf 140750441922748) (lf 117659019165772) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 1130512369127571492) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 91269397528596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 16509747248) (lf 13221601413)) (node (lf 26941055082509) (lf 123154966773836) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1135030259721961548) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218402152620) (lf 1130531062973005892) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1155085) (lf 878307490923020316) (lf 891802890870849572) (lf 1155085)) (node (lf 103916265447589) (lf 810740302372831260) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 1130533258238197772) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 1130538762373087342) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 900814488306475052) (lf 140753058463792) (lf 99516339626117)) (node (lf 1466539) (lf 131953475846196) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 882790749182656534) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 127552744914956) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 774702708455473176) (lf 8781713156148537688168) (lf 1351843)) (node (lf 11953940559313576148996) (lf 810742496027377708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 1130504672680280102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 8707691946493453205524) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 105564056191040) (lf 130855037943876) (lf 9597689991)) (node (lf 1062952877763625100) (lf 98966247473176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783495310) (lf 85221278351368) (lf 130856783495310) (lf 130856783495310)) (node (lf 1080995317913796782) (lf 1130531063107223622) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907479523466) (lf 13087637548) (lf 7969885242734605287460) (lf 774704907479523466)) (node (lf 12819308711) (lf 7896017197248293535772) (lf 12819308711) (lf 12819308711)) (node (lf 53332287348761) (lf 882790748645785614) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 107761266884616) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1253401) (lf 95668450983982) (lf 1098979471933440056) (lf 1253401)) (node (lf 8389107757) (lf 16912449612) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 16845832248) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391773) (lf 140746884251660) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 1080949682140479516) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 1008900880974053420) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 738672805482364950) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 108862657576996) (lf 1597573)) (node (lf 15503581351) (lf 783720902826508332) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 9298167915131978907694) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110232232) (lf 134150821412912) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 92918464454791) (lf 810737553325326360) (lf 129756868477016) (lf 92918464454791)) (node (lf 62126769446957) (lf 6641611576436974796824) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443400389) (lf 1107970729612066824) (lf 16443400389) (lf 16443400389)) (node (lf 132507124990184) (lf 138005084799056) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731948684) (lf 16107044931) (lf 1071947978161913894) (lf 9731948684)) (node (lf 4362543129) (lf 13423149128) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 16845537300) (lf 778315) (lf 778315)) (node (lf 210014640521278) (lf 828737103596027912) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119309428007061) (lf 107215269232704) (lf 8560262135479863541828) (lf 119309428007061)) (node (lf 35738356228145) (lf 900818892795478068) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 16846340214) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 7305649321597894688782) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 130853024677926) (lf 1409392645)) (node (lf 1044936279962452104) (lf 1080962876280012852) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044945627757707400) (lf 1135012667535753280) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 1098979474550980664) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7379382255801213173892) (lf 1134996726496591896) (lf 135256305746036) (lf 7379382255801213173892)) (node (lf 64325255864371) (lf 8855446045267516456984) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269451923604) (lf 828747552983023628) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549875) (lf 1071984265065775208) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 117660831776854) (lf 140750776483888) (lf 86321931657363)) (node (lf 516123) (lf 105564793733166) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 1130531059751780372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 8707836055084459556872) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020038606860) (lf 131952334995532) (lf 140751984590928) (lf 10478164998020038606860)) (node (lf 581699) (lf 1135024765116842070) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130531060825522212) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 9932767252) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 107212853870620) (lf 12348686392) (lf 7231862348606289805445)) (node (lf 90671650296583557193433100) (lf 1080987065535823968) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 1130480481410842632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 89620667269148) (lf 1098968476816900132) (lf 9887652997285959254020)) (node (lf 134702591025317) (lf 1080956280015552540) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130537656284774412) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913369) (lf 140754334695542) (lf 7986913369) (lf 7986913369))) (node (node (lf 6641530511650192507012) (lf 963864884029186092) (lf 140753461166128) (lf 6641530511650192507012)) (node (lf 2056363) (lf 117660629778496) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 137998776270870) (lf 794719) (lf 794719)) (node (lf 3162383) (lf 738667310071709708) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 900803498022076440) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 9297969755648862617644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567)) (node (lf 3490125) (lf 891794095449096212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10134610055) (lf 13087408204) (lf 13288210502) (lf 10134610055)) (node (lf 26941189316623) (lf 117657945423896) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 882790748243132424) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 1130534361642156102) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 148435076464646) (lf 12080144436) (lf 1153030367264423972) (lf 148435076464646)) (node (lf 16577405095) (lf 8855301932278463594524) (lf 16577405095) (lf 16577405095)) (node (lf 53332287234073) (lf 137998239399950) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 127552476479496) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301641) (lf 1080959579020197934) (lf 9003074058645175894072) (lf 31337759301641)) (node (lf 12953559197) (lf 131956428636256) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 13288128539) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522845) (lf 90169483231246) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113757855906) (lf 11678122030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 8855446056262632734764) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 140754334040102) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 7969732112650693017622) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 129753378816036) (lf 1597575)) (node (lf 128104447402149) (lf 94567664287788) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 900818886621462580) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 17181925424) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111943) (lf 900809545872900120) (lf 17181638744) (lf 110512261111943)) (node (lf 1369155863667154990) (lf 7379508360984463310872) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16443482329) (lf 698136016963354636) (lf 16443482329) (lf 16443482329)) (node (lf 1990771) (lf 17181925456) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 16913031292) (lf 882806686598234160) (lf 3422724115)) (node (lf 12953526441) (lf 16107503728) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635)) (node (lf 141304224555201) (lf 8707745983091911983112) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 972878684850667668) (lf 1135012670153392192) (lf 9003056050843736145988) (lf 972878684850667668)) (node (lf 1441187619047702576) (lf 900825489865244736) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 1130494776941264932) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 828740402130911246) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 13153894448) (lf 4630683653)) (node (lf 11745468587) (lf 1008911879311720512) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1080973869248512072) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 140754334187576) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454317793767399556) (lf 10469531676) (lf 6789149506826970382372) (lf 7379454317793767399556)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 891797947766325260) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 1130538761970434152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312403) (lf 138551552704636) (lf 130849266335792) (lf 10537312403)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1130538756333289492) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 1153051256106614792) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 138551552344140) (lf 1071986461069115472) (lf 990878240020267148)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130534359360454692) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 134150351650836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 11275624592) (lf 130854232637496) (lf 2617319431)) (node (lf 103915460010125) (lf 6420169582758764707864) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681615) (lf 698140414741495816) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 1130538759554515012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293049483) (lf 1080953531236483100) (lf 7305739405685070168100) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 7895981168451274506268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 698140415144149006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986683961) (lf 666607517010395144) (lf 7986683961) (lf 7986683961))) (node (node (lf 10268893331) (lf 1080971124496269356) (lf 8707746009480191049784) (lf 10268893331)) (node (lf 4362575925) (lf 13422395464) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 1107970730551590934) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 8707691942095406694412) (lf 3277077) (lf 3277077))) (node (node (lf 10773348927598900822020) (lf 1134990678645768216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736542807803314182) (lf 8265006130714777223212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1130522264866586662) (lf 7449927719) (lf 7449927719)) (node (lf 3244369) (lf 8707908119275567382548) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355901063) (lf 131952335257712) (lf 130855172161606) (lf 13355901063)) (node (lf 96218744414351) (lf 810740302104395800) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756684) (lf 85221278613512) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129722695761) (lf 1130538759688732742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96216999387275) (lf 13087801408) (lf 1153055656032239652) (lf 96216999387275)) (node (lf 16577454231) (lf 1008892084881031196) (lf 16577454231) (lf 16577454231)) (node (lf 14564384969) (lf 1130531059349127182) (lf 14564384969) (lf 14564384969)) (node (lf 1711436585126035516) (lf 135249057988616) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48929945329673) (lf 864790095440904244) (lf 7969885260326791331908) (lf 48929945329673)) (node (lf 16980091061) (lf 810742502201393196) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 2056272) (lf 876645) (lf 876645)) (node (lf 3260709) (lf 107761669537806) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 1179724) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 8855247898978539700270) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 108862053597232) (lf 7584161865) (lf 7584161865)) (node (lf 3514795) (lf 82468741185558) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 1062931982679932950) (lf 155655)) (node (lf 10847144907794593103878) (lf 94569275457580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 9298059828740921819182) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 138003205521456) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1188963496369373188) (lf 878287699444989976) (lf 15570108496) (lf 1188963496369373188)) (node (lf 1071961176664260774) (lf 1080956279747117080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728659) (lf 1130531058946473992) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 127553751547984) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745222795) (lf 1597516) (lf 7969822193439333613606) (lf 11745222795)) (node (lf 1107986675349635222) (lf 9298122869240100470812) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101272265) (lf 1130537656418992142) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345131228) (lf 8707610875103090622472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330573028832560971784) (lf 107214463926324) (lf 972885277557784644) (lf 10330573028832560971784)) (node (lf 4362592303) (lf 1080958479844114476) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 16846225512) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 130851414065166) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3482023) (lf 11140464678) (lf 1597587)) (node (lf 128105521160357) (lf 864786795630952494) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 9298122882434240004148) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 101165472284728) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370117) (lf 107212584878104) (lf 17181769832) (lf 110511187370117)) (node (lf 12148170899) (lf 8265006119719660945432) (lf 12148170899) (lf 12148170899)) (node (lf 16443482309) (lf 16845471756) (lf 16443482309) (lf 16443482309)) (node (lf 16577880275) (lf 1130534362850115672) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 105564391891008) (lf 107757508788272) (lf 14161207443)) (node (lf 101716973658265) (lf 109962706092076) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 1130511268542185492) (lf 2056415) (lf 2056415)) (node (lf 1157563658807279808) (lf 9002902895471056437256) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1286299) (lf 1008916278633300040) (lf 1107994367903793222) (lf 1286299)) (node (lf 106115624304824) (lf 1008916278968844360) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 140747018469390) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 15838576688) (lf 13221568645)) (node (lf 1417261) (lf 1080973871396290632) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 1008923970718318668) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590573) (lf 972885282054144068) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 1153012775078117412) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1044920335097200652) (lf 119311441748119) (lf 119311441748119)) (node (lf 974963) (lf 140754334613612) (lf 974963) (lf 974963))) (node (node (lf 99516071190661) (lf 878300894926897196) (lf 1062977062656868400) (lf 99516071190661)) (node (lf 1564843) (lf 12080218164) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 747682760361295894) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 107761535320076) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 702645114417414168) (lf 140753863868496) (lf 319523)) (node (lf 11953940561512800755778) (lf 8855220876281263800364) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 140748495478820) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 81369229557780) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 107214061830190) (lf 118760409858116) (lf 2617434119)) (node (lf 1062952877763674276) (lf 11275534360) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122059348295822) (lf 1130493675550572552) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194287) (lf 972886381565771846) (lf 16175194287) (lf 16175194287))) (node (node (lf 6346382602072256233604) (lf 1597608) (lf 7969876235535350530084) (lf 6346382602072256233604)) (node (lf 12416606375) (lf 8264925057125391384604) (lf 12416606375) (lf 12416606375)) (node (lf 1777753) (lf 747682759824424974) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 91268592222216) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14429642899) (lf 878307492130979886) (lf 1044936275599687736) (lf 14429642899)) (node (lf 4094074909) (lf 14362001484) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 16845684774) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 1062926485121794060) (lf 3424537) (lf 3424537))) (node (node (lf 99517145063557) (lf 864776900026302492) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 8855337969871575646252) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 1071947981182058534) (lf 16577798375) (lf 16577798375)) (node (lf 3490135) (lf 129752439291926) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 11006246948) (lf 1138821)) (node (lf 11342766215) (lf 11275468876) (lf 11342766215) (lf 11342766215)) (node (lf 57730333745221) (lf 8855401021365870575662) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461608) (lf 138004547862576) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1188989885655097350) (lf 774702703288090648) (lf 16509747280) (lf 1188989885655097350)) (node (lf 35737416622125) (lf 7895981166252251250712) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352197) (lf 1130534357481406472) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363561) (lf 130852286480464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 79724123619464) (lf 15033172035) (lf 891803991053746214) (lf 79724123619464)) (node (lf 35737953542169) (lf 11678318638) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905540248) (lf 1130485979774369812) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9335178535360133824700) (lf 1062924286098276360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119309428007063) (lf 1135006073083625524) (lf 1098986069003206724) (lf 119309428007063)) (node (lf 12953575599) (lf 1008901985317683246) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 16846274670) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 738668407435853838) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 118758396592166) (lf 1409359877)) (node (lf 1044936279962468516) (lf 864790094165835828) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906121) (lf 7896107289032050409536) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 1130533261190987832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110512261177481) (lf 1008895936929988632) (lf 134156391448686) (lf 110512261177481)) (node (lf 16308920467) (lf 1080947480969445400) (lf 16308920467) (lf 16308920467)) (node (lf 990910679371776148) (lf 1130494775330652172) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852679221) (lf 140751985139800) (lf 7852679221) (lf 7852679221))) (node (node (lf 29139004465171) (lf 13087604812) (lf 140750642249776) (lf 29139004465171)) (node (lf 499739) (lf 131952938975276) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 137998642053140) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 1098953083654373384) (lf 3187075) (lf 3187075))) (node (node (lf 10478020865789331144716) (lf 117660831105100) (lf 1044953867785797712) (lf 10478020865789331144716)) (node (lf 140750441922744) (lf 123156577386572) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 972867689868099620) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 9932505108) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 89620399390744) (lf 2097200) (lf 11074183301)) (node (lf 59926672416805) (lf 131951059927116) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 9298167937122211463254) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399415980) (lf 1062957274601717828) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 24740957888523) (lf 900809546141335580) (lf 1044925280483147812) (lf 24740957888523)) (node (lf 103916265447573) (lf 92369446338588) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1071941932861472780) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 140753461534830) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 900827139401121836) (lf 1071986461069115440) (lf 10537312389)) (node (lf 1466523) (lf 138550545711156) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 891797948437413910) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 129751768203276) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 783709907710230552) (lf 9003074085033454960744) (lf 1368227)) (node (lf 11953940561512599404548) (lf 7896017206044386557996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8781478922788425629716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 107215269789760) (lf 134153572876356) (lf 10134560903)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 137997836484616) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 1062958374113345606) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 11678277678) (lf 8560181053094384680996) (lf 774704907278172292)) (node (lf 12819308695) (lf 8264952078723155656732) (lf 12819308695) (lf 12819308695)) (node (lf 5973401673) (lf 1130511268139532302) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 108860778528776) (lf 2072827) (lf 2072827))) (node (node (lf 13745439023113) (lf 107214061273134) (lf 140749837041720) (lf 13745439023113)) (node (lf 8389107741) (lf 123159664394326) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 13153894427) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440925) (lf 8707836057283482812428) (lf 3440925) (lf 3440925))) (node (node (lf 125906229502117) (lf 1134992877669023772) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 1080958476085723180) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 1107976778201088038) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 6789140491931134230550) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 11006509092) (lf 1138823)) (node (lf 8486285992611741450374) (lf 810742500590780460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 864790089602433076) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992018976014504) (lf 138005084799024) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110510650499207) (lf 878300893584719896) (lf 130856380121176) (lf 110510650499207)) (node (lf 1369129474381430828) (lf 7379481339386699038744) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14161584277) (lf 1130538755527983112) (lf 14161584277) (lf 14161584277)) (node (lf 140753663541484) (lf 135250333057104) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948680) (lf 16107724912) (lf 1098969576328790054) (lf 9731948680)) (node (lf 12953526453) (lf 1376332) (lf 12953526453) (lf 12953526453)) (node (lf 12765570287955020955674) (lf 738675560972320788) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014103650366) (lf 7305793433487435923464) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119309428007049) (lf 963875884313002048) (lf 8707836088069808390212) (lf 119309428007049)) (node (lf 11806208975238779568176) (lf 98967321411636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 2097307) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 8560027918612425900046) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 135251071254566) (lf 2483134469)) (node (lf 1400875) (lf 1135006071808557108) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 9298167925027583557696) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824881924623630630956) (lf 1130537659237564472) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7379454313395251101828) (lf 1134990677303123992) (lf 17181868148) (lf 7379454313395251101828)) (node (lf 64324987412517) (lf 11275567132) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854576788) (lf 1130504670935449612) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 123158389915744) (lf 118753162035248) (lf 99516071190675)) (node (lf 417819) (lf 109962840309806) (lf 417819) (lf 417819)) (node (lf 1810525) (lf 1130533258775068692) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663780156267462668) (lf 131954482479180) (lf 1062977062656868432) (lf 85837127663780156267462668)) (node (lf 614467) (lf 1080987067146436704) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 1062939682415673380) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 127553281785876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 1335440) (lf 118759604551736) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1135039057157390448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 698136016694919176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929839) (lf 1098986071620747332) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9887797121270128132100) (lf 107212853313564) (lf 1107975676205858852) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 6641602571436743295004) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 1107970729880502284) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 630578719991365640) (lf 7986913337) (lf 7986913337))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 140753863868464) (lf 1237015)) (node (lf 2056347) (lf 123158187999296) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1044920335768289302) (lf 778327) (lf 778327)) (node (lf 3211535) (lf 9002749775282748817420) (lf 3211535) (lf 3211535))) (node (node (lf 10773132750418740527108) (lf 83572548010008) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 7379562415175108132908) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 91269867634726) (lf 7047274535) (lf 7047274535)) (node (lf 3539277) (lf 1044916484390387732) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208351879) (lf 117660831580246) (lf 118760544075846) (lf 11208351879)) (node (lf 61026184060967) (lf 123155503644696) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192777) (lf 1130511267736879112) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1098987171132375110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1215997189164187654) (lf 13087703092) (lf 8560262117887677497380) (lf 1215997189164187654)) (node (lf 16577405079) (lf 900805692481929244) (lf 16577405079) (lf 16577405079)) (node (lf 6510288921) (lf 972862741193359374) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585663037532) (lf 129751499767816) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 48929945346057) (lf 1080959575597277230) (lf 1153051259327840312) (lf 48929945346057)) (node (lf 16980123837) (lf 138553498501216) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668568) (lf 13288824902) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178789) (lf 91268994875406) (lf 3178789) (lf 3178789))) (node (node (lf 8412490009117514285188) (lf 12080775220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964805) (lf 9298167914032467279916) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 138001057775664) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 8560027923010472411158) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 130852890460196) (lf 1204363)) (node (lf 101716168335497) (lf 1008900884195442732) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 963869282075770932) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 882806692436803640) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122371432581) (lf 900803493190197272) (lf 129757942218856) (lf 84122371432581)) (node (lf 1369155863667154988) (lf 7896017195049270280216) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14832836757) (lf 698139315498287116) (lf 14832836757) (lf 14832836757)) (node (lf 7986913395) (lf 1044953871208480856) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 94569275613228) (lf 101160438923312) (lf 10134659219)) (node (lf 12953526425) (lf 16912810108) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 137998641790996) (lf 2056413) (lf 2056413)) (node (lf 141303419248833) (lf 9002893888271801679880) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7969822186296669536392) (lf 1135012667535679552) (lf 972886377069412422) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 1008911880922333248) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 90170355744804) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 1153022669206519822) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 13288128560) (lf 4630814725)) (node (lf 11611234443) (lf 1080969473349779520) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 1135017065582264392) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 891820488761327684) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1138699) (lf 13087506460) (lf 7231871364596804927524) (lf 1138699)) (node (lf 64325524299813) (lf 105563585773596) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426915254295) (lf 1130512367516958732) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549813) (lf 140754334580840) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 783720904101576748) (lf 134148203872304) (lf 12147925139)) (node (lf 1548459) (lf 131953073193006) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 140747891441684) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 6051207673089068548108) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873428) (lf 1135024764781297750) (lf 1099008059235991632) (lf 990895282651873428)) (node (lf 1663171) (lf 7379481350381815316524) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1098968479434702884) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 135249863294996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 94568939913260) (lf 135252279214136) (lf 4764803079)) (node (lf 130304812884133) (lf 7379400274593406222360) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966907023) (lf 1130485978969063432) (lf 14966907023) (lf 14966907023)) (node (lf 16175194347) (lf 140750642962500) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 1080971123422527516) (lf 7969822192339821985828) (lf 86321394720901)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 10403037198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597337) (lf 8707529810309797806088) (lf 7852597337) (lf 7852597337))) (node (node (lf 118207768879251) (lf 1135001675037114412) (lf 8781532985775163473976) (lf 118207768879251)) (node (lf 4362575917) (lf 117661166649416) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 11006148635) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 7969876222341210996748) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044026257412) (lf 10470162460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 8855301941074556616748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1044926383417786406) (lf 7986798663) (lf 7986798663)) (node (lf 3293521) (lf 1153055654958497812) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13356032135) (lf 131954482741360) (lf 134153707094086) (lf 13356032135)) (node (lf 131403384971431) (lf 864783497632940056) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756680) (lf 137997836746760) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695729) (lf 140750777180230) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956875) (lf 13422362659) (lf 91264834207782) (lf 9731956875)) (node (lf 16577257623) (lf 1080949679992700956) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 1130533258372415502) (lf 14564384921) (lf 14564384921)) (node (lf 14020088509751603462204) (lf 17180983304) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 48932092846089) (lf 878307492533633076) (lf 8560181070686570725444) (lf 48932092846089)) (node (lf 12684992669) (lf 900814494748966956) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 14496235547) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 9530114062) (lf 3309861) (lf 3309861))) (node (node (lf 1324083581831888902) (lf 14362476630) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57729796874311) (lf 7379562416274619760686) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 138001997414448) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539297) (lf 140747555078166) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p39455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cf29a6c4d30a69129e1de85e70846129a9a5c6190cea176c32e53498bb60f729a3c05f26414d162bd9290a68717a420f93418b7a184a99fc00301ed4cae3e392b08123071c02e932a811f023c0008090a67b107c306533b819a046299cc5e325214cde1d9932ea66b041408b5333848a0d62998c461022d4a6694c87bca65f00cc1e6532d838e4cae2f08204a653071c2f18204a547071c0ba92a3011d4c9e13a8202a64b1d3c991c7ab0f9e4ac2990c3b50bbe12ec1ef531f8906139298ed2290f8d138e271878ca6371fcc3c553198e5e1eea265c5970cd9131e26584c70a694c5e9388806a62b09dc1015313876616cc1e644e38f561f3c1ee44e189c2148c271531189fe492a7aac031005a3d52987c5df09820f7a986c80d011a1d363f9874ca6170634984c06f01710c262f9807307e10c1e183834506114c1e020810d25a14c162dd8612a4bb071492e52fb838e4bea981c7870eb320a43ac53018b3a164497fc4cf07e14bf6006816aa5f7175c03382048ec720743b142e583ce054c170c2e5067a0b8297cc55d07c6136a97bc5450ab215c297ac1450a9a12c2979c55b0ae93bee85b902505823f02772cedb1df60b0477252f1823e0552329c5450a0e15c2327c6530b0e193a977c83d0f23209c3c840c988da1194064810aa5db172c0fd41bd8a9a06f224bc4970a694bae06180e6a5d31a8c36142f18d46171c36142eb85e20bac1ac52e78a8a15c2972c65508c94b8e1c88300a5c3167c01452df823e05aa96ec5850b0e19b296dc52708cd07060d381c0901f1eac40752d98e5e201a0edc1c5006e094c0ed41c18a9a070296bc15105bd4b56061810aa5a7157429a52d1818603aa967c6ef0e494b3689d913d0ce244e2963c13d258d4b2e1c79234a593146428e84648af3151492f45778af214642bb47a9909a0ce43dc87a8a58f15341d052c58da20bfc26e52c3834e0702960c38f0cd94afe06180e8a57b06ac0d380e8a577074411f8028a523017c94852b9a3c20ca40aa52b7871e0e9a95ac103022d1f163a3872f8e5e1f141ee52b3890a1aa2958c5e307bb0ed41ee52af80a212c2956c52908cd4aae1da806b07bd4aa61528358a54f0d041a98264a54b073c2f885a0a5470814950d1e90e8d49fe200927ea53f156c233529d843e17c40388216a537022c3bcc779253320cc3a4479790521e5a94bc5ff04064a568f488068fbf1fcc3ef528b90621e4a93fd27f2516022a949d2710fb14a461da83dd251f022c946c7c5251720c43a352899d2a4a1e3698e98a50b10641ff8c7aa50708f41424d3b9c6e0ae469d528180da119a353c5a10de21a9c29a527f838e1e0c102527d8b821a3493dc7010c9149e6214860ca4ef179430741df838a48840ef5275870e0e62939c83b105b1ba439fc73f10591bde29d86f687970ecc1e543d9876a0f62938c8310f8949be0e281daa4db01bc05a526b892214d2934c06d00e6119a933c3690df149962f2860ca4c70ecc2d4840b079549863a9877aa4bf156c2b8525d857216ac01d81dc81e31afc38540ed81da003c07847338e66158a922c3872489496e35d86b50b4149663658710a4af0db431986fca4ab1594399c39d0e1b1fec3fe87b487631bbc385870d0d4617042d043af839a01142e482d5044a07e205ec3b106760eba05dc0bd001a02ea398c00b0e661cc2929c0c701d549462b2924f8e2e49368f187f48ecf20bc3b3475f8b56076a39dc73b0ebd492e24184de894f13341f84495892a129c29a5249855a0d62923c2a5060549161b1839ca4870eec0e680530051340e11e82648eb720cc3ad481990622062680cd031a0214d2920d23d101148fe2e5805307a91f063f987c0a47b20cc3bc478182420d6239ec73d0f01032e0d580caa477078c014523986fe06fa91bc14f027a00a20a4c139029200a291ac23d051506fe2a681bea46748942b2523186ea0eb2917c7bf0ea720a43a9522d86ee0eb2911c1a724451d7640e875c902b20a440a522b8dde1c32914c8330f79002600480010b5e18e41e5881510521efa3f1c8450fc5489e3b687f68f1f20e43c75225906e1fda3f3c7fd0fcd486e0d3921aa4470dd40e052218f821fcc3bf521f86e6482a90dc54f243548763de88331011486e1c181c097ff0e241c58bfea4331ac41b486fa90471874325468790461a1a90bc23d050d210e2f3860c8c2f16ec36185910c19185630a85850c2d0b1615082c4904b1d0c41f48239086211441147418e8220928fcc36b23f148568f18834a42720dc903521186e60e9a903c367240d483e19291dea41b07440e98358a41708f4135520982ca066a903c5430d621bea902d1f10735480e3d7876d90721db2900c1e106f209923d0c8390f4147fe1df83c10a6947f609586ab096147ee3178256a3f3150c31786fca3ef0a948fac23d06f20d628f9c1a50a8606ca8f8c8370f5d47be2a186faa3db052c0d151eb8eee47a641887828f6f21341cc87458e8a1eda400c72f1002160a8f3c11f0051479624184b0906f20e441b51e3908a210a8f0c32323bf0dc41d351dd86f2099a8edc39d0ee7210c42287ac8e871d0c3b951d99ece3d6433a8f68a3af0e0c2a781bf834e05140df43a1834e06fa1cfc3a1065a0e7a8eac1a50a7a0d840d945698162068a2b3c5690a22159a8e9c62506a614d28e8c44108c9) (ReplayFast.packedGroup 6 0x4fa67cb840b1f25474e93e806f27d2474c9f553ed8baa1a0c1ee9293a52611fa8e9d01723a6404410f93dea7d702e40c59010a7d314949f3d01b20321b648115303a036105480c50fb84064c0c07d50e38d0619ec87d50dfa1be438c36c90e0a7cb4c6c994424984920acc19c53d58896498a874c3ff07ea43a293ec06f24fa02e49858189278e20e423493af27a217949ea86110d1e40929eac5bd095d49f6037927d27aa088c41c93dea7c700d49f0c44b07914f7e7ba9015201a4f7680793db80ca4e2a9add35b25614f5693e9017278e06349ea93d6a7b3170c1ea53d79eea406c80a900f252f01942ea8683252d4f5629293d3a0361b6c81153cf8d061a0487c53c7a0321b9480d527d80de4f1c0c692df00de4f3c9e3818d24f94f46291852b08cd49f641c84690bca49e40b5812724f94f3e80b806f061a08bc9e6c8452797406c1ff9014a78f0c340379017278e20e49e4d01907fa40529e3c22f108a474a9ddc0d900514ede38f80bca71f03dc9818202a3a7474c87683ff21ed4e2e95885e304ea4d6e3e7878d04054d463478614a61f17c410b52c5a58a43b41fa90e6a58b10241fe90e4a52f0f743e487dd21a311fc2af850e9f873f0c7c790cf00ca19f42ea83dd21a21f1c8fb9229276e432a93fd0cd0d0643ba551c681057a2a8a93ec60d0a1e1fac2dd8545096949e6347850f24b3151497951fba71a19728e9c41507fa43ba422c5f707e120e62f483f082e705cc9ad48338bc249fa418c5f5258920be21093ba840f018c10348298bae4a5a413c5a5271d207630e927c90231bcc8e9480586da47ea401c05927291ff633a938a8ff7017499347f380d64d423f8c3b5261d1d7e0e2875e81e31bbc07847ef8aae49623f5c5bd24f106ce0d281b283b307140ec41d7838a075a0eec1c503b906d60d281b4836f06940db41af834a06ba0d8c1a503610f1e1d983c687930ecc1e443cf87660f3a0ffc1c703fd0f7e1da83de8407071c1014201838e08021f0c3b507c11ee620793b68eeb1ee43ba479f8ffa1e7a3eac7fd0ff51eae3fe87d48ed31ff43b4474f8f561d3a39cc7f30e711f363f987cc8fa7209c3e947a3905e1e8a3cec8390f390ce641c83388fa320e43e8461b908a186a3d3c8450f4d1cde40e87368fbb20a43ee475190661d423cdc8310f351cb6418872c8c37204430d4583900a160a3f4c8030b05145e3f885168f4f1fa428b479f8fde145a3cec7eb0a2d0ce63d3833885471e7c151479b8f360a8a39bc79d0545002e39b800a8e6b1cd4005472d8e5a002a39cc739001506f60d381bca69301949a453c589f64bda980c07d26014ca6035932886130ef41845347880a4d1a976c1cd25d94a760e7929ca5671bc495941db8b62076a958c06b25614f0e1c79210825306a409446a98de21aa210bc1cf042d06ee0d381ba8387069c0e141fb839a07ea0fcc1cd03f107d60e681f483ef07340fb46258de61892385c6ef0e151c2637787088e0f1bbc38343f1877a0fc20f9c1cd03e51c3e377870ea3df0dbc8f743d587760f52292c5f30a4948fe1dd923ea78301940358f8ca77f0d341a38302a4f715f432e426d8b8249ea134c269067e09b29dec51d08d54eee02383bd0b8e0f529dcc6670d294ede01e87eca76b041408a53b3884a0ef42668308a763187432453af8a32147423351f78b864d62140c39123ed09fe0e7929d04fe0a049d642cf874a0b3a3c6c7ab0f194eb61738358a75717b43685297838e09dc33c9296a7534a542ff53a7808e10ac98551d18c3a4742271c5d509c549462aa9250a74b4c5c2ff53a38a5613929cbc70105e20ac40994397a4060e5a254c3b5272d125e2548496a743071c13d8202879b0ecc1e6532f876616a49974205838e08123e2c5d50f894e7e2ea83dca73b15f42ff539b805e05f40465399820e00a29cbc4bd07bd4c560e393148fdb0ecc2d483cc8fcb130c28b87e5105e1fb29cac5d7264d4e4e2d485d10cf217fa3c1c8310f064bea407c74f101e17fa9c8c80f0e9d4e3e33f85fea70b046c0b9815aa69b06449c252ffa542021a26bc4d72699206e03e92fe9027124c29a445f88be14d2292c3bd00fa13641f8420784ea178c0e38525103620a43c382068a4b186433a865c88db20cc409446988d21494236475590621d529c6c82910354e2e12885af089e4d5a9c4d28b05354e0e2f1806b038e09dc9c15363838e4d8a9c3c193270b010c05c53838c32080c410c65d0f1a1eac4105381817e03da9bfc251089e035a9bec10501751e9642287a506714cf62f4933ca64f071c993537b8d461b429bcc5b90c3a1a2c32653778af60f729bac74f0f561f3c1edc3b507b54dce0c9804301694c8e0359323265112de0c480b8896712cc28d84b6a6e30af44e8532180d64c82991d3230f194dbe2dd936d8d1e49da9b5c3dd26d303dc3ac87c8a6cf14ac29284daa6cb0d34142532b8c1e1684122866105151ef63de883300d64caa9b1c203053a4a2e9458782a6c3178c03584e2a6bf0cfc142535d8bd6088c9a0c42d26814d6e01e811b079a056c3dd876190621d829acc3bb009a0f52167c2cf06554c86990931b26594c96992808ca6af186431c53558236056a97fc5e9077a108c97f53538b26165401442e985d20d629a8c3b5261e4ca498dd31b0f994d3e1de85b9009a107c1ea533d8b7a)) (q (ReplayFast.packedGroup 6 0x4072808c06507e60bd481185df07ba1f1c914901b21921b4c80c90210856404c2d484a5079a00f47d54ff585a20f5c47f80f52022435c21790190dc61b747fa50d7a022406c36d86e12046435c81050e78a5214cc23350dda63a4d22868c2790cb93fc61eb84689e7f163c32442d191fe03d48688ff121ce0f0c2fc8f3f1b5636b421890dd032e087c17a90f30da643c487a846904fe0b441d2832aa1bb437436d86e121e643c486bc5f526f5434686890d72029439e87390ef085e43b2873c425084e43da79fcf3f01e94326864901aa1cb3e642258ff8a1af03d4213901aa1a323fc2fc90c9a7821b6417a90229fdf081c3f04ab189ee13ac55848ff9eea403447f80f507e64f727f6c5af018200e412880d7245e0f2a47fd00d01ea434407a88ff21913cfe212901891ff405c07a83f327823fbc80d85d70db21b7c47f8f3f1fda42ec8f488070fc2404a869c5e50b721a2c30750d1884e4052865c44924c5432680c8425202942fe9318ff9a72a11ea7f8cff9084a3fc27fcd0ed0842439a7facff508d13fbe07a842121de1b6436f8fef21e53fde2dc860e8e0f151c3834ff5a0463e5c81043ab871e0eaa7f9c55b0ca53fc621590e49fdf43c47cb84689fdb175c86587e10f06201a4ecc4f709d627627f5d0bb0d06432247fc5d700c61b6436f88ff0b523cfc2ff88071f3747a41024f3f8cee1a0c86990d71f2e435247fcff105ee43aa3c6c3dd0cee4e92103c80702f349c495840f59eea03d403888ff24f203d403888ff217e405c3c688ff040e03d479f8071108a087c0bc9014955304fc0944179a02e2aa49eb901102f24062554caa9097a4f5c80c4f9980724f527cbc6a327553cfe03888451f2e02e402380411e7d3e5e7fb8071108a3fcc2ea806507ba1f243ee821f1fde3fb434190d081eb3dd480680f5040e4f7207ac0f5252a40527c9d21d078d2a8e41487870afa47ea07acf7501ea081c9ef41599fea17fa07ac20711fe1e3403993f5154602e4015804100863f840308f9316be24040ac80f501823d027c9c061113e40347a0901f27d6030413d875701ed2a8e80b878d040e01cc9fa83f10b9e2a8c7c9900d00c2403c80d901f202616a44144f93840e01cc1f889fb01424dda551cff71fd63fe4031827b0cee080c3c391e9271a201c9ce865c8613088c05c4207840e474c80b8309252a49fc7c94309a7e63e5c9f4830909423e6c3698f98840f23fc1038aa300e249e611190bf8172010408a80ba9547081c03893cd202d081e47f8aa3278e4c0c80b927907ea081c94990be840f02ec08a901727f6403c9a091f70bca4074103901ea4f34c0c80a4aa3a78e08ac80890170f1a4c0c9e3822b11fe474c9b881151fc24fec80784a1094647dc234927920420b847d5901d02e22a8a9b8cfe104564fec25084a305c240447d5902102e24dc29e3d01726064f2a9c7c275271d4c0e039883907e2161480b93ef008e0f5294bc5e70c25474e80b93c900e620e498148ff9eea4a5c8e988ff008250249e380ab01264f4c9ef53c7a8024f1aa04c041202a019480b901b201e175434183dd24e2201c3f085ff1fea404aa03c3750741501601e9312a7a717ac10b93f908d13fd62d183d49fdf3fd47f786e51fed4a5e039830910724a5c0cb93d320214a5e0398839252d4fe63338614a3a7405c8e993f8a8071a3c3065401844601c405b53ff8bce4dea9fec1cf005128c6155812891ff3d0480b8a3127f2404c225811514851cd62bd83ca81eb03d447f8734a7f34fe49fdd01507ea404a9fcc07310724fba39ac7590e694c6698e83de9e7f3cfc7fb8ff31fe21754032803926324f529cac7dd0f7d28c68e993950326065c250811505c228c48088fab057a40829fbc3d50b8e12c29f8c68317514fae03181c71f563d047f0811b006a03043985395a72a474c08a878d148a4f9e80a9019097a3f829e3d00d264640529e0d01b0dca40429cac04700e60fc49bbc58507a94a5e18493e6a52b01cc41c529388d217949a051d3a3a649fe0238f8ea3a7405c8e980732795474e80b91d3279549f66d58dad0a69474e3c69017061221141838197260543a691483c8a1bf112c1e54f95a6ee0f2a3c6cf950f19433e037816a9f2b01bc867883921bd3e4e7ca83f51f25433e867878d80de1e34870c01102d5433e86790df8f1a011c021818d275e4f4425750cf8f1a0044037816b0a4a062c0c693c721bd433690e87e0a1934a543f050c3a1d243bc20590e4a1831f842d4803d217b20247c8d22907991e3693e806f27d601bc3c6883924fa405c111822b217a3e4486490dd00c64e2c1fa90db1f1f16f41ea4f8d8ab6143a3efc4eb09ee2aa23c6d27d00de405c8e9818d261602d40b5811f27e204543c687df043e3e4487090c9252e43723efd0170a1e157c3ef8f8f1f2e3e547c6868325264ac27c7cf8f08fe1f648f49271218243bc95890c2a18342ec86093c1273d42ee03193949f87175c1014f8fa4fe1a0c99190c28fbf42ec86692b11f864a4a3c6d01707e221149fa85cf0b0a143c2af83d50f1a3e3c7cb8f9321c61f8423f87df10191e362af878d21c611fc3ee880b2026406c3f0c5a90bfd1e3686790bb21a6018c33b827b08fe080c3c687e0a7eb17bc1f853f180de4fc49e59016a7e73e5c1ff8f94a7e3405c1f8858507aa4fbe80d840b2025) (q (ReplayFast.packedGroup 6 0x54b2ab3c7730e2953762a494dcaa9f151caa755658a764862ab1c1350917122c094556186ee48aaaafc51b09bd55761ba81beaab7151c97955598d621ba2aabc525108a0c0aaaac1650609554e22180caaaa3050c0dd468788ea1a1aa71c12b29c5483e1c7920eaa9f1c7491544cb8b22132aaa6c53f0df9552e2a4925e85af0b5c36155498a8e1c749795547a4e647baaa2c6e9297e1c52aa1d3c5188155062a492f2aa6f54dc41281b6aa7f15142b9553d84120a1aa9dc5c90b8a1c3aa9cc2390522095aa9bc6330a7e1bfaa9ac383245554ce29f9256aa63199c082846aaa5f4b1c014552d8e324bcaa86c4432a1954ae3808268aa53084c971463d8c8618f42d05527813e0462a92c38929f3155ca7c55238d9654861c487149eeb0e347ba551f847a54760828284aa3714242bb5519863a0e9aa8bc1e1054e0b6aa7ac37f01c606ec09a8141012602ac95d94f4a9b30e04a6c550f81c2543aa8ac1e105b5544e2f5860caa23196438b550f81b600a2a86c0ff0195542e15282deaa1347c437e47ab8f561142a83c14b096153c61b494f0a9b3151ca6c55058b8e0f52a7bc37f29ed540e2a394dcaa03199c14354ff85564f2aa7ec21302020a12a6cc71929b153ee38c8576a9f31b2c38a54f78a9252b2a7ac0e3037609ac132814129e717140fc54f1858e1e8c41d86faa9df0784a76870104cd53b60f082dca9d70dcca5e54e989061372a73c0e3243553961f585a0a9c71aac16f54e18a06497aa6fc54529bb142492f54db80ee00a2a69c54929a55366322922aa9af20fc3ea8560a9ab041496546878d0e1c5aa69c71f25e5534609881b2a99f20dc90c54cd85c6532e1a68266a9930e9ca63c34704cd531628a8454a98705441d04b0b8c662c2aa60d2150df552fe39f8848a97b0e3c1d654bb871e0a2aa5cc549280d52de29184ac8ae715642b954b5865202f22b9c4fb0ae552ce39f883a8fcf1f9c42547ab8f5620faa58c83b0e7e1bb2a57c3c308a152b607192c2a95709941208648a95312b402893d8a447170436185970c91477e1c6831723bd3fee0ab86c506093c0e10482849dc715249114ee19ff63b8c03580691dc13b8e7fd8f0300ce3b8a7fdc05b00ba017c7fd528d80ba10142f1808d251a0f7aa53c5b7283952960c492dea94716fc02281f6a9434a54213816501714a562139294a93f0164043549d82f6506ca4dc779011d479e03a91e6a933178c1015497a5365072a4ac031253651eaa49c5d700ba0812a48c5d70b561a0c2ff47cb8f961d22a47c033287143be03b90eea91b3e6c3a35483805e520aa45c04b03ed522615c81d6a90f16d41608087290b1de40ee544f809e513a8e9c5b723a5520e20883cca903172c029939ca8ff013c2e482d903f151f62d4943494a7291c1f18a52a8f716aca0e54798b5251dea1a808aa8eb0e3490754738f2e0a6aa38c5d5080e00c4a37c5ab101d51b6019808ca8d716ac2e8867927de5072a34c02d28cf01640455465899e10744225463805a174433b880f901e022aa30c4c9098a14d23bec77d03b9517e13d8fc2a8bb05fc047478d8ba21e32a2dc5b724de091c968545980a64e92a2bc24d053551562da941ca74b08749d2542f8b7a50ba22fc45b08bd4c562ee9314a8a711eca28c7dd0e95513e11385bf289b0b4c0fc54478576511aa25c5bb0c1951262db83caa88f16d40ee544585722e5286fc5b721bd510e2ed802d25211e2615283048ebb1d743c454418b7a50fe2148612a87b022ca1dd2a1040550e6a1a808ca86f17a42118612a86b3e443a454338bd6184aa18c07b274950be20f83d4a85b17dc10b542b87e6184a9e6c2cd279950a603880b8a84f1a0c1ff85fea4db06349365425871a4782a11c44b174550861e5921d0bfd507e036810d031a02d2a0ec037049a49baa0dc03d28330ae40ee5417885e0114114930aa82b17240fc5413854a0e44182541186f2482aa07c5bf084e17a4309540d82964792a05c15f02515026037818b0171500e114804500e24e929f9c38f23c14fbe91e88090bfd4b4e24192d2a7d700fc2db83cd05724fa63e1873d03b94f9e01f85b71f214f7e12693c0a7bb01ac2f19314a7af05e43bb53d5840e17fa9e9c40f27814f3612e81f2a797121c09453c98bca500a3bec77d0eba04ca9e3c04504d14f062db926f24420f329d2c5eb0b7e4e7610b81f9050207da9c2c5cb03f14dc62e581f6a4971574925534b9f221f1a98ec073084e02da981c047085a02da949c30d060d49e685e87e0a45f00fc2d585ff101248f493791fb848e4c1a8e9c03f07993fae2eb8feaa1ef157c39450f58bc601ac13b935aa1e700f41e450f18bee041410b41598baa0ffc1ee9271100e0562877c283261d43368668f989027127c40944a980d212a27bac31f074d03d607a8f74a1db13dc23f50eb871a0ea286bc03908963e52864c5630f3a1fda7cac47b0fb61f6491492711f294046032934904f24da27fac2a505b53f862fa821691ff0ab495947cba4520f2a3b1c2450b410b46145834d048600a409480fb8a4614ac23540f981f6001407c42cf825200a207ac8ff00e203d41f982d107ae01947fa821f05ea35846b190230bbe0f743e487cb271a1d8c808842f0bd60bcc80c821727ce3f8436a826f270a40848128fab0b760644167860f04fe403c348901f2696) (ReplayFast.packedGroup 6 0x541a0834f00a216f464f82db0b420ae434e8945177a196c4004e0d8ba217fc1f98413080e106c65c8cbd198a0144a328845193e328c25c805b02de4d52665c34106a609ac4bc8b87199632b26dbcca50e5e011c1a0835304d6231c6c686750c323a2c6db85b103b61dec40a95b90c71378e13c829a9b6f011c0d58da7089e2f045c082790142042c6714c89889e0f3a463c8c71b1925ae2f58216918f06ac0d492430e5e0114015834106a609ac30c867512d6322462988c7195a085c2e785eb2b46331a644c67504a2322422785af0ffa2f045f7881704ee1f041e58ccb18d210346eb4ccb842e17ac34a4c8984a231d44bc8dcf042e17dc2f58e3f1c96017c20385a528c6390a4bcc27716f525ae33a804f008a06ac0d49243005625ac128897918ea34946448dcf04ee177402e829b2516080a644c1ab0352490c10c821d1c3e392c0bd85d118da209c9c8808e98db10647214979889e16bc3fe881712df1f041e7496b8cea18640228c53118e32b410e8cc70ba2568a463c2770bba017441082028e5f0d041a9826b03520d240d5872f1b6e07340ea92432b3631b401483bd1c1a231c12895ab199e32e465e8cad2b520a1c33a8277198e25e4114860b18a60fec4b548c7877a0d4c0d3834919963b047278e6f19120a1c6f1827712de034c4634c898bb600e410d821d19123ac41fd805f011619e49c887e09c1b36241a0835304d606ac0d48db72b8207340148c6d03aa1cbc1a495ab050e4ff49c54db78e5e0d041a9826b03520d240d58e0d1d1657046db8287039e00a41dd95b90776332cadb8e4e9b6f3a2cae081a90356569c9c593fd1d8236dc13b80371bc6073c01495b52b5e3ac29fed5a72b8214cc0d4852903561134747846504ee0ef49fe8dd6a717569c0d481ab1996333c13b8cad039e00a41dd95b89d173a2cad28cca9d1709341288db69a03340413c82751bcd340629985290a4214bc67382771a0138361a0835304d638347458cb08e5f0d041a9826b0e5e38346588c6d1d17367c12995c1089a3802636ccb11c1a0d041a9826b035206ac0e692432b3600a46fc83bd089e16bc01c8dfd10ea3a2c4d183cb015e1f0c636874f2b653a2e1fc83fb1c1208a4636472f86820d4c13581a9069206acad68e8b0e5e0a14adf81cd2486566c01483bd2b9232b464e8cb9197a018c9c583f907f6331c1148c52ab930944ae695a6ab7f0d241a0835304d656b439782851d1606a40d595c904a256fcad3802907765736ae0844f2b97373c13a8cecab9332b464e8ca904ea093cad355bf9d1609441a0835304d63a2c39795ad123e1634299852908ce5704adf95b8ab870ef4233559b835206acae1472f9d160d041a9826b2b5a11840d481ab2b360944ae095b9089a0eec9218dd71cc600a480b85e300d616340ed83d50eee0fcc397559b835206ac66086812b9232a412795c12b720eec014859f0b1a16542cd891f12b20f54333959b015e042aae4c461197a33040d481ab039a490c0148cb92b720fd449789b71346199c305810b015e10d2ae3c0af0c1610d2ae2d2a10115570e0fb81cd0b1600a2ae0c1a9035625444a98028ab7356e42268449197156e6660844f1c853a2e1a0835304d656b40d481ab1996378c7458029039a16346db824d123e56e472795bf1cde178c66581cd1b6e093448f80370b1a0f541f9885f252202bc64455bf87aa108420f8230ab730d041a9826b039a36dc665824d2b6e2542745c34106a609acad68ccb0776393c74595b91b6d3a2e6f183bd1cde178c1dd8e4f0072162c0fb8e8b1d6208a464483fb25213a2e6f183bd1cde01ac2f183bb1c9e0fe42d48e8b0f9a0f72745c5e3101a509c74555bba4524c4aad6c1a90356073c01483bb077a162cad68ccb1c9e39bc01c95bb1b6e07dc10d821d19123ac420995bd8baa4a42addc3bb1c9e56e612689532b6f112c74555af8776393c2db824d00720ef47378921044632241fd95aeab6b218c1de8e6f0776393c1fc875f129e24843bf80af0e9a3224ad9c05f011556b6ad695aaab634fbc3af55ad8776093c4a995ad1972112466055ad877656b2ad7c05f292d56ae2c583bd077656ac12889532b5b113c2268e42ab5732e465e8ca90b5e07dc10d821d18a6331c01984130cfe175493c55a9999e332c2d2834106a609ac65881a9069206ac656828704ee569c1278ca9039a490c0148cb9077a32f403583f91051569e0d481ab128224fc01455a5849e32a2ad1c1ab0352490c65c8045009e314c64f8413218103c62a5837d01e152062fb807f290107d616a81f4ab43034c0da559f84120c84119559d82960c9c0cf559b8c1608c40e6802903d61682accc53b240a1bf2311c6f30c4614d2acbc1d1039e0a12acac53d29a1564e90d80492ad11e762aa81a50a7a1e72ac8c48309fa12baac7c24305155636320863b0b41562e35b86bd0b41562627f9570aa5f164c2ca952eab0f0824144558582060fb42345583812a045aac0c3830e1555fe252925eaa6b153ca9a55698a9e55a2abbc35f051e55daabec0ab023155ee2e481faaad7153cab5428d8642083c1164289851a0d1c1445579828a06f2aa8c37b2aa1535e08286670515495e29c94d724ad55de11c8256aaeb082418355738d8a0c0aab8c145095d55be104956da77e0a1aab5c1432ad30e0c1d0552d8a8e)))) (q (q (ReplayFast.packedGroup 6 0x374c3518830a1d33ac4876808e9fdb00cca3e4ec180be0f7a758ccc11d1e51a42308cf29d171874952443787760ef421b4e6f8352133c0b54e4f835206ac2ce92e09c47017c706c17f011933ae0d481ab26a5332e2c786509913022c56bd0e90e91256e2dc89458d161832463c7cd07c121862de84292865205e2e484b4801300246b4472f88962872004c0091b1104b602d816f010d00261a0835304d61cbc004812d18c2205c0238d7104a2251240bc02b06820d3c6298047008a010c65c8e8b1952205c66385e5118e56e4430842f260a02941158a8d196a0b6c1898bcc90c3148429784ae902f1d7c3bf87c1219633023e5cff9079504b60968ca4852f017c33f85a5080e175440741db85e6388a096c12d04a2020c004872f00560d041a9826b03b60a5c22695b91d0e398c0299017038a51ec3bb877f0e9a11840898cf300b22184a4f429784a2020c1a0835304d60a5a3a9c41908c239aa0edc12d04a2020c397834106a609ac0ed8297823228720edc05f089a56e474380530cfe51c480b412d84a20024397802b06820d4c13581a7069e076c0ea81c50b6250743bb877f0e9a1f2c14b83b500be525c04383fb0802390c749805105c634b41608ad7179a0344096872c852f1f2c2d8941d0efe1d343bd87530eee07142f28251010600ac1a0835304d6256c14b808710c2044c23088170d1e39fa430c02b034e28744f18861089a56e406880510e5a04b46964297800a016414b495b8b6250743bf874d0ef61d4c128949728d2001414bc0d7089a0a5a40bc5b1283a1dfc3e0802b102e1fac6448e3e902f14842978e6708224abc71f47cb8b6250743bd875304a200ac3e580d7000a525c1f985bb04a2020c1a0835304d62874089846127923a6c2008e7e8f9700acadc8051089a16c4a0e877f0e9a12846968e8302fa023ca4f8405052f33cc2308e6283b70024128872f00560d041a9826b035206ac0ed8297102e490c02785bf03ce089c46395b90bca0d042908bcd12b648ac347944b07e6332c68d8d251a4201742d783130f96021a665c1a715b614842978131151a142c257495b86920d3c36186a30605231e290852f0969205e128834106a609ac46390170d022fbc3478dc68e730f2c94c808a852f0944004834106a609ac14b87390b764db46e34739868214843878b891b8e1a3c5c386398c5a2e0214bc00906820d4c13581a90356490c2df82510e71076e12880090e5e0d041a9826b035206ac0ed8639052e490c2df873997024db42278e5e852f179410b826f061a09441a0834f0e72371c3a5936f0f2e0b7414b831116f918e60ed800904a2020c397834106a609ac10e86390e721d2c23087dd202e36ac340844d080211ea0edc1db043a08846d141db80121794128872f002600541a0835304d60d248778217102e16fc0ed85972655205e87780830c730d041a9826b0226405c2268a1c83b743bc2f28015035206ac92185bf254a076c6758e1f089e50ac7f641db869e14bc17a81da83eb205c3e083ca83b707d4354400986a618e4137872f068209ac004802b12b619d40ed8c53008e011465c8e8b195216bc14d926f08db48f43ca41db8cea094414d879508da48f43fe81db177b2ef4029804718c92ef663a80451b4d256e6678c8d04a2011c7298945889e1e665c080a1143900261a983490c720a1c137872f0056002474589450b6249bc3bd8797053619d43408e8e80130d4c1a48639050e1cbc1a0826b009e06ac0d4924304de00ac004895b0cea332c5de825105361e543cc846d0e9a1ff40438d2502de05ec6dbcd4d05e6387a665c675035606a4921808b0e921d2c91487971995256e6678e5304a2113c1048b80801306ac0d49243000a256c004808f0e921d2c91487510f2e36dc667937f1ca536de33a8ccb8536094465c85af2b720f2a004c05b00be06ac0d4924302da332c004816b1b6e0bcc694817b1c4536de02d800905e636dc267817b02fe34c2004c6750c32328c0048d4c9b6f19d430c8cb51c3e0026128844f0011332e02d8d391ab205ec1798e3092b700145de895b1ca610347474bbd99721034660495b8cea094414d87950ea256e406b494580563a2c6548dbb0cea0a6c3ca879908da1d443a687fd1b4e014468b8811010e001406b88c7889a405a408c17b02de368c1798d448c73231c31c8d608e7300ac29985290a4214bc39c808b011e017c02d817f24fa351440d8dae8e733a2c01585330a52148429783f30e72021c02f805b24fa35144228165202e1134546473982f605fc0ba8d171b5e3514028881b1b4e0fec6d5465ba722022a31ccdb718c2196c4638d8d0c323a2c33a85b103b61dec40a8639089a1e5c3bf829b04ee3594adc81c51d161cbc0158013002a0d041a9826b0a66069c29480511a5a11942fb821710222b84068873907e6107ca358e868e73256c0d38ae10e9a2f9c4228945152604b40428738928b05b40b2808700b6354a408c5f71a5a148429485330a5e20441a08349069e1a5411085bd0c1620e471382db0b420ae40bd86cd2aaa2a2232dcdb706820d4c135872f118e363433a8e8b0a4214a4299852f102200ac6548c530b6249bc3bb91e91996196c656869d80ba4c5232dc6190cea32a42d8802b24de1dec40a8639247a20243bb87611c1a331c2f582212b7232d465481c50026) (q (ReplayFast.packedGroup 6 0x9dc98a87870f161e5c3a6829b011609342068db32486392a9b5c10f14114d5601693dea6a706a40d3804f05a606540aa5261995a379c6e98eb119cd28fe0168033197128ae2f59260943328ac9a98a19052228fa9a9c28f05262882515ca1514560a5451353478bb64a42995c749247a529c72f52618442183a7aac5b90c9a163c3064de3a4c2035a6acc96f0efd34368f5931498db1ddc8f4820098af00c40168ca897fb118467d4ae980be4a3c9a34aaf81824daa543c2850cd9299610e860e8b2f0fcc2cb83fb24ca39aa2cbc3f324ca392a0c7c0090b2e18740c783f31ad20d4c0d48341069e14bc0d589770776170c921826514ca314c6328c7d049a0ffc20a8c79190217bc23093f50226133442f85a10ca21ad43544a6586820d4c0d581a9031e25dc92182650b2e35a420c84071982405c731824d08c2044c4f94597831e06a40d58597248625de4bb841318d925de63e840b18e9165e0c78d690356165c6298c8d18ca19e4126947b0ef61e5c6f1829b18ae09bc4b9c1190215165e0d481ab0836104c20c84071c863a0c6608f551d1e405c73183bb0cf20934a3d877b0efe1e5c3a6829b04ee375c0e794650052354c028812d1a5916060278d25005a394c1a981a706920a2c67680c100b209e44bb8b9115d225cc0f38bfd025e04c43988749010d0b5e9c985a92179063e6b48c6105ae00240c78cc519821a0c686418f9ad231842c0818f0b2e1a0c6bd418f835606a42c09243001217140e68c61005a35a40c782d7077a00a4532861d0c9a19240f18a8726a61d249148aaf0d06390c74d93130e023a4a557c5fb14252a1e2fc8e8308764fc2532c1ab035216049218d6918c2063c16b85f91ab21a0c5328e470876112c61e4a659ad20b5c63085811ab21a0c0d581a9039a0ef4014804f248607540c78009034e4db4692932b0e9248a49aa8a65150e04645094a878b8a078c326858f0a1613fc1f84a65950e2abc53281e301a62a4a9aac16d02de4d52995c02d011e04b40b692e19cde35326acc1ab0352490c7418e8f1c8619e49b645819ad2318416b932b26de35846ac8580831f35a463082d7001219bc970802d031e165cade936f8bf214cc29485210a5e49f4a4a946b00ba016402d8e731ba633c46a78a5ba1de0bcc11a472d9c7e4abc6d34597805a17e40d481ab248610d42cb95bd1c7d165e01685971cc6175402f932e8b2f07340d481a703563e6422590cd0f86268c5d18af70baa1d3c01481e7011e013c60e81311a51063e63080091ad20b5c97081a90a4214bc0d583bd031e16046d781cd248600a402784ae8b035254a3580591d4a118467b418f801235a416b8c6125c235640c78d608aff033c396418f8bf200246b48c6105ae4b849b786990cde35641de802d0352069c0d581cd248600a4027936d1ca634942e8937f0bfe15fc2c085a71cae1c040c785971a9a05bc02d812d02361d243a3873123d2296c98a938b1b9d165e2e281e703c61b0c2cb865094b72a0c0688a5aa71706ac0d492432716396c36d8e1f043204642858a0ca71713342858844831f0d241a78e6f031e133c2859556a6ff00b4404880d24521d34047812d02da4d567379354a6db0ef4016937f10122034914874d26da3e64047812d02da39bc6a9537fa7264394747536f8cde35641de802d035206ac30e868d0bde4d4c3a4874d245220346e381cd0b8a490c2d08e5f1f321f8498985d31d261a8c74b536d835206ac0e692430052013c6968f991a494d560d481ab1a8a354c9218f991a994d4e016808f28d2022c0b6805b1cde4d4a6acd47b292a51ac3bf805900b61d34047816d1cde35649a9c46119b94b863378cc51a1b4b849a98ca90b5600c49aa87490e9a48a4406936d0bfe32e42e885d3083a333c68684cd27e94db665480310b560f329aac08f011605b402d9354a6a74b841de81a9035607342e29243005232e4015804f193e4d4c047812d02da4d567378ca2a6a71d243a69229101a4c4c9c987e119a6333c2e985d70c3a335c65686a325494b860d481ab197a4b842ea805f248632e4019932f8cb61f82995c02d2b794b866548cbd255f017ca3852798b5249e2876c5330a5211927f6c06b10513ac606090108bf7118408942d79ad200241a981a9068206ac2fd82d718a631d42e1924304ca3194a358c8d0c3a1b7c6488c990e021a343254e3580a24bc2418c02d011e022c0bf817700ba368c6a282f31b350b5e6b484e700120d4c0d4834103561b9436f86d905ae490c1328d0d1062334c71a8dbf292a017417a8dea9a1b335c6e1949528d6017c02c8ecb1cf611846844831835606a492184ab106238ec66d8dc71a1a526ca3d483189561a8c0d581a92486170c1a0834f0e021b0c16d864f0cde1a344188eb1011e34360bb817d05ee3432758c5d10e921d343ad880d0bfe16ac6548d17005a05f49cb811b05ee3512418cccf1b7634e4a3d817d29350b5e290852f1c3e395c72f82d71cb517ee273800907861b9436f86d90bf614842978c711922326464a82d78b821a8c38082d7095d17ee6b486d90dbe139c0198fed265e1eec914927110124e4c2fd87e10d0643a4758883100be3b04278808c906320c473b50e980ba022a2fdcd691fda4cbc914880927261efc3ee86d90786139c290852f0baa175c2fd84ad21d220c6294852f1cf6) (ReplayFast.packedGroup 6 0x391c72d8d4d0cf612fc52986911cbd292e294852f09be297c6628eab0896292a52fc3f314be335c7658d5d089619ec02d817708f651440444a5f87e6292c2258ccf194619ec25f8a530d22336a525c6cb149520c6294852f09be314c63e8c7518ba320464a844b097e292a097c0090b7203442fb812f07e62ff4408812f1932397c2068e9a8b031604723840d1d05160620884171c8504be40881ab03520ef406881cf005235a40048831084604bc2c0869119b638ec757817f011e1d2499592291d36397c6e3844b009e43cc69f45819ad204bc4188423102203442c08cdb1c76297c047817f1b01297e74d8a5f0cf63b3a52fc749247a397c22594a7176208746e34581825e20c42118521102206ac0d483bd01a2073c014802b001214bc2c08cb519723314a2e874924524c4c66987012446054c2574581825e20c42118811001216e406885f71ad216047218e271d0651743a4923d294e299480b45819ad204bc4188423102206ac0d483bd01a2073c014802b0bee002452f8e531c3e2a2433d808f0e9248f4545821d0b0243c45094a8b86a60d041328da70c9e511c3808e5694bf35a41a983410896297c752867b176208741328daf049a2fba52fc44b005635a452f867b1c6251743a4922921be43cc6dd804f1a71297e00485b91ad20d4c1a0860f043a09945f7864f049a1c046d186e31b7d04be4188423001216e406885f706a60d046388c81025e3264371860f19220874380894d84ca193a418c8111ad200244188c5318fa323463a867b089604bc61e48318a5214cc23580d1106208749c548319ad220441a9834104ca20c440d8ca5129a297c9aa8a899c3e05fc7234a5f9b4605fc6d7494d811e1d2491e8d71294e3582418cb27194a093480b8dbb1b4635146d3867b02ea112ca29808e902300242dc81ab03520ef406881cf005235a41a98341034e0d3c921841f00a20994422894d151238ac74982db15b214940cf8a9d1516093480b8daf106236ec68b874b0cf620443ee8a5f01a611ea56cc341069e0b6c42285290a5e137c0b28a9d151609346d78da30dba370a545c1a715b22f2c54581311a6205fc6904a9d86820d3c16d8ca9193e32d40bd82b915394e2ea16936d820a2832749c5290a5e0884179929709bd38ae2fb8c59044250fa544cd69001203441a08353035606a49218265129a107c42284b9077a073c014805100562a246608c9f082e331440d8ca300b6046c0b7812d177b1d1c3b0815a951314a4299841f08d621140d581a9077a073c0148051248600ac1a0834f177a405c696824d1d263a0c0be8e2b05e60b6c71382b902ca2a22715cd53025a1d2491e94891c564d0a749c5f71036354c02d816f025a521c3a48e93247a4c14a448e2b8442389a5dec41f108a06ac0d483bd039e00a4028924306820d3c20b8bbd285a088416d8c591b5e34c4715824d02f60ae4544927b82ca067a62cc349069e129c40d8304977b041420f81ab0352490c2dc85f7177a09346e38bfd8d2218325dec209140d25360d581a9077a073c014805124860f0c6298c7d191a2ef433d824d268631641a0834f044231c416d82b917a604be3488c9881a335a40d481ab17fa03446298c7d18d225340978c8d04ee177433d936d2486319401b824d05361e543c9923d103249ec937536d98fa0d241a78c7508123204602c4a7177f206c185412f929a0fcc5fe85e9077a04ba4a6cbfd0bd20ef40d485210a5e06ac4a68bbf039a490c014804f025e108c2574bbf80122ff44a6868b0c3a16e41a9834112e70994326494d81a231a463e8c5317fa35a41a981a906820d240d58287191a09dc33d894d2486107c1328c65049a2efa4a6cc7d18a631d42258b8d180a182c60540d19ad22ff400485b9077a0d4c0d4834103560344656805d12e64db451f808b0e8e47a498a894d199d4db64b980d1195a01746b481a90356490c9b68c57199e4dfe04592a1262925ce0688cad198235a45fe81a90356103420b8cb9198a490c9b684a31036315c6678c9f194605bc6f940d181a20ef45fe85e912e54db65fe936d001125ce1f9853306a614a41a481ab025e0a1c4b9846aa6df390c6d3867b28ad4bfe6eb840d1b9d37ce02e92ff262904be00485b906a606a41a081ab0c3a1a2c326861104ca078c0e6802881a335a45fe80090b720ef41a981a9068206ac068812f129b1874345864d04ca073401481e321a504be01683bd035206ac09781cd0052013c4a6805d01161d243a3922923d24c547478e5327c634e24a6c12f035606a41de81cd0052013c0168dd71bce373c68d867b0896514c398c08f025a05f46a3881b1bb504be016812f1bae373c6cd81c7a94e488486f412f805a017404587490e8e48f48f493151b76529c72940d19ad22ff42f483bd00120d4c0d483410356490c20f826526da034402e812e81a306ac0d492430b720344097cdd71bce366c33d824d17ce1a446f940d1805a022c3a587dd0e8e47a43a4923d035606a492181a7038e4c546dd824d03ae25344a58ad90052014469c860d025e19bc39880d108f63a3a9b6c68b26792ff60c78d6906a606a41a081ab198e32147438ddf26da3ad45fe8e4b248609946d98231049a17ec5034bfda6da3ad402e802d0896103404587490e8e48a48f483cb0af61fec5fe536d80ba00b40d481ab0cf6))) (q (ReplayFast.packedGroup 6 0x11b4a3d4a83998e32e42058a82983b14cc0d4852903562ff60148ad9877a11920c7c24715b2063c5294ad9808a566a0c7c1cf1716292c0c7840b198e2a761268db2831f073c5c58a4b035206ac0c78c1d077a00a40158043150609342258db321c642fa541ccc7199e327c34185d12181285629980d11022002429485b9044617ac50a846494a73304126901694972a0c65c400588960012418c6910c1d20460688d6906a60d041a48a4b04ca2ff44088287106128562138612906320c456c8ca490632854ad34811902200246b480d11af6292c1a0835304ca20c454e8a52983b14cc29485210a5e32f4126927c97fb2044418834106a6292c1328d7b01a235a40048c1d153a2ff46b44c1d94a62ff66b282771b19294e29985290a4214bc2308cbd24fa39ac126947b0d061dfc3e08f991c7e39fc5c5868d12b120461a08353149609946bd80d11ad2002452988111a024de456b824d16f651ec3bf87c117fa3e64ae54bfd8b86011c5c5885f0b2e02bc1ea4b7b99f609d46ef4ad79b3609d4671481194a60d241a982850682292c13281a7102224fc46280d312d920466bd8d6914a60d241a9828510620d04525826501a200240d481ab17162b5c408802917fa28541268da7081636ca50aca1501422dea5fec5330a522bda5c5c1a903560eec023802895af294c1a48353050a20c41a08a4b04ca03440d481a70356204456b802895ef4de42354ad7972e27a40508b8a94a70d4c4188341149609946bd80d11ad2002429981a90a5206ac65e8cad193a0ef42358ad70052011c65c8a5326f23fac6634ad786920d4c1428d69195a327413a811510c9294e65c93790816331a418c83107ae0d041a98a4b04ca35ec0688d690012294c8768a9d15ae2bdc1ff83f51c952bde0d38af7172e27a405094231ae127a652189e901a6286a5cbc0a90146278450780d3140d2bde0d481ab15ee00a256bc1a90356011c0148ad715ef2bdc6b0824d0b2e02bc42f4af792962b661268d6095af0d041a783ff07fa36cc74f84a10946093475c8d3305c60b044a14a9d80120d041a98a4b04ca4de2529ca5319592a2e103949094a706a40d58a531972170c02383d500520fcc2cd90f50c9a333c3468cda94a7178c1fa90f5199e4de466386831fdd20c61a08353149609946bd8d6900120eec2c585990c9a19bc4188cb9195a0fd42f190f5199e4de47f78cc69063294c2cc834106a6292c13280090b1619346bd80d1069254044184a83849a369a418c5990b1619341dd83d70a6614a40d5810b08ca1a3472f844b07ea20c2529c53307ae4ab2525cd7b035606a40e680d1008a00a44088ca5035606a40e680450052490c6b8844b07ea21d4418c9a3015e24ba408c3bd1aed1cd61a983490356042c23082868b2f06a40d5891f124200a20e3c68d1d35063e1eb90ec81af0aec5be40d18b2e31f40688e6300be292c6b48cc1031e071c299852908ca119c39a93391bae035c40890168e6b03446b4818f038e00241f989728b2f00246b4818f01a2071c2dc853306a606a41a0852903561cd44188a4b08ca119c345937904ca490c2cb80d714a6112c71f93391b9d294e65e93391959292e0d481ab18ae490c51f48318e6a35a40c780d1038e0024299835303520d0429481ab18a6112c63a924304ca20c239ac0091ad2063c06881c70b7214cc0d4852903561cd46298c79149631949218c7500720fd4876861d0d1619242338c990e0232442d983cb0f7649c49588c6901af0874877400587ea00e423d90d70fb600143a880d694970344299852908ca0d041a981d504ca35a4004818f01a24de40e349738b72292a39ac0091ad2063c06881c70b721cd41f9840112e639cc525c68b24c925ce299852925c91cd66b4818f01a2071c39a8cbd00be06a40d589731952490c51f8cb901161d249149345079525ce02f80091ad20d4c1a081d500620994045874b0fba294c9bc8cce8e6b35a40c780d1038e00241a98341005a1cd40ea812f04ca25cc71f93792886394a4b9c9730e6a0d041a981d504ca57041e98be08e6b35a40c780d1038e00242998353068214a4290852f0e6a099493e944314951cd64b9802d1ad2063c06881c7035206ac92187351c7e2a0c10e8dd300ba3222541c1ab0352490c0e681a717022e8c567892f086600a402781ed1a522e5c098850b15051cd6016805f251e1cd2544ce53151233b239ac05f035606a4921802d1ad2063c06881c701161d249148a8b043a1cd2545c0d1141e044c299852925620f742bd846507962a268778dce8e6b4ac41ee87351b9d297e2f5860e94a719ec23d49739ad200240c780d112e6071a525d3791b7525ce12385330a5220c69bc8464838f06a40d58cc7190a3a1c735802d0802017c41881c7049a36cc9218c891c95071e6638c851d0e39ac418805f080200b40d481a7035625cc6d981cd248610d47258af717c2268c014804f03da34cc60e8131038d25ce02f8401005a2042418c05f080200b40d481ab0896392c9218db310234d14a4b41c795ae0222068c18f01a23612097c40d038d0346068800906a60d042dc812f0c3a1a2c869821d12e504be00485b9035606a41de80d1039e00a401585f71ad20d4c29483490a5e2044097822105e650b4a1b82f50516137c41c90f11062292c30786911d35292e1f98a4b1ca6) (q (ReplayFast.packedGroup 6 0x36342eb805d04ee19e455193148aff12a46c481a7035637246e98de70cf24abc6cd8261009603ba254c0090f06273403b84a9193a15fc6568dd32886379a2bfc009139a01dc2548783193a15fc3a98a3f005a00bc6588cbd199e327c7f685a70956334a3a9c5d70012015c045874723d23f0c3a98277252237f23a9c5d7252239ca2bfc00900ae38246638ddf1d6a00b49bf44a98012273403b87830ea612a47358cc71bbe00b499c44a98f0627343a9800900ea015c2bf878b0e9a1f340458a3f005a00bc65e8ca3193e128c2ea84a9198915fe3c189cd19d21d4c2bf8d890c3a002403a8077003600741a0852110f617549488a3f005a170c3f985ed1a660ec4324487b8f062734004807500ee374c97d8d4e8aff002403a807700ae09bc080857f1cd6374c6528fc28aff002402b83b50afe331c6ef802d0bc650f22bfc00900ae020c0d38cc1194a3f0c6e48cad1a8e5254341802d1b36284c43d89ed148e022c11984390e8e1d2c9a987971a360a6c08d857e994b002402b878b0e9a32940454cc19982375c01695c51f851d4e3a98e87080e398a3f9ccc7194632b466b84070fe533a66748ca5805a3292674c0090f06273403b8d890d1a39fc6ab8ce92672377a6abc5d5080e4a4269fc5e30ff534ce30e868d0cd933ee1098284993b32742038ce988023a1a64ece6b0832398a63ccce3269236ea50bca171bfa382470885d12521273687387838012020c6c48353069201fc03c82850f064a9c118811319d2204450489cd140e0a445094aaf9bbe379c9c98dce8f07020c004807f1a7e08cc03c807d00ae33a43c18aaf19f610646794aaf810631e420c89770836354c6608dd71d0600b413a84a3155e34b43a3812c98f3331c6ab8ddf16f63a1c0168417155e3a7c3a39353025a34ca3c1c07900fe015c3c18cc719f6377c5bd8c788f0701e403e807f00ae368c6738cdd193a00b43c1808a9b4701fc6d1874723d242ec6b24da3a8d23292674c00900f201fc03e8dc919d238246588d491c021064a3487838f061d1a69fc009010634fc7048e010832368a6aed2330df934fe004807900fe020c69f8b7b1aba368e03c83e7022628326aec4191a8b375c13a8cf29a7f0d24004807906a601fc142808326d534c61f9923e99b749846e44c9580963252418c5b9106132e625586df1b7d32a60b2819c993306240594c958b8a09840fb4c91821a0022646c00d008200220c7c1a90356063a644c06d21cd321694c939a8efb16d4160877c98f331e4a344c81844e50da63ec27502ea527c63cd2a103fd31d68f5926e98e30d4c1a081a7035603a4076804b04cd31a60d381ab01dd31960d481ab039e01fc0144c5d809203ba629c5b7007e2e5e94d926e955f47a40ff475388021d4a54ed39507952a262d285fe950725dc9978e4294a7380474793151bad292e2a1836f0df9285e70484071bf9285603f942c93c70ffc9f649cd8d1a365a408c5330a5211aa3ccd391104d1cf620094428e5f09dc9c493148b2f05dc25e928c838f00fc2db8a15294d063e2c5858d00510346031938e801303440048811031e1cbc0e38e870446434a0e3c0d11022073c0d481ab0e7a071c02288e70051071e3978d691022063c39e80d1039e2e2c004861d0a420d4c1a0852f04ca294c2cb8043038e19342e084b48e7b034440881cf17161cbc72185a9198200240c7861d1ad20d4c0d483410356087c10d826514a6405ca0e923d10121cf401483bd0b16398c32683f90baa19bc3f0473da02e389c1a0834f0086028469682db0572285a397c0d11022073c5c58d6906a606a41a081a7069e06ac65287990446087c10d82650e7a0ef40148043014202a405282db13d21cbc2058a4b1a4a278c4e68131142d1cbe7258db3049a1cba39ec73d1c9636cc735844b007209342db926f07ea285691083ca8e7b14cc29485210a5e1a0c5448a151f3243343e185d50e7a51ec93e4a159c7e369c2ea947b0b564fba3ccc0d11022073c5c58799142a2a0c544c3ff081638fa541ca150f3220440c785f1042e09bc652865501a2073c5c581fd150638fc54485d500ca2aba541c1ab035220440e78a830052063c8778ca50896045443a4a839ad21e64341881101a2073c5c58ca506a60d04022826521ca2a0a50acd690f32204406881cf1716063c2f88217194a0d4c0d4834103560ef4014804504ca28545418f990f861cf4a3d8d60950701140d38a4b172e2dfa50ac6830816199c5258b868f33002440880d1039e2e2c0c790d321de35a4652835303520d040d58e4b0896439c1de8029008a09946d9824d0f3111b6ae18028831f034440881cf171635a450a818f043e086c541846d1952331c6678cb9007e16ac20590bd272511b66b480d11022073c5c58a15031e087c10d8a8306820d4c13285330a52119410d81cf171614cc0d481a70a5206ac1de8029014202a44f4846b021609bc236872f08162a72541ccc11c863a3c7438e27202e51ac20783f91d06398c9d986db1d2d063e50a80d11022073c6b481a90356063c5418cc11d1e3a1c33c90ed077a50b4014826f008a405c60ed47b17fb51cc3bd4a8381a220440e78533035214a40d58a83008a2ff2541cd6901a2204450a818f039e2e2c1a983410692099460e804321da50b4137828b150611b4082872e88db392c6d38e5326de) (ReplayFast.packedGroup 6 0x25dc7218a53006657124f6c1a7035636ec72989cd93da314a4bbc1a7035619ec4f6872f1b36314c6e744a99b12076c2998529001212a403c8977254e2bda254cd690e62002402b8d8903b632f4016808b0e8e47a487380771ba64c542548e7292ef0b5c004801d03b6319403e807912ee0d3c1a4830092ef362411390d310211cc60ed89770e6200b40178c9f147e128c6628c57289e32d425586e319a525de39880311ac2362416b81a703561fca401c21d19291cc616b873100be022c3a4923d1b124a442bd8c69048e09849378d608e630f5c6c481db00121cc4254c61d0d161794254473180be022c3a3927123d235a46c481db0b721cc440185eb252215ec2ed8ccf292e31e410e860f0d223b3a401c3d719b63404a4c473180be022c3a391e9001201dc6c693151ac912a62998529095219b2351c3cb244249ba254c10908cd0b5e6b482d721da076c25485eb05ae362429985290e620a0c23344a989520b5c0068009009601346c481db06a6069c1a48dcf1b36374c02f83fb0d4617943988285020a314c12380ec8d470034004804d1b9e374c1fd802b268e379a254c05d05ae00ac6c481db0952200c2f2873104de1a8c43d8e7b0bc250f243dc5e326b51a8e6c482d703b612a440185e5002616e400a861d0b420034004804d00561a8c02e808b26721d2471f95bb1ced200e015805d01161d1c8f49271262a4ac473944a9801a002402684a907f6103473144a99c7e100472142d7801a00240ed84a905ae129c40d834f069207f418542d780ba17a40258049009a00ac009800d002a36242dc858105ae200c68b808b18a61d1c12391e9262a4de469c4803809a160402e804b0056362404587490e8e48a48f493151006520c6d78ea518a6091c9bc4803809636242bd85b7040636ec13787318c3a1cb6345866c85af160402e8d891a4a369c72382d7273637cca4387471ca6395c8f4861d0b421a8c72d85e10ff6118467644a99b12076c254872d0e611e0e2db949c8e6314bc290800d0012013402484ae8e5b00342dc872d18b112a625481db001a00240258049009a00ac6e78d1b1b3616dca1a873089530034004804d09524bfc0ed800d0012012c024804d005636242dc840d0b0234b480b881b0e5a16dc6a98e27025a1de4a0d472d844250da254c00d001201240268d2509520b5e0be82d71c8d12a60068009009a012469281db07e600ac2c088390972206c6a6805b025a046c5de41db8106362425481db07e647dc4bb8d8485af05b40b792e085a70734025802883b736142548d89034e06ac16981db005600c439641db85a6076c25482d70f0627341de8c65009a390a3c1c4a903b60b5c1de878318ca0134024804b1bf2394c33c887a8f07076c16982d7100606a40d587832486405c7478e011bae16ac3f647838f0637e2401c05700fe01e470088031bad27366eb805d1c021184401ccf32b8a200a3f6c05d10511e0e0418e8f0ba219e46eb805d15050b5e0ed85a905a650d42d490bd01160b5c2308e8f272635a216bc05919e50b4e0ed84a905a60b5c026804900961e0c6b486830fda118443d85a9217a4e4c3f08dbb1a72174ca4e8ecb05ea38c243dcda71a4a16ac72985d10bfe2024406923d0e9a49740968db68fdb1a0c026804b00920ef46c4887b1b4e349467685ab00b2022c3a4874d247a20340ee85ff0582174c2e88e571cb61fb4729487b8d06012c1de80831b12069c4e6811701da091c50b87490e9a48f4406875f27261f842e9931310f5285e045805919bd27363e192290e9e202404587e100b2016c2e98cdd05fe342243dcdbb1b8636fc3f6c61d0d461704952478389520b5c024800d05a6076c3c1808b011e017402d816d1a36351c737817d1bb51e0e25482d7009a004c16981db0f061d34406874924520ef46c48dc91b9e2abc341861d0bde4c4c3f08deb0ba617046f786a30b411e0e3a391e929250b5e0ed83bd18ca0b4c25481a7035603bc12382d70ebe1dfc3a6808b0ea701746b242d79b1206ac0d380ef04c2091c1de8c651b3e366c341805d0e5e022c6dd874723d2200c16b42d383b60ef425480831b12069c0d5802b006600c40178c6505a647dc077841d04c236bc65c8d1685af11843c142d39b4e34942e28c9504c207ec169823283b712a40418d8905ae076c0158033006200bc0d381ab01de09846d38d1723ee128c21c472d81de098480b41db83b61cb43a4808b00be35da396cd890a66069c29485210a5e06ac91e80ef048e09843af95bd24f9076e6c4861d03b6012c006824701c21cb491e875f1ac11cb639687c7273e35da396c1ab00be017402c8dd319e20a0c08541db80960124026872d0e92022c02f805d00b638fc6948dab1ba6353c2d4949d03b51cb66c4923d0afe34943968da70cde16ac0ee864d0582170472b457fa4521fb216bc4a90afe073c3a9887b2b7a39cc2e8867905ae36240d481ab1c7e0eec0268029139a015ca3749ed848e03ba43dc1cf1b1206a40d381ab0056000c019803110f619e44e690110f0601dc01483bb0fe61cb24e6c533034e14a4290852f03561fcc93e487b834e06ac3f98dba8f07069c0d587f319c51d4e2548d89034e06ac50b802b10f515fe2548d89034e06ac2bf85d70ea637f43c1929110f700c46cf87f384c203ba3a9c7530afd1e0e01592908ea7))))) (q (q (q (ReplayFast.packedGroup 6 0xa327f5c0e504c936ce2a68db29f8714fc22686fc9f230d8c37d4f03a59e3662767c729209d3b2e2a5870e9d7307841344eb5863632a2757c70f2b163aae12286249d4b0f8c2194e9f86360a946024e9b8e5203c274bc1e705b53a3e2a5837d1d1d3a4e0a382da9d1f1afc3874e878e4a413a741cdab109939fe1f184689cf7058c1f484e09cef074c6ef4e73842a485a737c82512e539ae41b876d0a8625cc37e80cd0c4e504272fc8370eda0de42a18c5712e61bf41a68e5e9ccf1c9c8274e638caa1a5272fc0cd0c4e09aa72dc6ab19e1395e27f848325e9394e2a186fc9c9f20dc37e4e4b82124e62723c1a9054e47d2715c54306de38ac0d94e3f8a0a0682718c1ed028e0b82715c82523dd389e3c887709c47052c16d460580f6085a1e8c60503de0f4270fc13b029a00a2708d203073938361bd92d69c130e1c59e4e0582960b82700c34d067e0d4c3b14dfd869a0cfc16e4df985521aa26f7c2dd05be013c0fb47698ed21ed26f3c62f17d9189622086249bbf0a9c0144ddb8ba2345a6ebcc9505c5374e1d08dd325851d8e906876306b1374e02480ea9b9f4b0c1d0804925a117360f0823087a30f4436085cc9b9320543bd4dc786b2483412085a095b30efc56c4dbb86f236ea6e1c62d215936fe6cb82809b77099c6dbc2c906b136ce0a881c298f3153463c4daf890a12b26d5c7450735369e09586ab0965368e28595709b3f1e44abb4cc786f6331a6cdc62d2a9936161218a169b0308f48ee4d65997207dc022843a9aaf197c33185a09aa70dec1d04d4f8aba11aa332c23d04cd198633086650b41353656b94f49a9300eca434d478832518a6a2c3f521ad20461fc881098fb017463e4a898bae2a2269cc3632b3134ce02e8e0c9a5b10147114ae9880a2ba2694c03f27a51e361ff878c9a4b1754a134d1b843a50c268bc40b219934262058fea9a030174951428d871654420eec5b503b904be018812e813302641464cf789065622096c02f025933ce1b394d099e30de4a764ced80765222675c05d28bd33a601b90de99cf00fc9e047df89e61f7a671c063264d1e6e0e5879a8547072c151473783961cda66fc36b193925ce1b7897299bb00fca244cdb8bda34ca66bc07d1cdd334e03794a4999f0dfca564cc78a9a530a662c04b2799330603e94648fe301a43f84cbd8cea176c13c86190cb925162e2894498cb0ef46324cb980a64dc265ac3772a9d32c62a79580995b08a4a514ca5885a49fa422c07f1089328e02992ec993f14e423a8564993b1504ad043978a820e5cad04c918a820e6c90195a0991b14f41b384f70ac6489caca4c89a586564c0754c7987424b0c061923698d3083c036823098b3053c0e14c5786de150c3b688370366538c8f74c0586fa052c35f82de977b08249714aa38aae0e24365956715452dee2f984d307e12bde2aa856295af038caa84aaf8aa614f42b14aa3862a0e7a541c3470676099a529c37b037d291638d922c947f158c9268714942f0e4478149ed869a0cf40f08266939b0a1c14580c329b525de1bc94cb05b925ce2a181b4928b012c13081fa90f717047454811806616a4a1c85d5006616a4278931907991d4e02e8fc28e63109c93f42d3835206ac16941dd85820772254c03f1f21076e9d48202813b076c04e8c6085af0ca4116409d813a0b5c1a7c06d19210b5e6c4834f05ae12a403990e689530fcc6468533035214a429081ab001247dc2b8846d077a3194014846b1af635c41a48353050a102c2048e9f1c0a33dc6ed868b04ea25c423b897488db35c46c083f71aed0b5e04e8c8d0a6606a429481ab05ae12a42368d6919be0d240e7959712d209d46b244a9991a14cc0d48529035602bc2368349039e565c4918d6519be09d46b442d7812e025458a409d991a027495e8008813b0b5c04e89f085af0d3c1a98529069214bc398800900e601c4036806f050a137416b89f50ea638246fe8d491c0a12a425e8a448ea70d3c3988009069201c41a9806d050a27d416b807316f627ec254c4a907fe105473342d78e6200246c4897300e60b5a398cc8d25791a8e2db86a288df16dc01f8730869f11bc3a98073084a0ef46468c6519d60fc426793b3069e0d2418547f3816a02dc0cb822e8ea7076c6308c8d19121d4c00485330a52119c08292bc8ea714cc29481ab08ce3244085473580d621ea351c03f0d451cc698982c127d112a66a28e0088df076c63043e7807e16dc93742d78a6614a4036846e83b736240ed84a907e625cc87681db1b1214cc29482d7001201e41f3846a8b0301e439a42d789520fcc6c491f7077a0b5c63281db06920d3c3988079180a1602398c4a907e636240ed85e90b72251440844a989521cc46bb44a9895235a416b81db1b120ef4632934f0fe625dc3a98d71077a31940d581a9005207344e6803301161d1c8f4931508c227b24e6c9cd1b9d25de1de82d718ca25dc02e805919cd25de1a483bd05ae31941a982851ad206ac0d487f30052073472784a903b636249a78977142e33b46e78da704ea00c44b4808b07c61d1c8f493ab264e178472d4a1785ae0ef463281cd139a00cc045874723d235a40d381ab01de091c6298ad703fd27360d381ab139a366a3f9c4a903b636249a783bd05ae31946b481a70356015c1f387f312ed0f9e2f485b90d160f9c306497793da) (q (ReplayFast.packedGroup 6 0x57de7f08788abeb059487855f3849e09347b35121a24227ca644c54f2436030c64455f18b7616fc16e55bdab7a28eaaf7c5a91fd957b62ee9362a13342148218ef3212e40bc84c909300ba10642d38828abd7489437d42cb86f20b2aaf4c37d2b161c3a51fc555147d1f2e9a187cb0066419a3e5c66f0d224d0c84a9067089216bc3e555e790da0c54427540b890e502aaf2d5e513e5573e0e695ceabcb277c66f89fcabc703b477990851e96424c20c89e8abc341147a190412092376c81e55dfa7a603ba617c4f3185d57765a995db964a337c55f4aa9854e2aa2aecc31b23d9575e2c6859b0ca1502e153940a9997161466555d58a7614f429c8b008d731ae495955d38a7614e4528526b8b7a12b224ec49d24d5371e1bc8dc6aba3410c842902f21263e046849066ab9f073c11655cd8eda337aa66c3792999572e091845ea7c74f8c07755c980860b8a167c19103160b3aad4c073008a02da6dbca152b52438c50442cd859a36daae2c5d10bfd45c68b889f8ab8727b41938cf0ab830a9cae044d389a6117aae0c137025156fe03a807721e156f6514828f143956ee9149336ab7314ec29c8b6cab6f14ec7c855a9ab52282a61ac53b0a7230d26efd20d1bbe0d62adac27904ea40d2ad9c7d50ac94ab61b192ad1f2145c64f9828f13e923b648388ed2a662472890d5331409441e890910704ee45c2ad7c4eb16a956b63ea8566ab5356a450446eb89ee1baaad4c28f140d4a6e239929aaa9b11ac29a848526a9480e66f9203265d1ede1c487b729f1514e0558116993b034c3188c9c956b514c55a54f384d6013ca79545386ea48b255acb4b156a47ce18f80bc956b2ad41bb922c956b2ad4a29922d06e647cc569522d871a0eb28f9c367170a2a145dc81312b5247ca55ac38d245a2ad2628c54b24b61c2a584c2150cd60a2255acb09156a3142729c36f0eda20dc4b98e53019a5532ad5c54d199d0ade15b86ecab5320948fc55a584125472173c35905ce0a12411c5b91045568e2e486c299ef153467b4feb811a1de4937400f80da003c05a4aa183c63faa0a0c0e5028206ea357c6af1541006600f8019021556862308430ab3708bc11680b10c19566619381e7014a08b2a2bc109051149d60ae9456a3e347c493a54bfa97e1baaa0ac38906ba5052ac4c32b224931662a6837f01ca31626f3c62f1bcd56062ee85e10e2555de1b186fcaae3112461e55678b6a49ba9c7c54d25a51a9e2f986a69bcf1ac437c46ff86d21bfa5facbf5189a2fdc3188c5097eb2fd43168de697eb4e3c5fa555587020d62909c3672425437e30390deaaa7099430e954f8b8a1922a0ad415073955363138268aa5317e404182308d4b1a9436142c386ce04c41618cf2aa3301240aa5511855a0c0a9dec5192779540610494f58722485a9c5c3892715123624686a8a9db150ca5154e58de20abc1ac54e3803e004407454db83c608c2a68c6550e21532e39094eaa9870d74a2854ad8c8a1c6ca3954a7871a5462a52c3e30871528e187927f19e552760f180a50469526e0e681cf045d526602080e8a92b1614336548986e65462a43c37307594fbe2a193eea8a30e24a2f4aa78f5a478ca7c46b3845e514411946af86220c4c55341af826206ba2c1c6af0d66160aa3ec5e90b412a8660d83151541389e1b5839718413276a9c8e27193951ce2a59560a8df51bc50b5471850e0c84a37c34d177951963339586a64f4c9c3b754638712484e90987af28bf0c441cd545785562ef2a29c31d01795146022957aa89319543628710a8870aac1ac543f8caa1fbaa1cc267286b012ca18c5bf03f12ad62a193ef156950b63ba8841243150ae903921529f1509e2dd860f0b221b0aa11c5bf04d1506e0b2855d26214fbe9f79206a82b484c3d754118b0a1b0a9c2c05327090b0e3b787a305854ff62dd86c2a7e308dc3d253ef907e1d0c67950ed8a860dbc8768972a7db09ac13393e9809650529f1c04905c54f7e1e083bb09594f4e025804905b54f361c78a44a7830b7c02782dca753005c00680ea9d27079c74953998c020f9421a536ba6d6011416d53978e4a41829cac371256d4e3e3198c4aa7173a0c38b537f8486554a9b8c1d1039e0a1a9b7c44125a54dae16d92ed03ed4d6e2e2864aa6671bcc99953558cd219ac2d053538092012c170534f8886374a9a2c60b0d313a5e24184b5096213f48fb47e78fce130a0a6c37b029a3a5a997c35f07394cae35f8e0ca64f1d9c0c1531988d611a422094e4936726c44d98028a5ff485485e52f5a5da522c16d52ed85b6172416f52e58d8a13926f7c2dd0b8a37ba970ce2704ad4b5e2e28822a57b0e241ce52ada3e20e727cdcf9b0eed4a9e8f891eea547112466e529b8bfa1a22947c5110e2d43b63ba90eca51b14b428f84aea4ff480c1cd50e582c254a2165c34d0596099a6ddc6ef06f236ec133852105aa1c3a164c3790592439293ec37903da4042932c5f10cd91af61bc86bd0c8e1c22930c71b01e148ce3338288a4470dbc8f9522187ca11a2312c63d0c4a16828fac721017939ae1b78e6aa1e30a941804fcb9f9605bc7ff50ed90821bfa872c25b06b1438e8138f7904f6412286fc6030b41435e1f190cd8aba119285fc34d04c9003e007810aa17b0e2ca7c4e5f86de397a808c04104c931c63138c7092ef07bc4bb4fef8aae) (ReplayFast.packedGroup 6 0x14c437883570a4e147c0e696610d4e16842f796650db63972b32d3930db63b32b30c5c50b9259842eb86e11bd9598641396558dc23b1266dd6552cc2598c66d826f2cca37546e885a91a4a3762b32c7351c821f843418e6499b7598c66d8e251c4216a46928e28acc717542eb8dd499b71bcc41396630bda19b433787e11ca2336c73056638db6397473e85a91a4a3a62b30c6f30de207341dd85cb0b4217b4b2d565f8db637c2b2dd65b2cbb1b9436c8e38acb7596c7168e3909421b4c71b565b8dc2595eb2b96598db63ab2b2bc4a10db63b42b2ad6551c4a39d49c986e10dca390473c84a11cd15956b2a8e330dc23b24b2b8e5509421b9475356578b52349474856558baa19e49c985ff0b4e595487a8dd0acab43d46e68ded0dca12846ee4a9d8b52169c72c4481889216bc54e8480aca7178c6719651a3d60f9ab1ac3772c69593e038821f016d076e03581daac9b093c937564b80c609d40ed51e580e2011410d80b69abb171c8f24a5788ea18b46ae4a4fac96295c3198a4eac9718c43178a50ac830dd40dd41db8bae076ab16c3890a7658b29f4c65924a14c36195830483bf16dc0ef4feb849e3faa945c2d527d146ae01985d5261a1f8225bc06f008612da8d4c00301a1466e33d872ea30b466c8d49185081246aa14cc06b04ee4c549458298a33759048cd83f5236959061eb83fd2c8159268f49328ac8f01b405a5645805a022ab21c03101154aae2f192aa8ffb08a464a41f5889e00e40fa87fcac83464c1fb91a89c2338448ea563fab665482b1ec545095907061ba81c0948f291c2388a4e87530dc4b1283a883bf077c1e7563b88ee290ab1cc071042d35666ac9446971318c45c4563789ee159ab1ac71d0e1547962a284fb23c958ce2a18561244a47bab18c3770e3a0eb2b17c295265d58b61b18af7147e1fdc3ff88370e8a3e4436b839aac3749cc7c8561786e63dd2b0ac363052a18bca84932eac270a541cc560f873656b6ad687b4abcf180c34a55e38ace1c34a2855e186221edaa2fc35d28bd1ea611c87a9051957662a984eb0ac556561b381b2aaaf01dc4b54eaf9d5e11a29bfc38b147d368e2a68da29023017c40849e380ca278a696c0311a5949d6190927483bb00ec0ee4a2b8b7628aa755c3672b291236083937e855f0abc24646698cd23aaaa83c353013a189c1a0826aa8b700c480b42d1ab2e0b429b8c03f28b527369b889cca9df0de4a774f9587ea3e52949c157252505ce1d98172906701ac419439786d60e5a6aec53b1ab952a603e9556886f331c21b53e38b16184a21bd4a91a8e10da8b8c3d3155200a284bc361212d10de21b855f2952045c07f811922e21c9415283191d1e0df43808c9527c553963488e8ea9530c5c8b85469835253928b8d61722e125de2dd8976a6a70e2c478524f8aaa493c2b152b3899e27628b8c4370232045c07f9171198e3a3c380935301dd45c68b8961aa4ff13dc5345171886e45c407f837124fe0e9c1a292b2a8170db437d53df8a7614f447152b3998e577a93fc119086d45c608b84369c9f0d8c72750d1802e00340775097a4fe06d26fcc137281510deaec84369bdf128416f4db7904a54ca2bec6fd107e1f5457b4437ac2a10dc2af857d1bde1c9423480fb0d2a1c0432283191bf20a246db4df9877a073c17a85f71bf256326f7c3170afb58542be84370cde157c8ef872506fa1a543808645198e03b41528def05be561c25191712bc1415e42284689f03573c309457da3be15f27a5c5270a6211aa2bec57d1a8f157cb074a278d1e11a23b1c55d09b915f63b191ed0af9276603e83f08f9717dc2d0457d8abe15f434696128afb10dc3b18cc70afa426477990850f96424c20c89fa8f9710dc23486910bd2477c513457d88d20f8c4ec83f30cde3bcc7c09085212e01643e590930ba203b47a594691a8e1d1c2be881921a2410a3e5c3f30c161f2a757cd4f07e1289e23483bd277a157c392837d1f02410c82b909704f2579c75789cf062a289a910c4431a9d1d8e18b84370abe4b3c392837d1d1e1afc2a586270d221a3432093df013a331c3b194a92bc6148c2ae95070fbd1d8e18c8469244236dc144839105ea0a9495987628c4b16841208624a9533a3c35f854b0d1a11ac29594a90a561474258562b86fa1c3aad9d5b3109558a63198f66ac4f1554a905625868a0cec16e56238aaa0e241af9254ac431c341cf561f889e3d22b01c1cd2c0558762a7870e886f10dcaecc68d2bb1586e2af8724ac330e249284437886e585e2af960d2c2157f6293853108c957662af9612886f477c6639617090a189c04e96152bb2157c39292cf2bfa139c21b56178d2a58562af86912c273a3cb08d1df0e4910de35f960d1d1e331c8f684372c22578a6d9c37b1b65576618b95d8a13313cc84c4aa9890e2aa2aecc55f198e3c0c3928e8f0d7e583434884852bfa139caec961189ce189c04e84f3086e426627b89d4890b14f429c89ea886f10dc24246b985521ae2648c36b192112162a5843908be0f941f184852b1a27640e79098ac1f1c94b06c6451d1d21c643a847110e1582e62b87f6abdb09dcaf656098aaa1592718c37903da38c416582daac0f0334b02c3610369580e0e88266a57b0d8c95e56018b8a1942affc627013957f62aa85632bf71fdc3b695e4abf30d7c1c4828f0739))) (q (ReplayFast.packedGroup 6 0x36443708d6c993717d471296791cd90b6616c8d7898b700cc86547cb8de61bc41de87ca8cb7595471745ad9c4239343708e5885b3196c2d68def18ee349c048821d190e175410c8c730de21bbc3708c931936568c16c967718b619bc8604def81220f5c37985310de2149c1dd85cb1ab74a942324d27812208742d6865b190e0f5cb474d0f894637ba32dc65b012208746c347cfa6ea023232dc0910cb6599c2fa87cf0dc21b94b2b48118d0619dc70947cf8122196cb3385f5043238dc71c465b880e175402f809104321f3c710865b1c7a1f8232dc0330cb51f3e96c809104321f3c4088d0f1d52349c0ba8d5b0db63b448d5c4d11bd9349e203805f235619bcb3b8ed29a1f017c0488d2705b2343ca368749266f48a499b4d0f82f605d468782ff0db634f2693c6f10dde568a3e7d2d91cb21f3c0bf817b1a4e39223e7c4070baa017c1ee87cf0e9e023a96cc09104324b643708e20a5b3024410c84070baa017c96c96729bdb1bc46f656738baa1f843708e3d8cde38f26f6c5f50da12a7654e8ddd2d0a37b49f286d31be14f96378968c953b0ef4379853106ae149c28f81cd0db237c435385c91539347629383bb039a172c28f86f30a620d5c3538df12d0a317e3698dec953b1b7c6f640918122359a271cdd92d0a37b42d3840700be3494406874d011600bc2518d1c81232a7440391e90b5a024427193e52d0a324c3698c9705ee4bec62f4a9d8b5a02442718c6f27ca175c379853106ae149c28f81cd153a31dc1dd85cb2ce65a1464985a70da617fc64b86a72d1f4a1463f56738de61bbc337867f0c92322a54ec5ad0122138c9f285d7153a324c36f8c830de21b4c64b8c9b2ce60fe463d968d8be6133436856738dde1f84337966d863a1c8a54ed6850121138e9f29673153a101c02e84e2acd71f349cf4a9dace647a4403878b0e9a4f942eb80910de21bbcb358a9d2cda5a1eb3385cb07761bcc29883570a4e147c0e692870b4e39e475486a70db23b4254ed68515394cde2d49336acd759cc8f488070f161d349f285d701220734b42968d0776172cb33928700ba16942d396871cf23b1420c9645083a47dc66a5287a50e10642ff86832cd54a1e379853106ae149c28f8e651d2a1a9c943568d81225a14b3991e9100e1e2c3a693e5153b2a74b46841908263912b46c5d70bfe5a346fd86831c895a3602e803301154cde2099336ad17380c85d93152d133a44732846119e95a1e2d38e94ab7743a4add8748ad0b1bc4377966ca72317fc9c890e8ace7524c9f2566d85aa568a9f2c091044e361a98dd0f51d6d4c4e33a872e9d83599c2f78eb7048e0174705872f0cf63a22048d6851b0e0d2c1a89689039a16fca3e96871ada59ec2d686f30de2599c2d080911d814aae2068e649d831bc498986d109a20594734817f111502461a58351060602441fd86f106860d2c37786d1097213440b28ec11bba05fc450860b2ce637d2760d3e5255502463788dd10bc6024472e86d109721344b36932926363b02048cdd10bc602443c587cd00be1b2c1ef84011c895a1eb4285ad039a321c2df968b2cce5a1c63b568b86960d44b44c5e706055a1ea3e8c7b18d64c8c63d83f518fd51f637986f1077a51f2b42c5ad0bf208cab41c6f30a620d5c293851f1cba39041de86a6ad0300b40178ca0ace3599c2e583bb0de614c41ab85270a3e073435385ef0db63b3433890aa9c6f1b4cb3884a11c6d38f6b3b8e3cacff1bcc336826f0e6959f622783caa8db104ca36567b86a20d2c180567786860d2c3779673874e1c8ab36d66d190639a41fd8e48acdb59b463b84051c8159b61fb841118f516b61a58351043608942d68300acd359a4724840b1d09349e2528d26acd3103c20a8e44acc73a6436d8e2899b7397436d8e208b5b16b41f9822504360d2c1a88cdb2cb31494181531386960d441814cdb8b5a4c4c66d55a1ab420ffc2058e40ab4339941fc8e449c5b596471653139af20fcc1fc923f1ae5336e1148d868b5b08a42d6931319b639b2989c5ad045259a410d81791bc1336e2d682292cd247a410d8de11c16336c67e81ff84ea018c0ff4cdb8452086c2d68e0b2cd247a46f084611d6e177413b82008b5b089410d834b06a20c0410d82252cd259b466d8809245216b42eb95a12cc516b6b3491e926260814989821b2cd249c42d683dd1ba916b610d82251b9a59a4b368cdb101248a42d6965eab430d441a5821b044a0c0c2d6c3bd0de614c41ab85270a3e07342f986a72cce17142e48dd11bb237942d68deca62708a410d82252cd259b466d8809245247a4379853106ae149c28f81cd000259ccb3b83bd0be64ecc29286a72cce1724ad08dd1262637b2ad0d0bb040209dcad08cef2626341aad0d5a11b1d59de10d9676acf31b6c73e56779af201ac6b356759bb201ac732567386a20d2c10d8225060559c636d86d91c5959b68f4966d1b9559be6fb86db1c3159b66fb86db1c321b9470393b3265237fab34c22504521eecb348e0b1bee1b8470b86e51c0e12846fd85a9079a129401e8d1eacd719dc6ff85ef1c2559a64038225043608a466d8d86accf1bcc37881cd0776172c2d045ad8b5a11241e356658b9212b2b2dc6a70605336e379853106ae149c28f81cd19b60ef4b3085cb0d4e596ab30d6611b9a38842eb87e10d0638a2b30c3bd0de6) (q (ReplayFast.packedGroup 6 0x3afe3138355068609ac65d844d04a22fba6b2cd1f003e35942e486730caa189c28f852d1bf61a542248c3d1d7710942564d659a3e19cc32a8627077a007c37986f1039a16846fd869508920f9461e4c0b9a3e19cc3138e4d0892382c32a801f0a3e14b434a8c3d084a599400f8c3d0caa02441a581cd0f9635946f0921704ee302a64cc06f193139a61e48d789cbb09dc3a94e49a53243a26f6c05d2879356e76286d327ca42aa6aacec92d05347e1e48e6505b23a2468f83c91cca0b6474483bd0de614c41ab85270a3e07342e486a72d0a598a69ac6f30dde580268fce95126b1b4c36f8e9927ca3a12495c6f30dde553a494c53125b50f261e48d72902f01949cf47f19d923972363c5e52bf90f3634795fc87930ed400f80910de61bc437781cd079200f449485af102e16fc1e6844917462ecc497892b079616843dd85cf0bca179c3008bb10ce618a476686c710010f3640b85bf125216bc1e4803d0256007c0488935251a0f34b4287bb0f8638a4938874f1a3e31fc022842f26164a5c6aa87f11d31347e02f9284926b04ac7244817879204ac28f852d102e24d25d6d0cb243a39a249ac9290b5e0f2401e801f01221bcc3788935175a3a24224892f07962ec43dd867323d23adc9528d34975b24d44948091175a112433e8bb0975b175449483c9003e380c33f90c0926b0f2400f866f126a19bc49485af079200f41eb801f01221bc40e68e8908922e8c49783cb086a1efc022881503ee091c9ab8d571d6d24a61e4801f0de61bbc4948e8d0b8a192433792d91d1224d62ea90c092530f24095928d079204ac00f851f0a5a12d42e49685175a073429386f10a621bcc048801f07ae172449a84fd09f624a45d18ba70b4211d45d4866308c924d6b4285c907ae024437985310de2149c1a583511a3e1b1436589351ab60c0a697d2a52bf9347e2e4801f01221bcc3778d1f192a1924328866f048e34bc0028cd89a5f1bc49ff8ded0da2382c6f085ed2635347e75993ff21552eb637986ef0baa430433786770c923b1c7178ec30e421b6c9e28f9721550f2600f80910a3e1bbc2968d1f28fe12b46be8d2f0072112c5d1892f079213f428387bb24522eb48f488090d963b5497a8ebb1d7e175468b8d250cde1c8470e52f58de61bc437781cd0b7e16842f386010c9242aa76ac01f1cd23b5475fcebd1bda34d69948de09a5f35f40488d1f28fe14b428f84ad003e1bc43778d351d7634bc313844917460f1c27e850724522eb440486cb1cd23afc75e872127561a52734c5d50cfa1f82697c09128fe34d475d801f1a5e38e42e28eb31c1e39a46924d2f812251fc97a8d35289a32546978cb6a89b38bc3708eb2a5eb02447628c9519a93aee2d485b31d7534d6048947f1daa513469a92f5192a16cc762544da89e16fc048834b06a210bca0b929706094bd600f80911a6a3254645805f006651da76ac5bf003e024437986f10dde07342248ba3125e13f428385a1175a179c30086cb0e423b52734c809100e48a49388e68a5db00e4b3e52d98d223a7269ed0f51d8534d62df801f0de61bbc62a8ccd00661924345934719a134be3708cc89a3f34bc96c801f0122147c29684b5251a172469e8d1f1a694b660488449089634dc64a8ca09a7b2e8c27e8bad27fe1b2c69e4d1f8de61bbc2ea8d1f1942345c337867d0c9234da68fc5a9003e024464a8d371a3e11247c98826a557017c017928582f60232734c3cd00024e7a724c51f0a5a12d271cc04f289938de36a8e1687df0244a3f928c803f0fcc00f923f07de37be6f7840107f639126f7cc7f07ea31da1f7c01f07e648fc1f78c7b25563902698d28518fe101c732401f803e01b429383ef0a62119a00fc04507de0fcc04880b9003e0eec2c5859303f20fcc1a183511bde568471c930519b739b472683f51d11007e1f98091008a02e41a18351003e38dc96c9384803f02441f98045016e336c00f80b907de0d0c1a881cd1bde4e1c0cb8d312a1e4bd40f94d31812201141f980b907de14c41aa80b719b637bc0cb93872616568437986f106860d2c3778351039a032c07e8d312bee4dac976824704d61684324866f1c9235cc1fa8d789c933a247018dd92cea17943978e9099b7024402283f306a214b40e6802919b638de1f983ef247e37be6f78e371cd20fd47424e3788120fdc7324def9c8239141fe8e489a6302441aa834303e607e42e2826a99b74c2c9c3812887df0fcc1f78e371bde349c048804500e602e46989669032e4ecc66d546d84ee2e4296cc4a11c7138de1f782d91c6e3934760c2d9039a172c3e58de101223b0465c4e3787de106420d92d928da1b6c3698e372d0a3a52a36c527077a073428f86f30a620d5c2e586a71d314b663788e491d925a3472e4ec98db61b4c71096851cb138f61de86f30a620d5c293851f039a39542e586a709423b343698ec89bdf07341f78c770b96149c1de851f0de614c41ab86a7192e0b646438c7f082a320c250840f8da6324a1f7c3bd0de61bc40e68def0b420fbc6f78d270816103c20983f318fe07341de809106aa0d4429680452b5207dc742930b270e04a4014950f2a1938e69c3819705bd37be693840b08260f0c1f980910b9231fcb348e95008a01cc05c81970dc238a2693cd8705b307342df947c81230b640488219043a07343e585c91b0e) (ReplayFast.packedGroup 6 0xf942e78cb9048e0f0c00f805d1512022c3a6880d2d0e17fc2d38e3d0e5e385a16cc09107924e1436382d5081e31ec64982d91816321a363c40f0792172c1dd86f30a620d5c293834b0a3e0d440e686c718f61f2cb2d46c7881e0f24b3386c70bd617dc64d46c7881e02441e48cb9048e599c3638ec11cda37fc6ea85e500ba466c73a46c7881e0f941e496670b9e007c04886c7192a1f1465f8dff1c4a37540168ded0db609dc73e85ed1ce91f162fc83c92cce173c0488cb9048e172c1dd801f0de614c41ab85270a3e073435385ef10221fb43e28df71c66376c6e647c5acbe017436d8e190e5e3b32363c091079232e412396671ce2383c7178de50bde59c402e872f1d85103e1eb86f307920eec37885cb1a5e103a271c55f0e41103e1f283c92cce024420786c709c6383c7058c950bca32cc39e8e1289c7007c1e49667081e1b1c1f285cf0122138c2f285ed1d6632543f6929089c71f142714833885248fa3e2c3e50792599c048801f21ea3b0c75b8c950bce1f14766802d10651b1e1eb86c7190d103e00f840f15d231bc63590f5191d2ba61f28091003e017c2718ae9011600b43e28c951a7a383a574d6490e8d1f1665990f519a1138e1f280911bca37a464a873d195d103e2fc83e50792599c04885ed081e1f146f28dcb1be232543f68ae91bba138c36d8dcc8f8b0f24b3385ed07ca2a2402f801f0f8a43a2544c5f90792172c048802f0fda32548558d370db638e471747c5803e1f123f6c3c90b96024401696811c721fb2207c3c92cce17b40489385192e1b6c63982d5081d0f961e496670b9e172c00f80910a62149c0e6862707ca2a245c68c870cfa169462d8c7b08ca17c49ea8c6a98b731bc1aa834b0f9617bc6358695191e0a1ca364b8d81220f2465c862706aa0d0c1358c5b171a0f24b3385310a4e119c335806d19b3043496a4c5babfa2e361e48a9d884248fa544c3c92cce24ae16c86c68fe317b4afe47ed99920fbe66c86db196d0f961f780830792599c1f28ec10d8e10e42d647c380ba4c4a1f2c5ad0bf20fbc04183c92cce0f9421c44819c7212c21f7c7f10cfa0f24b3385cf01224e142d684290f8617c400f85a50bfe20343a687ed1972189c1aa834304d6107449480c307de0eec0e68a13011e040c0b6917125be12023f8c3c92cce1f0c2f885ad083a10a400f8e6d264637823f6c3c90f86172c1dd86f1039a355a3e1c3c90b5a1074afe45ada47e0f22240cd871ace34546b585a5005e1b621f7c3c909fa48fa1e4c1cd1cd21fb43e585a307920b641f78d1f003e12047268e0b006611241e586811ff112060e68e690fda1f2c2e48091142a09bc1e482d907de020c68f801f0dde16b422484811c2e2e8c369843b27ca3862240cc5b0f861d3c3df8797089200cc33e829d1766023c24084f72c5916b60e68e690fda1f2c2e482d90b5a1fb417a87f08fdb0f2473482d907de347c00f87ed0cfa16944958dfb1ba2592c02e8cef1052118472a492b9a3e0f2400f83ef1cd20b643f6867d18b648a44048a891b962a74b3047ed9c9a378401985af0892196e72483ca879339a416c83ef1a3e007c1e48e511d6600cc2d4865b1bca383c36cc5d70d064e4232dc3c9039a1bc43798e69077a1b6476185ef0b42172476282d91d661b4c85582f50cb51b661e48e6905b23acc68f809106aa0d2c32a86770db2379450a86950516041450946d98792394473482d91d6616a41f7801f00ba20a470743c98db239a416c83bd07de347c00f80910de2073464a85c5125634d431e87cb0bde0f242258cc919a232cc65785a90fd90f260e68e690b8a0b641e48d551c991b66734809106aa0d2c0e68d5b1ca21b642e286550f9637ec1438b8d1ba1356e73482d9077a0fbc00f86f1039a00cc6ad8eb30b8a24ac69a863d0f96382c2e785ef1bc23adc6edc2771bd9356e1f78033010639a416c8d1f1bb610ec00f85a924c61eec91491e91012356c4958ea90cde57126adc3ef1ab6524c6f24d5b9cd207343e585c91ab5376e00f809117450fbe68f83c9039a0fbc2df82d91c82376c7568e71089257f437986f10bca16844db868f1d013ab61e482d912561a447404ddb87920fbc16c8dff1a3e19bc340892b1ce10fbe1e483ef1af12ec6298852725010fbe68f809117623aec1f78c8b18ee32544958ea918aa19bc6ed4ea9877a347c04886f30de2073464a85c51256168433785cf0bde345c66846d9877a1bcc37881cd1ca239542e285ef0b410fbe75f83bd0de207341f78ea90dbe1b647628ed1125634d42f9863c9d530ef4379853106ae149c28f81cd1d463aa42e286d30d4e3ab275fc04501220d2c1a88ec89d772ec41de8d1f01221bcc1aa86f1069607347598e4d192a171466487cb0b42382c2258de10bde3adc1438b8d84ee2e325d8cbb11d7e3aec6b94ec980e610949d980b92616065c1824ec7832e02e275dcd8f1a3e11240e686f10de60ef42f785a10b92007c048851f0a5a3aec5d14ebf97620ef437986f1039a321c64785ef0b4217246b2cc9318171b4c36f8c9727ca320a5d8cd1f181631dc22486730caa189c04886951761302e68f86730caa189c00f8091039a01146058d650d2a3afc2248bb09d7f169403986730caa0ef41aa83430696147c75f8ec7051633bc50a964b1ba13b1e08680c3257e02cc01481350741)))) (q (q (ReplayFast.packedGroup 6 0xef41dd8bad22fe10548bd4bad88060ff48c448df91be0ef41dd8d0f1aee326c1118d711a5644346db91850cde326c3478691175a4e0c8cb4e0b849a43b2695c3bb1aee326c1f985930b1618346bb83f51a5646c41dd8c9b077a1a448c24d2b9aee237c68783bb1936088c1fa9111045234ac6b88ddb2c921dda6edc24f07cd373612796529b6f36dc6e690929b6f35dc1fc83bb20cd35de1de90769a1f0ef468790769ae344dc1fa91289a1f0fcc2c9858b0c26343a695c3bd07764b1480b4d0f8776326e64d918707f246ba64dc3ff07ea465264bc59327c52eb68d983f52331237e64b88de83bf00fc0ef49afa0ce41dc1fd8ef291bf0ef41dd88df1e363c8c1fa8f2891bf0ef41dd88df080210348be48df877a0eec8c383fb233d21e62c58593077a0eec69543c990421bd42cc858b077a0eec236887907922eb44d78c9b0ada152432488d70866237c316906b2112112c7a78855021a4eba64dc82108da21e41e48bad135e141c92f49af88da234c2a48c9b077a35e44d7925e993711b42cc8593077a0efc1e0855b0a6a57f4233866d050659fc6b34bad88da21e41df83c11b3215dc28388d30a92326a1e4c54525e62eb4410846d10f20f244d783bd077610c43478ad8975b11b44814ad98ab62b621e4c46d077a0efc1dd8527079235cc6cc8d791ac635f4232803f0d1e1a346c38bad1b15326e2ad853490f3069c46985290ca511b61de83bb10f235c464d846d1aee0fd46874d71877a35e41fc83f51a1a361a64dcc9b10f20efc1e08d1d0ad615b429a4d1d877a347468684bc993721e41de90831bb60fdc687909c90f3326c1de83bb1ae641cc8318d7107fa26bc8334821877620848328879104234346db8de987f2421a6dbc821077a41d2686c3bd20ea424464d83fb07e6164c2c586130c1a4f24348908b1de241048448229044616bc80b902d007e01ac686964c904321e41f985930b1637b441086129a3b10241fa9076904321e46f68ddb077a0eec6f4866f0d1e1a44410840d1a3a0fd483d8eef207e41f42d7822927f600fc1278db72c9920866f683bd0776418c81e906d20d610042ed86191dda088c814806b04ee208498a4ded877a0eec6f6906307fe41a26f6c3f5081641e26f4cdcd10f1376e1de83bb20e60fd48414dcd87e637262c9858b0c19325e64b83bd0776369a6dbcdc926ad369e6d38f1707fa3c626d3c40907ee3c8264bc411192d209641292229ab70a941bc95149aab36dc66f4d51863657d269ec5430f56292a69bc7410d09343e6bd8d7d135e424243cc90310f2141c687487990f2244269ac0ad086521e64838d3510f21fdc3b6883712e6113c525487990f2150cb044d2b886634ac21848b389ee22ca69ac879193534061de83bb2b8d326e1dd906490f321e448149af8ada15ac8ff487990f226bc2838910935f21e42738543135e349c3fb8af6935f21e42a189af0fee326a4d7c8790a860ef464d87f509fa34048f189af287e4b22697c3710759326e2738af690f3343c43c493787120e6a43cc3bb077a10c443c860b193624da43ccc9b07760ef421884330b26162c30780af1a1e21e268fc44d20d5326e1dd85551a3e326a695c0af0c1d326e64d85430ac60ef41dd843309d613dc45680ad10ed349e1b7876d106e3f0c4b94c9b8776326c42383bf07824be4a2490d69a3f1fdc64dc76d106e326a68ec44b089232ba412c8251495343e1dd83c10a8a343c2578d158d5604ac7154d0f87760f04b1e4d0187760f043b68837244647bc09586ab096933be0668caf9cde292a64dd1ef1b4e488a64bc3bd0776316e20b840522f5302e2d484132b752e9e2d88fea85db0bb49d64b978b0a163c3264b8d87e616e44214ae980e24d323f8c05b0fe12a2602f8031172d24ae2d585fe8fe300c40ba808c8fdb0174b229299097d1f161ba94bc8f7b0dd463c41c78896071a363c69504d22f9a25fc5af25d912f63639093210a0ffc83b44bb89763f8c25f9080897712f425d8fe88d8f1b1c843840320e91b1e20a83fd20f11a9e05e83a706ee1c822fac3f50f7a4a8a2d6c5ab1a4912062f184011a01103e30e94950c910d5e5db85fd174d0b662a396348123014c00f8c652901007e00f82d91d0a0f24b338091270a103c71482d51d2a1b7c36a8356881f1b7437283579d32179c744401f803e02441e4938506860d44687401f85b20f24b338091270a0b5400f85f525120f24b33801f0bd6361a00fc2d90792599c00f892b1d11007e00f82d901220f2474c938505aa1b4c74a401f81220f249c282d50792599c2f685e70be60b6400f8e031cca3a546ec8e891d22169c7f642d987920b641ab842b247d0d5e1e4966706ae17cc3f843e586de4814525435786ae0f94b2e83571c5a0f9616c83c90b96024428f852d075e12021abc2d9079216b42168e0b08563a846938e6d2cce172c1dd801f0de61bc41ab8d2f1bc10d5e99090f51d7a17b475b42d98792172c048840f0d8e38e416c83571d820f24b3385cf003e39b469585e50bd600bc6ff8e751bb637521abc2d901220f242e586c71c724e1416a840f2cce173c1dd801f039a0d5c73c8d2b0b4e00bc6ff86d9250e3754406874d025a0bcc6a84357839a0f242e587cb0d8e34741e496670bde2044048938505b207342e585270776147c379853106ae1a9c36382d5081e) (q (ReplayFast.packedGroup 6 0x218c21a8703202e07dc10d80af01d6219c43f867123123d940fa913890ff03e47b4913d04a222ca338c67110fd219e07c83bd077646848de918b236e444caf7913a8e0716642c585510c9a23b44438867077a0eec431855111da03e400a80230e0622448c491b9114e25744a98659089e25047b28469020a03aa453c24f22712246381855111da03e444888a7227922ce07c83bb231a005401189531242113c05780eb1ed1229e127867f12b9224638183bd0776218c21a855111da03e4338895d04a6093c7ac930708d11c0e1dd85990b16154432688ed231616dc43191b701f246f41de91a107e622448df88870e06218c2cc858b0aa2193447691b701f246f41bb83bb077a10c41f98015004612941d0913b01de51ac7b348918dc21b4c8b490ab05ea44ec7f6911290c71544476846d1222218c1dd83bd086632b480b85990b1619341f980f90b2600540118ded0c1e02bc075926311664764497887584a6093489d4867802a0eec0119535238203bc71691711ed9218e43385990b16154432688ed1a1a005401180eb0aa223b490d8015004603ac2cc858b0c9a03e443a886310aa21fc06991d890cf154443388870a9e4612443c551110e11b439048878b32162c2a8864d11da27142cc858b0c9a51ca433c015004603bc926455191da11b44888015004615440778867242a265438d8691249a005401180ef07e634ac93184f7110e229c44889671171498e07c83bb230e46c489b91b303ea3d8a4cac867242a23b400a846d1222154401180ef249a34ac00a858b1a0207dc80b802301de3db48a191b5049a24be27b889090cf4854433871b0aa20054476858b0c1607dc80b8015004603bc7b69143049a218a433c55111da26520fac5af03e91546011855106ea03e41de92c91ba515464768d0108da244476a80f9077a0efc23290d70aa2219c49748ed88da244407c83bd077e435c234885b020a23c448589071daa4bfc4764907920e11d448b524d885e046290ac0f90b32162c34c86950e3619428cdc9a3129e18cc4d5517184a6254a687c01f202e093c701487986aa21e2236c0f915b10f2690a953282171c7c92c40f98216244407c83c908da343c97943c982163fcc48840f9821624442bc80f90e3211b41e48507135538e618a9096932b2154011801501d2220c43a85990b16218c328896781a658a2085c85b021619544b38feb132a586447e499592ce3fac08585550caa49344ca80f912ce042c2aa858b071e1f143468e391fd645c42b24995919a259e93180f91daa466c44d899509ee042c2aa89670ac1466e08586550aaa0e2438b884b0faa58dc8cd5263a4c63fac8eb8f96932b3fac76a8994a4c703e4333810b0aaa1954926d5b326a61c5a456c31f2785042e483810b08e2240a085c10b01f21954333890711e214e41c5924f09ce34ac445c4f71115219e2738d2b1159042e2aa80f90caa0ef400e83bf004621d429c866710ce0e2c38b884b0faa042c233855d2bb221da4b3c0f90caa1fd48f18966a43b0dc473a51ffa98e521a8d7c5550e21466e45385392c3136de6db8eaaa33307e41335195849e1a8a4b3c71707120e2c3338966a327112c2248f4e9a1b24f484449c5a38224f668689c512c218c44de492f924224bc92b893c9c730dfc07181bb023209a487682251c7145fe65884a52ad126de30789a088c74194b0f908881f303e423183c9123921e600f826688c703e42c985990cda21e42738655136e118c1c79231119945f6056811688c724447f58462936f03e4390452988ee11c44db40f98b2603e41f9858b0c1a37a407c4463a2fa493a07cc5990b2645fc231855d0cda09bc1de859d0a523e2c84180650da242e42ef83dd0f921d6407c45298b32164c8bf855b10b619b423185290dde464c1c081170e52237c13f93c2a32745fc43c851910b646142318015004603bc08a51858b32162c1c194e72ad21934252870ea2ff164c2cc866d077a0efc233810510b545f61c488fc86d70dac12881b4993b0dac64e51718fee20dc476510d803e0d541a1826690f3443443c885aa21b0ff448150ed86ea0e9a6f6c5930b160ef41dd84310162183a4d0c3bd077610d2410c821134137a66f683bd077641946f49074948f291c23a963aa1d732c4860d5692127129484e506d8e1a0e6a7f1d5cd0fed23367f188be9043208446649958a7226527fcd4cf0fed3fae29d853913793f8e410891c9f2f14f429c88d6915b13dc27588ac9e47007c9ce4e85a9ce3a1278dc2290c251c261c086450e113c5e0d9876d0f5e24da76ac38d14893b462fc86ec9d83052c726433186221ac41b1921929e221041988daa9d7f19448544ebd871a0e9a75dc6b121513ab638d86452ac13aa632286649d0b1934a9a4aa787122a9a73cc383038539d618b90ea9cdf038c6d94e6986fa0b7a726c3bb07821afc2a584b49c930fec77a4aa786ba2a9ca284e41815a068a71ec6ef034e153c8ff49ed93da33c2716d193089e3db2712c2a5062e0e341804db7a44e159a6bbc9a308ea26a26b8c38b249d34d692685609a570ef41dd8d349a3b007c6dc8eb31d863334a358e0e9a1f151c2a489ab1042234a686cd0d136e18cc4ae4d0d8c5a18bc4a94bad86e6532246fc38f25050ff646f8d0f07fa34746868bac9a1f0eec68e83bd20c5326e2d8964c975b) (ReplayFast.packedGroup 6 0x31fc01f875f00e6065c3bb877b23d22054466844f19864c1c0208cf50172338c10f8dd8919b343c5c09357043e5a246718dd8917f19fc2d7801f117e405c2248f930bfd22fe33f85af007e093cad8489b803e3a346dc8eb30d0616dc205889b0ba6175c85582f51bc9226e3f084a9895220222ecc0151b32007c37983550de20d0c44d81cf0bd6088417a85a10c2a20c498285a30b7a1a3c13388bf2aae23342ec8d8b003e358c1278b7e8bb3007c2ec8da91ca2093c29885272a62281a2ecc0150de21bcc0e785a10b460bd44718e8d1d2a3a6434f8e91003e405c0e283b30c32176440087771bb5238e206807718c6147c296934d0969235e1288caa919b007c7018da11c26383c6fd8e171c32071401f861908920ecc2ec88ec917f366444d82210c2a1a3c7a5489b9b321bcc1aa834b11ae226c2f484610d1e2a1a44dc5e90a3e14b4478889b11e2007c379835506860d2c377822b117e0a1c13388fd11c6323c7538e911d86233420b8681129623dc5f348e3803e241c4738db11bba320c4718ea2920f007c80b8dd91d1a093c13b8675120d239e00f867b11ce31ac6338c8b04ee093c483cbc7127e23da473c01f082e239c6f28db9120709dc2ee805d2876590a473c67b120651f42de86072ae2239a481c01f129625a412782771b3923f61158e071b96380c7098c6f0bba105c47e85251c321bc4377831927fa38da47ec01f1b4200c402e8e071a9605dca46808c91ef181ca3e48f1a7ca0d441a58bbe91db1a7c4b787e891cf007c6e88e5118ee36a472a88e3849e1f0a46bcd9911a60f341158d790de614c42938465279217942de866d1bde09bc39a8d6691a70f3430a48cd803e36f41278ec2917f16e43488648914309dc5e3489ba6864c1425648978b0a1b42445c48309f612b2257c1c3095e12c40269504910700541358267018648ea43bc23d142e0e441ac8bbd013a01d431382d304cd21c600a8391047a0a941408e470356541c9e980292b7e33ea437c36f01a654da435c34d067e0b6a42ac24d1839214e37787229043430c80b459d802a037c9dd446d878229fc1888a7c87830c4c18a8b92877f00542e28e8a85a700541698008877b004497e43bb87760ef47b184491ebd0ef6226844f230d0eee8d88f6f0896465a00ac3bd002903e61ae95e2803b0c6ca094015803a11b4488859d002a240c48584f3154e58b447b8ec1123900761e080f9077e435c2ce838908da244400e83bb07fb13ac51f43c181f20efc86b890a877711b4488801507760f046d18f96803b1b2c485401587fa222c2ce8015003a2154b1688831c7a20842ae8876904358b44418aa7104221aa00ac015003a21bc429886389ee0c5442dc53d15ee1c34013482182a239322c9c35d0b25167600a88fc8b270c3c1cd458b881a0fd477743fd88da244200ec01d002a11b448883fd1326228427b83152c5a0e244d589a30a722bdc3ff87450736009c1af88d329ce253a1fec01d08da0ff428783bd81f20ef41df90cc804f0d8449b401d803a02bc473401d877a0eec00e907321063bfc01980f921660fcc9a3401d803a11b42c58027002a244421b87288b1700541de83bb20a2414c77590610066017c394866f086a4154348905b08923e52013c027002a0c54189897e804f005444d8311112d007600a80f910b60cac2c5801d15b210dc488401d81f20efc86b801510b60cac2c583bb077a19bc152830d01f2164c013801d0b3a05ac56c8871020a24443688217198e03c4839908321220c2c770882127be351445f8385212d162e42d85930b1626da42dc85b07e603e41de83bb216641cc84188cd1dfd216e42d8d01002a009c00e886302d61404394486390c608844d04863877a3b844d083f301f20ef41dd822710c640a4773902b206a2336019934690c703e41de8863119a3bbc77c90f51dd1233607c83bd0062590c3a391e9267241f498a903e90c703e41de900f203e43d480a485b877a0eec219470381e6218a00ac8cd11ae11b448885550aca1fd48f1870310b6005407c828d29aa23c246bc85b002a11b448885370a7a14e466788d68e071c0c48b48cd88da24443818906917313dc9bf48b3862e491a453c5550519224627b8db6910f0e2c9f4487f871e485a381c7032c2e0052438c0f9077a11a2431d5b521c51ea607182648e071c0c23689111fd611b448887a910c620fc3ea885310cf155401148638f52477c3818883243221aa3d4c0152b562334381d4ad002919c618986ec8b330e2c3d445518d6258ca294c105051107de1bb8f7483eb0a9418b8e0c804713dc2b1401588da24440fa81f70a52485443883bf01f20ef4232855d002a008c64b890307fa143cabe955d01dd14a62948d7683ef07dc84485990b16193476a865083ef15440fa80f90c4e19c43818de903ed1c0e38d86928ce3154490a893c8aa3189c0fa846d122203e42c9858b0aa21a5c38d8feb0c26466c1fe84e70ce225842aa85610fee20dc90c9425128d19c623689110aa2189c07c86970e3607d48cd83fd09ce162c2c986131fd619c44de85550ac21fdc41b9219284a261a338c58b03ea164c2a8862701f21a5c30986330e360c741c680150046477c87681fb01de238c80b80d3049e3d622a8c1f51b9107de4a789a30c6226a20fac5990b160ef400a83bb00460fcc47685510c9a))) (q (ReplayFast.packedGroup 6 0x17ec2b884a30d8e405c71482bb1d291b1e3638793081a388415d8e588f271bbc5d58b7f0d62093c76246c7803e36a46dc840d08922e8a2fdc01f06aa0d0c1338b9516fa1b1c20684010bf6093c6d493431b5917ee72893431ce117662ec8c6f0bf6380a3a9c0152b9e437a2fdcb95081a10046fd93431bfd035e00f8c7318ce226c06b8c928a5b3664015852d0dde1bc439e93fd0a3e49ac00a801f0de61bc42fd473d802a007c37986f106860d44af885fb8bf651f42d085eb0e7a08b430a473d8c06234a2fdc5951f010f366c38d9900560d2c1a183a710a61bbc39283cd278a4a522ecc01f1bee368415d8e168ae3007c2b88da51b820af468c45719a760aec1608d22859f16e416744bd803e23346d08cb304a6383a254c07104464e1a167c6910c950a7e67492992c890a6610f8ec6805700ac6b54159ab42336a015c2cf0056011c9ec8158852f150c84b41dba8f64904a484159859e00ac023829702b2087c57480b9032e17ea0acc1590bb20b3c47684a906aa0d2c14c826f050e0a142308b270d8e093c7598e711bca16ac34181da85331764167802b11da0a5c0ac84a90de60a6414f8f4b0e7a17bc2d5866d0cde2c9c1278cff2c96379214fc6ef08c2336434a88cd1a3a2f9c5f0862d17d10a660ac8297059e00ac25485310a4e119c66c88cd164d0a5e478802a82b300ac298852724d236642ec82cf005623b402384a9003e14c429385710ea6087c25e87f30f26056414c8eb30b620a5a14ccd990bb20b3c254802b11da15c43a9821f097a011c00f87f30f26056429885270b560a5e23384a1008e043446683d50b0a128c14b87770ef647a43cb87dd020a2334379866d0cde0a7c1c992cf0abe4ca47388e65197e113423e4297a83a076466a82c1194105661aa834b0dde1a54143872307260a647a58297021a056214cce891d6639b475b824f0d020a623c9cde11baa0ffc6ec44bd8ae212f23a9c0470172065c25e45fb8a3e14b49fb4571808e0d0c293851f0bf602e40cb85711eea4b3a2fdc8ed09520d541a5821f0bf63a247598de1049e1a0439e84610d2a3adc14388a08e7b3a2475986810b62093c6f08cfd04ea018c14d87950f2648f43aa933f24dd17ee10f85fb1bb210546ee93e50942317c6f845fb91da087c25486f306aa0d2c2fd82851e9617bc336866f0e7a1d4c13a8cf5082a33e49f284a11a161b4c6834753802a1bcc378893f0b42171c3a98cf51a0e105467c93e50da6342a3a9d38921751cf61278d8a8bf70d541a584610d2a0a1c66c8159052f204433f8e8c82b323345f78bc704ee3b0c748844d19a100ae16784a90bb2366400f85fb0e7a1d4c45f9017279e36d46dc8c671b5a017c14b802b02b122fe00f88bf1a622dfc11888d71012201c91e92710ebe0004018939f18f5235e46b8e8d1cca19fc2ea892a91af1a0c2d6892b0d920bd473e48bf9d123acc6438e6d0b621f2e2008a888ea712a437986ef0b86192c34695fc8e7b12a400f86f30dde1d4c2e191f70c9619bc34687cb202e319c6d68cab0e7a36f23e5c24d199231549578cbe8ea7007c363889b0ea636e47598e710d064aba3a9c89b119a013400f824f0d0236d46d6805f02b117ee16785d91b32007c3a985fb11361f2c6da824f1d65226e00f8c67049e322a3e5cd990bb20b3c3a985fb1b161b1c20c8683003e169412787cb046236745d4964b0d2a118467247cb803e073c3e585c71b821b4c17a8dc48d8f343c74645fb87ae007c2fd86c7202e31fc018889b0ebd1b1e2fd87530952318c341841917ce286c99886948bf717ec3a9801f1b6a3a247598c870d0216c4018926f0ef61dfc3cb874d053e0a6c1c98015009a12a41a183d50b1a1b1c67e8079018631e407746c7803e36d4018805904ea022c6f08417108a3a8427d92ce8bf71d4c25488cd0d8e3a247598cc90d0211345f78a1d0bf61a52363c753119a12a400f88bf0d8e322c62a844d11ae2e044a885c70f9608c2363c68308321b1a46bc683119a007c36384191ac9233600f88cd11ae36e2466c24f049a3332363c6c70bf6286a45fc3d7003e405c63f8cc328f6226e3bb91e9113637640e787cb0b8e22fa44dc05d2d151d4e25486f30dde170c32844a9803e0d541a1826523ee21e2167c5d91b0e226c6cc801f11c6405c72285b7059e3a4425482cf1d221d4cad086f30dde24d474a85c10ca11d4e33c801f202e391401f83550686091c132875f0ef648f43cb88092726104c63f88cd1bb209dc14d42cf9c8a1bbc34682cf18fe1d4c123864e8ea71a3400f9017007e1bcc377875f0eee103c32491e904de17043a988bf9d2a1b4c47342cf917e1bcc37782cf0b1a192245fc01f06aa0d0c377894c859f23c41aa852706960d442968041117e0b3c4948285108a087c17a82f31d92137a167c01500820d44296810d01860b3c05a48f180e62ec2471c89b1ae6238c476c01f1ac5238e6cc840b0d062d8c20585a90d1a363c254c4a92725233600a804106a214b40e7821f15d201c4b2794090252543a45fc6ef081d226e6b985d91136007c1aa834304ce233445f85d30bae238c473844917c2093c6e282f51b39239e74c82f51bb1238e20595a12cd24f9474c48cd803e0d541a182670bb236d4744824f08922ca245fc5af003e0d541a182670cfe22fc1fc840b2b4259a420990171a1e) (q (ReplayFast.packedGroup 6 0xb3c5f383ad017a0dd41b882d714fe3072611c131184530762c6859f039a1b0c48f9157049e43f216bc58d002600942cf81cd05ae4ae43618c1d1512413c1279024983b07348ab90fd183a3f7a611cfaf049e3eaa1d6cbe7075930761278a8097cf0b3c0e881d317ce0d645f383a7039a069c2c68013004a167c6b08d69049e247c8f082d725722a243618bef95023ef25f3c3a52b9e24ec48f86331259213e066883f0e8606d2167c09d059e483237fc40b28410b3e1ba83710b1a167c0e686ff059e2304492893b123e1b0c3588bee859f0dd41b8858d002600942cf82cf074a4ae442786c318450b3e2cd81cf002607442cf81cd0042526c05e8be727fa0b3c073810d208e416c80e903321520a147c282bb04ea258a427c37506e2004c01283a52572213c4c78943195e0734aeb8a4e97df412c7059020909f16342cf86c3039a3bea37fc37506e20e4c2c681cf002600942cf81cd0dfe250c48f88c3045a08c416b92b90d862fbc44646ff86ea0dc41c9858d039e004c012859f039a1bfc116823105ae0e9495c86c31846307499d886917de213a611c1cd1df6232260ec393195e22d44c78bef8b3616340e781cd1dca04c47d78fad1f720174325868b0cde57b47dd46ff86ea0dc446089251276150c5f7877510821ac437f4bef99be24b216bc1cf039a0b5a5f3c59b017a0b3c2cf81cd1e9e416c80e8a4f27fa250c15d90a897ab1ac44704bd38026006c01081a701ce00225e6c1d103a60dccb0195ff06b12f1e4c686b113852efe4c586b113812ec644086b110d126be00d802502d505660ac89ae9757166c2c6837f17531924b014ba391c218bc4614b9d8156573a5cac36729452e4e1278f429703069c377838324192dfe36b906096fb263c317898c95b3182c391904e9513250c358895e950f225435888b49503250c4468131118529fe49286b1127529f6458862f1169293e510901d049a411a510c25304a2403a50dc8b5131e0c3c4ce4a07872208f414581a706fe0d6415582ad077e03740728028939b02940f1822c938b1afca0649bd8412491a4dbca4f143a28843168a22935708bc48f4879854a21c4378801f10f21ef416e49a9802e003407449a3870e0a3c90149a18c6625a24cac35d2bc10f0e1e18ea4932713b42b1498789da2aba4bfc389062a1dcea7c8773004d25be29e8af692d30d8ca84839c92cf0f8c3b143bf847a0efa4b0c23d246a0efe142920b077e09924aec3611e2d12b62588e3509591da60c387690735254e1c98ece929f120c97c494d86ba53b24a5c76d106e488c8fe86fa928f0e2451f49418d620c44b0d429f881a0a7a2fac03100ba31d4102425b84b6097c1ac40a7a0324254833902f20ee17d4842409b814e026c014465b8066103432d493d8186012400a493588225172497c6bf1d2e3a3a494c5ed245618741d8492180c64c5248ec7bd0c3a1ad432846c782de1b1a48bd0bb2542527a488c61d0bde15f2485c059005a021a483c401011d005600a91e691fb00546e34625802a189247bc0152bd123c600a8e7691cf00546ef48e3802a314246bc0151c3d234e00a954c919b00549aa48bf802a4c62450c0151aad226e00a8e4a90f700547004827802a31e2408c01513991ef600a887a8c7b005431e4661802a19820a4c01502911e5600a958c8f270054ac5478d802a48da3a9c0152a1d17ee00a8d4c85a3005416845d9802a4aea2e9c0152549168600a925a876300541d8457d802a1682014c0150051149e20692a287df011c21083d486a3013c9d2434b990a520a0accda70822316a06bc71922fe53ea015c02b01ae17641f7852706960d440ac96592cf5056600f83511a6217e40ac834b045e4e9c180432d8a76155451f8563065a57aa293c3ef01ae17e4015801f045e2c5225ec53b0af9113600a87bc87df1e4c40887930f2a366401580d70bb21d4c1f7844d003e35e46b18d8f1afa350c2d580690f19113629380710f2a00ac2ec87530a62119c66c8015003e0d541a18d990de61e54932868d04ce1bc495287930056035c2ec8753097a2f8444d844d194d0fbe00a8753003e1bcc1aa85310de20d0c29391ab0ba64a94932868d04ce119c46684bd17c2226c1f7844d803e113480b8e651d1a51ec2ea9241104d113600f834306a2112c22685fb1c5e36e416e8ec505762f2a44dce0f1c06113465945d3a3561d4cb3788a10ba622fc33c889b101223b491e88cd28d632dc92e8ca127ce128c65d48cd8082507a45fcecd0db638ca450c5d32cde363c33c889b114235e244dc01f1256226a450c80724e24d24670489b9b4a1b6c6e24853894a0b723c9c02b01ae1e4c2ec47958056035c2ec87530f2a34c43ca881181ae17e4015801f046a36642ec834306960e9c9678b9d0a122a0418a8d6c8f2b366401585d901ae59dc337875306860d2c1d392cf0f2a142410480ba8f2b157c137801f1ad635e46b18d7d10aa278c653810d19c11e4e3a98d7907fe35f23a9c351108a13341a585f725660c122e9c5d30ba23b3239ecfe106091b1e018805b011917ee2e385c11ca1176606b802b1b061b946b6457187261c8a296cd6d057636421e6c3cd0a5a2f343168bd28a5b18cc3178c22879b30945ea86311855035e6c3802b1b32007c37983550de20d0c37783cd0e7a4ff429696770d22099c3a985d901ae) (ReplayFast.packedGroup 6 0x25c45258923107e1d0c44e8321150d09ce1c388bb06c2069431381cf039a292c1f28835107e0c343a18959244623cc15982b90f4a09c413990c70d1a4312496c1cd03a21ea43b988bb0026006c0128021137225b44d98caf14960e1c69c80cd107e24b4186874324022e7442f4927910221741b1853f0c161bf4a4d8841061a36aa436c62711d2249c06689b510d9260e313809d241a073c6b38d9904ee1a344c149b584c6189c04e81d103a61bbc32289b490db267465788cb01c621b2493c8e903a2073413288e906fe232c3138381133a0de44be8a4b107e1d0c2a18cf3113221b44938321173926fe18a88b4935726ac42b49b5810e0d624d5c1cf03a226361c8951c92c7004c00d80250042425c5be853d136524e649c83210b2a16340e781cd2b3624e23d4c37f0f51244e1c895a491bb166c2c68ba885af00dc6f1926e859f1c0c4df4087951223e442b82cf010e0c341c88a871245021e04382cf039e409c1c28857073e1eb48f188ef020a56047bc806321f50b3e13780870b36165433690490cb2244a043c087070a0cec544885703a2074c0e682d704de0b3c53e94e704ca033447c8ad905260c3446e89b5173a53bc2a088b1172a263216bca891356021c19d8a8910ae166c2c682d70a9e55a4a73864d0e1e55fc39442d7810e0e14544885703a2074c5c9830d07220b5c53e88c512da2e74a77854111262e544b14b938676166c2c681d1039a2e4c5d180cd04ca193452788e897470e145be839112d92e4e1c888c495b30a4c46e8b7d136929f649389390526248a4d2c5b50be9021e42b8a7d010e413c56c8a870722073c81c859b0b2a004c012866d21660c644d2827702aa258c44981311f812df62a09096810f215c0b685950b1a073c0e69039204a413c56c80ab04623bfc306805d0062021c1f98df30e8e42cc0bc933121052b662ca858d1272183c853868321212a26377838d14fd2a1e2ca858d2936573c057860c94ff2f340734a7d90ae166c2c68e8494431914b0149c187023aa24dfcf771f0e09dc7bc49bd86c238424d7c50124bd26ae1c88964912b0c54188889484f73dfc816827b21152696462865911b9266e1b085410365263e4e08773a78a1dca4c5d55f0add262628192f6930707440e98d8d1b1e0d624c0c50925cd25661bc895892eb57fcb01495f863226f21d2c1cf03a20b5ca8e83a492b3074c0e6895785ba24c668a82da8ee722ec2cf85950da2073c0e98773061a0c441838303135e0cec47988cf83a6073471147738712233c3b989be919f0e241b081cd0a86255c467895d0d561ac4095898905c20c64498495787121dca4a8ce8329f1250e91295d8924b0c640e981cd05ba0df44928943209e573c05781cd05c22544251903b20961b8c8214951a93616542c6860d0d220734807903b2096411c81e90410b6200fc2248d5892934b9c2a294b69287573ca4d80e70026006c56c80b4924b0734702491f949e3d3c5108b931e81238681c90a7209e41cc8488d091f15236e1268d2891ab0e6c3d8873f039e073427b87692a521bb2467d2a70735232627b885a9183255c1478970915f14ec2b148a986ba0d7c4a1489d91263aac462485f91aa228c7558982909f22a427c89a48ce313c4277889c875b153c73c43a590da217c14a887c85af0b3c49f8965052a25d2167c2cf12920a4c4ac42cf851e0a444cd40e7871a039a128c6b111e5039e07391df0b1a167c37786c304a20d0c16783a70dde0c7453f42cf8dde07346e08e17049e575c7624251a3be16342cf80e70dde1b0c2cd895f15123b4c128871f0c9625644578ec484a3477c2c6859f01ce1bbc3618a89123e3b4c01587210c160c74a4d40e781ce2e040098021003607440e9837706b203bc00440e78b1a167c16782d7075a2304464837106ea0e9407386c3109e19c412886270d3629f47ef8b7d02622e8c46e4671909e189c54386710c5e2f1c34d82518b2a16341158613268210bc25940e785ae0eb4464837506e20e9446082cf065229fc2c6859f0d86189c2ca8013039a008412880e7015a184c34d893b0c5e24e2464c8c1059e07440e98359039a230e6b0824f1ad123068ef83ad05ae16340e7801303a2006c2cf81d311820d640048bd30d86043414295a7151238546f582751a0923062c6859f06ea1b0c544884f123e0ca45f7484f802600940c88154875b0b3c1d383ad12be213c4ac88af8c5a2542442c7170ce61592427c3711286257c1ba88c3109e073c0e689aa909f073c0e881d3017a4edc3478957240e0a1c41a8555127e478c1c58be6875b0eb41d34671839a263c61188e0875b0b5c167858d0b3e07341ad837106ea02f41d68671118224942a186c314fe481c42782508ce318bc2cf949b27fa19c42ca858d002607340108bc70c1a094405780e68ce3167ca4d93fd0bf2073c00981d1039a008430593b70d1e0a1c45788c911b6233c5ea84f30a760944a0580e7107602ac39f8671110922be0e68543115e262c4c084f30aaa28842b1922712e522be00981cd004222bc5ce80e717620942457c013004a055460e8bbf115e0c4c0988fd0983b07346118555039e074c543889323de0e2c41a91e317cf55cc38a43ad931e238449d83ad276e27042aa8c8d110202ac45a43ad938618c44dc4251875a094c12890d4875b3d5c1278f5a85af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196e08d877c855f05fc0bd909b09463efa0fed09b0942062e37090b48313123c22f4037806e420432d8efd031241c439890a5211e1a0c1578f8908c242c413b818b021a21547a8418b831241c432d8efd006e42041578f8908c242c48478731214a011c210807303aa07f43f9818b082a426a157c65b1dfa00dc840818920e21cc4852908f0d06108413a90bb10aa1e1c7a8879723ee0a6c12790aa8313423c1578f89006e420448182af1f12196c77e80372102177433d8959038e3d44020810d245e4294213818892b319ec1578f89006e420432d8efd07e6102c20490a5213617a49598fe900ce1cbc123824d260e3d42490c4612101240e23090b0855f196c77e89031ea201040318275006e4204039908f1a1242942f48427124225641f387770ef61d543cb80f7053602fc33786812156098c2dc944b12220abc0144959806e420432d8efd084e17a4127895b2155248601b90810cb63bf421380730bd2423c03180f321623abc33d84410e5e091c12790ab0b72193434890b8920716dc12680c105ae112c847465b924241c44078959214a248483885b700ba423c481865b18a642c4224824726f242aa4acc92120e216dc018841312b1248602e8037210225848528921262a42ec858896388c23e22490c0310f0a47a491e892128f6326c1f98f5123ee42aa4b0c03100ba00dc840841f12c2258c7c4827528ce1d243a3923d23d2326c10190ab0af647dca0e8f5092c700dc8408461120642c24b0c9612136105c8474961806e420420f85e90062128c9598fbf1fd204b40b787491be648f4858933d19361a2c855480f881a423a01bc80f006e3bf4200908e806f203c01b907112770fd48474037994a00da407c3d7101d00de85285ab127600dc77e803112b31b648474037927600dc847493ba14a0ffc847492180621d1c0454207a3a641c201bc037151642920ecc2071a4900de9ed8f8900da00dc7a8804102f204343bb937120e210b48fb9303215608ac2d88c9b049e417c01d81d91f7e0aec40cc4ab216900de87a90b1038e41c421693d7006e179464d9455215642d4345944a83130624407d32321011f8627084bb174906260fe8073263a02d4115905f060e06249f58fbe831701cc0ea81fd0e62108485280b7016a16ac414822f0316019c7f447bf8cf2174420c880f00b61bfe1798fe88cbb086c130904d206e4c1c4908f888c6b174433b840b0fc2202491485a90dfe3374000803320463bf410d904d105240da23cc6e120bd0f1e22486770ba2102c2d483c70c321eec3df9271103220543ee83d90cba18d423c838b0a760ff249cc6e520bd1ce6214842f20e23bf422485af0066017c39c486d86261ac4a58886c90f30e0cb0e40078066001c9f3874901191ef602294288a5b06a43a9950686870e44acb823d050a084c49c83430a5a541c1ac835b140e48d443c892f142e1ef458f8ab728c62c423dec3912b2e08f4142821312720d0c296950706b20dcc50b8b128a5b0e4491a86670722565c11e828504260d0c0668a07125e285c58e8b1f156e2c5c3168cae86870d0c1c886f112c203348869235047a0a143de8627003e1ea4acb8879125e285c2968b9b195e2b3249cc391067a0aac156875312c124be1c8823d050a084c3778381125e1d4c0d49442925f0e043778391047a541c924896090f30de443c492d86c21cca493c311056521d643a8f589187230c04e492383a62eaa12dc01f04b523ce27f89c491df152c497486f8a8221ba476c5552a4514b629688ec86a3007c1a848e9807a0f3a467c01f2901232e00f9458918b007c68d48bf803e4e92411c68b104522ce0218c9891630e34459488b8a8a222a254c42f0951227610f8ae8902f0ffc40b4355868e0d52440c01f28050b9e1c882e690fb157445f487b83fa4a4a439c1471c611896450862490db0d946f342c9803e0b22434c037292d21962dc8976859b007c166485d864e3a4a1aac35510f51aa615686a8856b120c27e8966856741b42b141d385660e044ba81d285670e0451041d383a2074c15942718d220e8ca4d426391d207440e989ab04c60dccb018627013a09c432282b3810e2272138c3732c0607440e6826504e2038c432838d0b3616344c1864884e713dc25e427183a207341b98265019a580c313827112f632bc462427186e62374b01838d1305098e4d588e903a20734131960304d247741ad838106fe03344798271133a09cc465427191e6033445d877305660e1c42e8963061a09c449d8b9d143509c60d280cd039e07344b9876b0eea21048f782b505761e94138900c90bb22ec44085430622425a159c8bb12f609ce2a1942d12e5098e4d588e90c4e21b4131833b070a09cc04382b284e707440e68265019a189c3228273039e004c00d81cd110221cc42e83630a7e1bf449388410e8a0e6c186822d016a0c44467886884e707440e687a9125a22ec5be8caf061a24ec5ce89be84c7189c04e81d103a6073444e82b310fa1ea449688bb0a8223bc0e981d10c4e027444e81cd0f5222ec1b08387130609cc49d837904c623cca51957d116921f631381d303a2027444e82b310ca260c440837f04e50ace1598865052621f244ec6ef2aa90ace0e681d10f52237445d835b06f223cc15983870526270c2a194a3127222c2159c1cd03a21ea43b988bb12f6) (ReplayFast.packedGroup 6 0x2de9b483da80a7010c03884a9213600bc83880b900a64204a0d929480a70f5c1fb84e1174900be05b8efd00a64294017935d206d00be826802f00a6429405b8efd085a075c25b8fe9006e408ca27887b20bd075e02990a5016e3bf40c5c2290313413401b9022816f00bc02990a5094602dc811944f2136417c255811b8dc642d205bc02f00a2014c85280b7285e420205bc02f0946426c202805f07ae00c405b8fe9097605dc3e740b78fe640dc01784a321360bcc82f80b7103103563f99036816f16d40188d2d05765212029c02f095642d402980918dbe426a029c4a3005f41340c4908101aa4294847868307fe035485281d7094242d42d38189210217542ff818b2046172c01781d7085602447c4806d00a63efc40488070eb607f40fc80b9016e4e9c158816d021a3fa47a8811b006a04ca0fec02f0316408c0c481fd2101075e06a90a5005e426c0c5902303ae0ebc09641d783ae42920fec21b02f240da0c4c02f03162a74811412d8dbe42d2017c0911f1203548528fbf1b26365477e802f025a07f484082190836426c24d818884333bf481b805d214a022c3a391e91cba240a0fecefd025a40dc06a90a51f7e00bc2039338825b035485281fd025a42c20fec1fd21560354852818b204602447c48fbf21de086482f8921080e17543cc92aa83fb062c81180911f12035485281fd216243bc10c905f0dc20f7685c82af903a42d20fec0d5214a04b67df802f0316408c6c985d10cf204b43a6880d211e10649a385ff2102169c46790b50432417c37284a1213504b606a90a51f7e423c20c812d011e3fa40bd82f320bd062e0488f8901aa42947df803b006e16ac81b818b1dfa0f7485585c303fa202491e875f03ba497412390b520be247484787bf216107f685283ef1dfa4294157846103f90f7677e8037206e429401d81d50cfe326c3bf923d0e9a2024157892b0d8e17447f48a5b21610abe20c908e831700dc81b90a50b56062c3bd923d102a202415790ab0cfe093c1ee83efa10216b484743dda15601dc2fb846108420fc485886190d2a18dc37a90b9278a1c82157c5ab0b86423c69283ef2101062ea3d875f23f63d42048c0d5214a024481185ab03160abc77e84212102423c40b93171a490abe0c583f30122408c01b903701aa42947df803b28ce107c3a4874d215648f440685c30ebe077412390b5123a07f685885d10cf224aa0c5c091204600dc81b80d5214a3efc01d82af04de09e485883dd215619fc64d923d1012062c20f8efc83170354852929d20be07f4840882f031507f62ea892b080607f220fc0d5214a02448118fbf0076326c3bf874d0cfe00dc81b9467025a4abc20d8fe92102330484d43dd8122408c01b903701aa42947df803b055e09e485885f104de170c8fb8f5128f61dfc3a683d5001a011c10b8efd046a04b437f42af855e42ac8fb8f5110aa0ae6341908e855f19fc0becc9b049e2ff2048c0d5214a3efc0be8001006a00bc7a88efd055e172c0298d93043601c40488c951e46420485585f1216232f491f881f07e659aa0bec5cb00a603548528d9302fa3bf415c821b00e2024479190810be20194858923f07e64e7c75887c91ea24e3464a8cbd21550ae60be8efd01aa4294157d03721761e2c3e68a9d2102205c847417d8b96014c06a90a51f7e05f40bd816f20be3fa4179903721761e2c3a690e907e60f520becd93122e40dc91f817d2102233c20e821903af24e484d417da47e0fcca4f874724e201649cf40d59f7e0ae47c4904d02fa420406a9037006e16c481140d58e623bf40178059285e16c402690231ea2093406080d501ee09bc50a822120be0abc6768779293d0356060802f0eae1d643a8923d0e9603540eb8131121505f684782b91f12019482685bd1f7e165c2f2817d07ba107c81b80371e36408a20fc5bd09010f767df82b91f1201940be85970bca3bf408b802f08024ce481b83dd0ad2417c15792ab083e27543a4857b033248f4214456984425102214cd930eb90f7615c81171dfa3efc2b4909a82fb0f5c6c983f3085a10a477e909b005e4ce40be903701121d243a3923d24e20f741ed857b09761d7603d82f31196417ca0c90228b2f0ae47f84481844650ca20fc40125210ae67df82b900ea01b403c80771fd23bf484090370fe6408c826802f023605bc02b800d0b2e426c20f905f044e5104a1885e5056242c4099875d2629107e240908e85730ae4811841f1066426a20fc2b9204616c420f90808b63014ca17441f8572408c6528efd1b26232c81b8fbf02fa00bc02e840526490ae68478fbf0fe640dc2d8841f21364d7477e88610442417c15784a11f7e417c15c8efd03aa42d41708d4913a2017c0cc881b2101107e7df87f3206e16c420f85691dfa088c02380b68ad3139c041841702fa28344ea82210345107e2738fbf0b62413401d83f3085a107c77e908102fa017c4839347174e1d2485890ab247a43bc141868b044215a482f89cf13b60a4467645b1a09a17ac0e7803b0b7a16c484d87cb07e610b420f8efd210205f402f9347174e352485890ab216a187434585a10c911f2e2d8909b209a1f2c77e8223020a555a3e5c03b0106105c0be8119011e47dc3a490ab247a326a2d8d04d08524d7477e8119009a47dca1790ab210216c412787ca8fe700dc826477d82de)) (q (ReplayFast.packedGroup 6 0x16a40ec40538fe6408c8268007214a175c017907100d23e2423080532162017433c806480d300bc8388007214a342484740538fe6408c02990ab209a001c85285d7005e41c423090b10cf24e4c40391e90cba01967a88d17211d014e3f99023008a073400390a50bae00bc83885a900a617fc4048807245247a425f8f51209a42ec97d8f891fd2043449e926d1f7e1ee484d405d800e429401790712b520434847904d1a123e22029c007214a19fc8264007800e40dc0c4805300ca017477e802f20e216fc022940f210201a484d842f00ee3efc03d8197075e02e430990b500da1794a028f8921ba42c203dc05d1dfa01a484d9417000e0c1a03bc05d1dfa01a484d9417000e513c183406980ee3efca27806880ef423c02e8efd00ca503c8408053000e40dc017907125621f1c91490f30892112c85587fd1ea101a682f806528fe046a029c02f20e2014c84d8409211d019602e8efd000e062c81b405380ca014c811800700ba3bf4a0b830680cb001c81b818900ba3bf4115802f20e216fca1b893b210101760039037005e41c4032905f00ba0fec20890812136413401b90230b7e320202ec06520be00bc8388007206e01a40448fbf011a408c113807700ba0d2c2d7807a811b01742db834a8113019482f8007206e513c0c4407ba1a642aa03bd0b100d2019482f8007206e01740299023289e3efc9cd874723d201da034c007206e06240348fe900ca417c003903700ba00bc8388033289e089c7df816f209a02343a48747245247a4a02869d216a42c494590d31ea21fb4855406980ca417c84d8007206e206c840806900a6408c2df8227209a1a7485885e521a6184c8558739211d01a684d881b2102001c9b0903680cb001c81b805d005e41c4019807b00d21e2c3a687cd1a66023484d81751fd2206c032407b805e203c8384069800e40dc0179071006601ec7c480691fd231f48264069800e40dc02e802f20e200cc03d80692102022c3a387551f12014c811881b00fa426c0448fbf069615ec3fd904c811307340039037009e047c01480bf209a09d407b407b80d24204003903708c242c403bc69d209901a60039329206d0186914806080cb4ac48404061805e081a029c0d5000f00bc838800704463bf4407802f20e2001c10e902300a601847df802f20e2001c1118efd0066088482f904d043a408c0e794670fe23e247f4893d03ae423a030c02f20e2001c1118efd0442417c10e9023211e10343c1405f80fe22fa003c06100be3bf40179071000e3efc01e8d93211e1034032905f0f06408c034807721de555c45f90b1016e012c9a381192102272c21181a280d3423c02f806520be3bf40038fbf005e41c42068783204616fc0308d931f12045c02c8a0d1396068c0cc8423118a420452f804b0cde35147a8406580be3bf41798fe900b600bc838840d00c2001c7df803d01121d249149405216a01947a8928b23a6408a032c02f27c241c2030c05f1dfa001c7df817b02de1bfc82f405f9b262204811805f00c241347c48f51211e00bc838844b018216dc12682d680c3017c7a88d931102408c038896b21de4134858908f049a00bc838867b000a420494a842728364df202fc02f20e2364c44090230b6e01c44b58391000e3efc020805f21de09f40868811263a5004059908107e610bc0ae909b1fd201a403d405f9f120104038896b0722001c847806500be420421393f905a1017e7f48061005e41c46c98881204616dc03880071f7e0f5c1fa807b213610bc14c805f017101ee25d817280bf364c4409023000e3efc2f5819d00be10bc98290b480cb010401790711b2622048118071000e3efc179905f294242041fa93ea80bf00bc83883f508dd001e00384b900be3bf425492952136334c25d405fa11e00bc8388033081a017c7f4805b00ca408ca27947f20be42d40ba85b301121d2491483cb0892112c85588031ea10196847805f1fd2016c0179071081a00cc2f5808b0e9248a429390ab106242e202fd08f0bd6073c01790711b26047c179807b0c0a417c1a8826f2046017c840881b213605fc0328f89127a41340978f5080cb00bc838840d0066016414f808d1ea21d1c0248755270200a202fcd9300f60d44811802f20e2423c206803300be022c029d3e70e91001e0179071000e25ac50a807121023bf41fd8064800f00bc8388007289e408c2db803f05e63fa40298efd113a0fcc213908100d24d2c1ed4053a11e00bc8388007289e408c2db82f31fd2364c6ca805b081a014c7c4827d209a0bb44348c531ea2091c0618049037203ba029c02f20e2423c206808301e6014c08b8a1100ca0f8c8404053a11e03cc0179071081a020c0fc4007805e41c40298efd000e056c847840d03f3045c506415b800e014c77e9557211e02de0179071081a4db2003c0531dfa417c0e7802f20e2364c1f980b72102108c03f909b211e0d440bf902303f241340e38f51126a24f43a38fe90ec2016c003815a83f300bc83885b71dfa05fc7c48059291d02de02983f300cb3bf402f802f20e200cc9ba808a80a7073c038804312d609bc02984b7023e22cc1f98427005203f484080bf1f12019405b405380e225ac13783911b2622048118043039e00bc8388fe9060a0aac01480bf00a60fcc213908f210201a405b8f89018641340ebc1c71ea1) (q (ReplayFast.packedGroup 6 0x7e61c18c8883e70dfc96141d98f6a1f543d691e30712155429d888500b1075e69b883c83a7086c3de4009801224ba0e8c0090a59073e004893c8137002404d41cd801224420dcc0091251062e0048a0683130024438417f8012220a0bcc0090b390056004801482eb00242264173801251f20adc0090c49052600488f6825f0024471412d8012235a08dc00911a503de00488cc81e7002443e40e78012228206ac009113503060048826817f002431e40b780121982059c0091715029e0048148812300243ca408d80121e4a045c0090f19021e004875280ef00242d0406980120ec2014c0090af9009600480288043019c996401b8c4e398a009c03b0cb500264728009004a166c2c680131246006c3258723039a42b48279025049e098a00dc0871701004e4728009003601a45c0921b01220e4466c806903a60024472854f23ae0244009949b17020bbc1c181d1034e1bbc17580772ad221e425584a5039e0084ae88dd3015e19c4925884e80ef0e0c0e881a70dde475c663802529360bac0008b8107220c3404880832ad204ac046921b0a9e074c0108dd3260e035c05788f923ee22a4053868d011601dc36a8768814f073c470401391ca00248eb956902560094046921b03a619bc0e78013003608ac30580b501ae043405386910d1632c47c5904f207242cc14486ab00c61c0c2ee808b26c5029e06b860b198e475cab4812b0706153c0e98025039e21e491586ab094a1a3c144808b12fa22644c8896513320c4c27a91068123475cab4812b004a02341c18b810a9e074c37781a7039e07440e6822d04620bac177860b0722024443c922b0d56129425584990e321a3c47c808b08be13840ac80a70fbe269a048d5690706153c0e986ef034e00843488dd3196245fc08b80d7093223e422f904f213a13843ef88c0811701dc045893f12e20d7c18a88d48117073c04890e280ef073c449888d051e438a034c009198e16342cf86c3123209442cd858d039a412c8108263049e091c75f402581ce248c073824704c60dccb018d6b209e09c453f400991ca073c0e6800901ce0dcc12381d32c06098c6b5904f14fe0e8c117869111b9002645d88f911ca022c05b800900d20d84059839d0f5e1db40e98013004a02fc0aa8faf1502480c03b40bf8166413c0e98e8f0e022492059c6ef039a098c46180bf06fa483404380b30182324445188c9136103060e781cd061a539411740bf912a098c1b0839b19221ebc3b6807680d323e404580b700121c940e6904f204a098c126824f195e263c45a853d1c71002600485950b3e4f1403489968013004c010877303a603bc3b980bf003600240e986ef002600940e68087241a0e941be904f1e8605543828a4f15023eba05fc719016502de4728321173a215a059c1d300260734010904f204a098c12680ef1ea5024614782628117022c073808d871223e2045c8e5071223e41c294888113464c7a3407b88c6464c68f407790be26c2034c6d100cb1b2c00040618a1a497a02cc53b12d1014e0f28664807b082ca2b40398d32187434d40378d9653e427894be806707b4478402f85f60be41ac40078dae000600390a5005e41c4000840b211d000682680011dfa00bc8388033007220343a694671f1220249148037206e073c0298007214a16a484784351f321184045808f1ea242c402d87bf1fd2417c49e80608073001c85282b9000e42940179071272642c40008efd006616a42ff85d5210251e402c8962806f001c85280011dfa00bc83880331815000684780012156413401c9037006e408c00390a50bae00bc83886831a2e34247a88f8904c24c1a000c007214a00e481b85d7209a00bc83885a90cfe17fcb258809100e3e2491481792102423c86580011052240a01cd04d00a6001c852802f20e2364c03880390b9e17548408425211e426c032803d215611248ca902304363c8c2e4812c807b001c8528053007217548408425213617448588007214a1b7c1ee4039a09a001c85282b9005e41c400390a524f2001c852802f20e200e401e803f1ea23efc811821b28fe325485a90ab08f20ebc85a8053000e42946c98d95198a09fc8588069210210940484069a11e001c852802f078e41c2030c17b1f7d014e0298efd005e41c400390a5266e41344048749005e41c40298efd0066001c85285a92726519c8588f8908c201848404053805e41c400390a50b5201a4840904d00a62024030cd25211d014e017907100ee014c81b807100c24e1c7df803d000e15fc852406180c201de00390a500a640dc84d8077043e24e203bd04d2136019400390a500d21f84a04893880d3014c81b884500d2133c038807b142a01dc811804523ca1ef414c8105068600740f9407780d2014c81b807100f64e1c7df8a15108a133c82680771ea2010414c905f2826511203dc06900c3139c8268053206e001c852802f20e2086c10f902320be01dc7a8908f0d0601ec85880610fb611ec22486e121720abc855407b800e4294341802f20e217449c98635245e202c2238f890f2e1f7413c829d128e11fa03bc02f20e2071c8474069a13601a40299037043e417c00386e5214901a6826909b00ca014c81b884500e2506c05c4065800e42940179071008201147a888db20450176155848a80a741340299081211e001c852802f20e2) (ReplayFast.packedGroup 6 0x42dc83985b316fe1b24369832b214e083c113822b207240942fa8efe810319941bf854d18b213f43498cf7028a395c2e381c301ba057c04082f10d4a39ec245859e810331641bf854d028a070c06e815f09fa37e430c809b07d239ec04082f5033d1a4e27e854d0abe1c94ae9837f213a331c1d0812b09ee27444e9833113b918661bf81431bf21862332c66500f20dfc060468baa0a395a332c68b09ce199231fc947148218fc517468b86fe19c403a80c08ce3120c3b1466593f258b45024661928e27e232ec2a50615196e15286cf11f918fe358832c8c4b08f4312463d80860eb231bc76309ca139c36289468c6b117c27240e581ca078c134462586fe2a8200ec1650039057e0b1815e8c33070c2cfc0dd0b3d17fe322920a8be3020c11645d189fa0be22e4ccb110f2191439445b788be4b9216aca450c8a1c6c384834704ce52d405e82d527d9057e0af80248b6307b4a9593c08b5f078490082690e0237f22d6c71b245916aeabd894510f116a618a8311153d169e3b687af298516864318afa8b3f0394012459daad21ca427b90931961166e7478c188b2f191c31f80288b2b1554146458d872254f22c1c6672a0106d61b381b482830dfc0a0457fa3f24bbc402457d8a76159491295328af7394c3d7456f8de249222b4c1e123b914b609480248a4f1c8c97942b98572160a005c2b90015145e15c87e888c70ae440042e9871e0dcc11e82e9278501ee03d84628a1b1c8c2b745018a8633ca270c36914ad115e22b8564877f482c13283bf055a096a261c6b103bd12feab481cf243509c605f827088430e3421044bb8a9e3ab225bc5110a2a1afc74784b30c4e52ba24cc37903c20a944ab428d87120a4c8ed828c89031aac76842b3862a0aca00dc53b097a006c927447b85260e1c92a4479851e5052237c7090c8a1af435b80e702b6180434944578e1a07f2226c5650ffe1d14a61442386e20a9418b960a87bb1eb43fa8835073622bc37195b68797150c3b5883506d6292a1dcc71f0f890ede0a894b883b3076495e43b59fc6327a1a1c31727290ae6211854b07960ed415c83dd0a7a0ee41db81a50aaa432427383430eea113447988f509e65654480812b063e390442c444d87ba0ae429e83b9076e1e743fb95d91211108e1ee8555057214f41dc83b70f3a1fdc2b281a50f3e20fc1a1877512360dbc4b98fc312090f2e44483dd0aaa0ae429e83b9076e069427b90c8876b23ec1ee8555057214f41dc83b70f3a069486487af108e0d841c496270dba0e6a1d1c377025d0d0e15c83dd0a7a06941dc83b70aaa145a19bc3430ee10cd636a86fa85730e8c15c890e865f04ac1d642b9866a0cdc19784e709e613ac46888d90572120c0b28762876716ec2dc887887630fb43b14335866a246c8eb8337865e13dc4444335865e0cd427584f711560cdc4d64335866a14ec91c9579019a108a19ac32f09ee0cd21c2c84705f31c5438b86c50caa0be219ac8a5066a0e14447863307950e16ad58850866b229442885550a760ee41da83b708e2227c1f18d750f4e20d4a998384865f22f41ee832f06690e16ad5888e865f14ec2aa83b307720ed41db90c90ac60cbc3fb88370df635bc6bf8d75083a331c91f8d5f0946344416088f486973fe42b143378a7648e4abc80cd0696255219ac385121211341ee8555117a0cd448d8889085623d4189838d120a0cdc23a8a4512290cdeab4812b066d0cd622683dd0aaa0ec44cf88b7137614e419a43b1889a0f7445e845711f60e24095854f0dde069c1d888a5090610ac4c2830f0b261eb43d891e30ece589c0c186c502ae157496984e508860fb40454451834e4b4cac2844301150ec629c88890aaa0cd618a8334866f14e41d983b9076e15843fa87f70f4e1e843e8832f066e11441d882c688af55a445e444d917a0514ab4891a888f1b3c03b442d875a153c74b88788857054447783ac885354cc14791f0884f05740b0817886970ecc1db834a88470ecc1db88eb0696241219ac3b9076e158c19a87f5065e1e9a1c2c38507b9107e29d894324310cd61dc83b705660cd48644385920a14e41c244038d560fbe365841e87bb0e8c487438587ba0cd41c243a3a78a0e8c1f78403071a24cc210c31d21d9100e1d183ef08063fccaae8cc70842240427783b9076a1b2c26187e3111223d441583132ab110867718ff30766246c38e8cb523ee41ca1f7c3ef11790e8e1d188fa883f0c4c3744403a78a155c48443ef920a06949e2854112123fcc1ee84ef12010f761dc83b5076e155c36587e487b71f5c3ba8cde87970ecc1db853f0f5654ca1d1c57909ce13ec1d18908878f1c8caa043b18c4e1aac43c43af8a0226bc2bb85470e450e961e9959087470e241c2c3b9076a1b2ca7c85570fcd0d461c48363062a25421a5d5330c6620f41a1c7d308ad0bee18a802685f30f8c9b390d685af14fc316896885a302b40cd42b987c62362157c62d14950a7e18a81831ff61ba214ec6ab0dd90a1e74786bf1bad09fe152950b05c60c64a45427d9f963c4a138c23d067a0aac133920b00960092131c54d011612d2128c2a51cd109361c8956e843b01e441c421b8a8e1c3a044d5f310e901ee03d8088843304d40bc420b86be584a103c38d177a55d4104834d0d8a534414341fd87120d8cb16853b07361b7437194c12c4d)))) (q (q (ReplayFast.packedGroup 6 0x1bcc09780c187065614060827888a32d4c02e84710a722d442aa8a6f09ee0bec216c38b16690bee2b187f523c6174214ec4f7249d03e61be808d0e15017602e80f9053a29ac3ed8b40853f13dc84e429d81f2017459c8a6b0a720e242aa85650ffe1d142c98b3305f610ac55d40f9966a01762b4805d053a56e429c853d158613dc21580f9168d0a7602e83870ad20a742af87250aaa15943ff87450b261af418a81fd163e0c648b7429d80ba0e1c2b485550aca1ffc3a295f9053a15542b287ff0e8a164c2aa85650ffe1d143fc873f2c3219542af84f7062a0bec14f832f08562c8a197c6450b92120434a429f957a2adc18c9054853b0e1c2aa85650ffe1d142c995f90ff21cfc3b388870103157c5978b1d169a020427b82fb03c22b243d485c9054a0c641a3886b0d5604ac14f405d80ba14e45a9412f8cc604bc03b868d10f109e60d3854f0de61bbc234845107d610b2079c0e701e501762aa85650fee20dc2b4855f16a60e2c443925116b2195402e8b5b0e4a122c2be82a5164a450c34c869704f209dc3138fa722321bdcaab82211cb50176928865516a615542b287f70eda0a745928cdf157e27e42a781a70dde494432a84f70aca1fe43b3958508562d0c18981830f02114422183ad00ba037c012418382ae059c0c18179065d0a7627b85550aca1fe439f87f70eda157c32286950bf258345a187e306260a742e4456994de29cc29c85552c32121444386e10aca19543628a7914da1ffc3a281fd2bf229ec5348a670c8a0c642b486970d2a4efc11184368fbb0e1c3ee40598c5a01623f1cabf19e62d0a3edc3890fb51f86ad6839c8f57153c3949535196217043d547dd851e18cc02c47db86c613dc18a960e8faf09d4884442986c610a23e7c1150232040c05c47cb810e04523e4c08704d51f1ead58b248e2f1c5c32a84508f571bcc32641fb825a0eb2027c1fb009e012c1d6473987061aa62a795932586494c3c0463d808218f20e6d2dd03990ba61178233008a02d2083c1a7271d003e040800f020e53aa138c23d04e1041e04082e9001e197c08342e98102003c27186ef0cbe1574174465f813a31c4a83400f8102585c04087c7001e48721e8c2772231003e3e3848301021ce42ae8437001e13f41f192f90eae032434686630cbe0f44354400f801e02ec0f083230f5602d41f68071144e08ba3e3c739010252b4ae987c709fa120c97c86c513ea22e44e447c78e72020484c94ad0aaa158c3fb88370f791efe516956514491ef64fb956514091ee602287aa8f63493c1c589f48f57010c435927c8e731ce45098a09141e1e9e29c865a8f4319646b846f38de64dba3cfca03110e27d23cec373294d1d4636695108c470f8c87383e30aba39fc3a893d10c451e6634c869708d216e41f183eb0c251a2e0af868a8f2b181c014472d8c3a179439647938b820b8a3becfdb2016471c3be8f328f1b1adc13481f10ee51b7e1c6856e8a630dcc8ff4271842609c416983588317237c109818a85d708f41b986de820f199c298810725950ba69e1823d06e60bac17482e705da4c7c230887e8a630e3c11e83730cce4b2c43f853102120d64138c2ad042a09c23c1c0a703450b3616682648f031bbc2a592d28ef71b1432a91ae8ef316e4a114773869a04a42ec4439887210cc2de92768ed3179c9b3476389fa42123b0c67921151ce604083730e723af23aec1e320211d6e43592008eb34f64255870e8eaf01bc03994e889bf15743b184df07d61b340ad47559682559459946a98d9a00a2244c4890d511d4e13586b70c911d461f193ae8e97059c02e46a98d9a1aa204dc233013608b2136c26d09691d1e2088ce68e730c7404046dfa43e1b7c1334731a87209aa38ac5851e7d1c2638492cc8e1b031c23347098e0646dc33c91bc8e0719d433f91b88dff06a43c046f1a95609a2372c1e11bfa4802311c6230cd91b8e587888716391ade13585c504c914c629890d7005500be0b385d9005d1a2e28289668cb711d444342fd8a9623ca040c08105fa0de415289f103c20c6442982da85fb020417e814b1d690bf6040855f1e061a2c35b909d21321b8c6cb848312ce1b3c36682fd0cb602fc1e846e38d6e42744a790988d6f02046a3868b8906157c39486b70d151b862aa844c8d7b07f45a744b1966604c453544858aaa58fa04dc5bf0c1902062af86bd013613f4040848312ce1214392855d07c6136c84183f309611216322854b07021c3c35d86b50dc1026e4fc8081090a1b8c04d46e182b60fac073855d01e61b8403a80c88dc713cc4fd46e18702191433389c1241611a436fc04b257d1af687b86bc8d8f011c9ec46bd89061a2c27e86b787c6420c1f992f912ce12c617f9323207111062a58441088601dc05384b08d4b01dc387469388b25182345ca4721211996332868b07f23922345d07908263bba332d06320d2101c776442d80ee10b231fc26b04d2013c2ec461986fe0e82245cb4324322d6a1f4c16902ce00920e1c5050c1602c4a5240818102153c37781a70abe120c62c85c90386139c9698441088601dc1f5876302be0bc627b89c883e713dc4eb41c3810210ac4fc809b0a7227f204dcaf70ffe1d14a6189f68103020462c809b033f1a2c67b409b8a9a02042af87252ba60dfc1239099213a331c96383a103e618fc2cf84a50946) (q (ReplayFast.packedGroup 6 0x1741c2845380d214e42aa85b30996158a1c2c01b00d2017429c8385074656ac59843a386d215542b187f70eda2b2c53d8eab23be2d3a1c2c3850a7249fc2aa85630fee20dcab291df16450e16ad583a309ce0e2c2aa84f7055a296469383848747155429c85630fee349c29c85550ac61fdc41b956523be2af21b4c4f714f5006e00d82f10036003c034855513e6495c502415982b20da46cd8b4d11222b2200dc06900ba006c2d984e28037006c29c83a309ce15541c585650afa1fd21d1c7630037424400d82ad89e613dc538401b80ba0e3429c84f500361084876937f0716493c36286550aba16c4258401b89ea01742298069055a477c2b387f7106e14e41d195330ad20da41b9937f0716493c36286550aba561425885b100361a44398896b277d0da61b783688b630bcc1e844b1a63e28541e842ad8ace1fdc41b805d071a01a418e9425074654cc9088568841f0c14183834d05560ab4108820f096115a655c8b23112229a227ac05d00d2138e2b384cb8fee20dc8ef8754896302fc3e4445380ba114c1c692310a7217fa229c06909c50da61b48abc87a34104845827720590e8e53d8159969e36dc56540778c5a18c4598406980ba01dc38d83770dde01a4273854b24561c2c313863b0c821ad41d1809d25a6039c1f587690d3101a602e80770e3601a40ac847107a21c6c229871b0a7215541c58563249e1fdc32a876d0d2e19145938cdf15810f4654b8555071a48749188bf9191a2b8a0acc07700ba1c6c229805d00ee05641e8800f2bf6159a1e8c71b06ee152c915870b0c76190435a80290a720e2c92786550d3256148a1860312d60f420acc05d00ee1c6c0ac84538a9e32c4849940682b301740ac807685f72aec6db8b3282b31c6c1bb91b50a96498438584a51fb612c455d407780d214e403b815908e211d427b8aaa82b316cc4438b6309ea29e203bc06900ee291c29c879e80ef01a403b847108ea2d8a03bc5390aaa158c3fb87d10aba01a402e83770dde152c17d81a7199e501c083842b0de6132c09e921b087a05e406685ab07da114c22a862710f2129403b8757203241dc2e78ef302b200fc94842fb80ba16c429c85550ac61fdc3b6837714f215a45648db705f62d322d8c539110e11461bb85b1157629ac6db8b3305f70e3474786bf062e0a9416e8627013a096a0f8c0870b2e09ac13482410bb207c401441b9a5ba4f22034c05d06ee114438d82fb09ce152c241922b25f218ec0dc80690c021a6217dc45107c61574377853900ba52b417d85550ac61fdc3b687b10caa27d4af28e7f21ae4b24064937f034e14ac03a85b685f7017429c8451295a04bc2aa85630fee1db417d838b0b910bee2aa82fa8b932c8466f8aba88a311442e4847514051726228800f00ba0ddc2d881a70d51114622885c9212117fe2ff8a6b1576224490e8b328bff221c53c8ac9112248745a6445188a2172623a85c90bdb13dc53c45c988ea155429c85630fea478c59f838b0ba111462aa85390aca1fd48f1845109ce0be41c585b389ee29aa228c53900ba1bbc22885b10a9e501c2d98421161d16ce2aa85650fea478c1c587168b6314e42aa85650fee1db42b4888716420ed455d4569965e337c5644451a9ce01742288a6b157622448ef8b3288a30ddc1c5888726fe494453c8ac90d8a195444890d72b0a2d341c683170f12059c22182a5004a021c2d843a5871629aa040c54b0749017602e8451010215542b444cb80a21d62143c37d050d09e62958278839b132c0e645af8d021c0a2d5c04b0b5514ce1bc9516853301c414c44fd870217fa257c00f13fd12b611e8a1680bf319402f44478722257a197c5b311d10b369e1823d071e541c1b982cc84f31474257418986f206220c1c4190db1017602e86ef010211440c18185034e153c1c1812f271e003c9a740c187021914387405d80ba020406081f996d611dc5ae40c188a202040c183e30aba06142a783830182003c0fc921b0e1a374a060c4510102060c060812f030b218c56140c18102157c0c286ef04f2069c24184fd01824e3c97c85ed08ba188a14ec659053909e62af8483056a13f42a592f90e52365c07886f3088e12b20c2c00f0e5256f4827418394e6020602e847108a214cc040818309ee0614b168b64830b0e2418a84f70a72157c4318ac10aaa0a7457b82b30caa1fe41af873f065e2c9a0c1c53304f211441c485330a72060c007855505660d7c4f941838a66114418a84f707c614e42ae88630aaa0a7457b82b30caa1fe41af8e7f21ae56143b380ff0a5618dc0ab8167030606140128ab90106038408c408188a20174299808108ea13dcb168b788103114402e84750b2614cc29c84f70aaa2bdc15987f90ffe0d7c1ae87670e7e1d140404593870e2cfa299c05d08e229c422885330712155453d83632c5a0f74273857da3c60be2299c05d08ea14e453c89c908a215f42998a6a8afb15541c483e30aba139c17c8483109a136c3a286cd0d9e517c0488e8f14d914ce2aa83890dde0f8c2ae924f0ac6251c32a87ff0d8a39fc86b958525921d1429585330c6a517cafc816714da299c5348087063216bc9a244818a7612022b4ca73167256e45b683870901122e1af82b289030d8c159c4f705650a7e45c8b3484e70db4319827284f3157c39284fd053d04be1c1854f034e) (ReplayFast.packedGroup 6 0xcd45e7926117b50cd632294ad0b35008e29c801b004607f42aa853909ee158c3fa87f723c61db466f82e9217a2c82174ccdf1655008e29c801b004607f65628abb09e200a6365937e8047006c2aa853900461fd43fb91e30eda20dc67981fd217a2cd45a080290ea907f65aa8b73169200a618b8e5e8037006c0148a7283f71eb41e5932e83e70d8c1c485552c5a07f41ee87af23c620dc19a9626803710c400d800f05d2069c014873909ee58b4528401b85d207cc00d855f091607ec00d848b03d60ba2245c431005215541c4848116d910c60f9802916a507aeab4921b01b207aa1d1ccf3182d0ba60f98029030b06145a9405f820a199c23493b900be0a220f9c02914e607cc01489fc83e7006c0f98029020a0e8c27b84310ace045c17481f88863157c0f9801b071e0e8c91887212ad204ac27b90ed061a04143fc8767030e020c08b43a3805215548ef817483e700a45398637074610c40f9801a8863006c218851288af2b0c6798b4683e74f34aea802903e50e8e007801b06ea199c1d1443180521c6c21895d503e507d635581f48863006c33395850382132a15bc631052a0ada1dfc63118710d5614a9202840f0c7410342b38aaa0e24159402980520d544e442b786be480c19982b686ab00a400d83bf06aa29e423a843114de0e242aa85390aca1ffc3a281052c5e0024534435586aa15545378539090a159436287ff0e8a530c536844714cd10c653d8a6f06c615542188a5714f110c629c835514de155422b43bf805227241df837700364adc014831d14cd0efe0148637077e193c53d8a7908ea18b42af872123810efe00d855f29950d56238851714e10ba604b81c0855b025c08b41eb8116198c0808cb110f21a3435441e7965e18cc5bc408d8e024232014c3bf0bda1fdc41b876d0fea478c156800f0a72006c2aa95e5091644841c789f1063a0824103875102ce00a406a863d045a07ac0f3804e805308245848a1700524efc3678209142e0a24a37835526f205a426884d90b8610c4174402990f219a4046802907661aca1dfc2ad077e0ab400785390dc2122e4fc855513e60e2424546e180361fdc41b82ad279a003c89046d987224aa235ec9df01a627ca1dfc5550a720bc42b142b588ea159a156c2b5077e0ab427b85390c6e2d6423a86b78aaa1582320c391034e0dfc11e80e324161adc2b780bf016e39ca1dfc3bf056b0ad4156801b0abe190409781fa8c8314e42e485550712122c2408b308b930e440d3837f047a038c3d4920b04e2096c07e81010556316401243bf8fee0ad415683bf0cde20dc00d855f0b9207ec5ad45c9aa661f1a1dfc2ad003617245ac414f829e04f413fc0fd02020092138c391034e0dfc11e80e3077e48d20fdc1a7020a00243d540f98a9e54d45cb80f88293007c138412d8dde069c1c18391054a0d6412193330a9e08541098149011a07ec096864104fd1aa61c882892b1e084c045466381161aec35a8101042602dc14446358eda2d6c55f8e6b0fc50ad615a8637055a17b43fb876d2bb60c5431a45ed8aaa14e42f642b580360ab42af8f030c6e1ca46cb8281056a18ee11e89128bdb327c2f685628c6f172400d463589ee155429c85630fee1ffc3b687452bb60e241cd885b0c030d7c55c45ff96b6495c59245c9820a199c08b81150bfe561cac284e3808202e21c2c10528c90ad6195846d20c10ab6271860100360e3c29c81c1042605a40808289050a19541a6830b0d8a0ad415685c908ea0e122e4c5390b922d8a311d23129ce1c82139c23d04e5180600d838f09c643b40828667277a39fc08b8289113a501a2ffc1051cfd07061ba81c1258e05e22e4c471070916ce07182cc89eb0dd40e092c702f2084c080923289c713d400d84e30b662b242dbc4f708ea14e42aa85610fea478c0828ab704120c7450b82890ef64efa2d9c5550a7216cc27b85630fea1fdc8f1876d19be15f45868209088e1b1438886550a5116ce1a185b1191a2d3a2d8c105001116669e68aca8afb33cc66f8b228ad319146dd4517820a199c73f4513820a199cac3879889eb1bd400d855f09c61c84a7594bd06e21bd432790ad0c5a18cc1e693ef15c1138e00d84cb88560e3c258c1050cce563c229c115022e0104077442b871e08f4a6b4423a96248621d1c54d1b9e48846e943858aaa34d4388436d8c622c2a1b4c0e70d2d0ade66f80d325c10a76050823084e70dd407187a929e6590202ec0950461006e00d805d13f907d6ab281f5168d07ce0f98a5113d615546469261146507ce0f989eb0aaa4fbc2b18423146509563e6851680bb006c02e8b3880d31b04259405d80ba01a400d855504e614dc289853d16d656e45398ac309ee229c2158377199e4b0c423884910962d1c59480cd0f1e1cfc3ea831304720d9414885992a7258dc12a867d056d09ce1c5806900362dac14e8a7280d301a402e801b0aaa2db4539871b071a48749188175968e3234561406980ba006c539853b0aaa13dc2b187f7106e55948ef8b468037006c1c2806902ea28b413989ce82eb006c1c28069071628142aa836d2a6618cc41a84bd23c6139c17c90988037006c229805c803701741c2801b08e201a41c5853909620e8c5b28369249e1954ac281751cfd12c62aa836d2a6618cc41a84bd23c6139c17c82ac870b0e1400789f2870b))) (q (ReplayFast.packedGroup 6 0x11cc2fe9087059a17ac2f485cf0bce1794816907500020f4403582030f161b2c46342cd87021834a25864704350b161c0864700a5096e3808daf0b2d076653b8a7303b229ec12d82b314b2355453442b38842299a12dc9c914e629e4a7b8a7b04b62964157883523c629ac7f793c514e9096e316809d29ee0dcc1c7823d27860c3452c836f055e32bc41d80cd0f46487c166826514da075412d86b105890ab6378834d0f250a7e14783871341081e62c808b29fe00920fac7232159076653c8a7b139229bc53983890a7e18b4b0a8969052629ac534863b14cd06161568cf282eb0ba46794159830a05d40ac81d90abe16720acc1f5030a07640ba80230036157c39480f102b214f41768af082b30a7c0ac922705d507d60c28023003616846184185830a008c2108b16830b05d401182df16d6061414f87f50fee478c3b688a708ae0d0c59c41d9ab72008c0ba82e705be13b414f8b6b16da1fdc41b81f516a60e240ec95770cea493a0fac023053e1fdc41b84ed03e905d60ba82b3040e006c0118b6709da14dc1968b5303fa2a9c5a3432d87061c6c860870a8567081c29d802316d9081e0ba832d0666081c1968175066a0ccc011801b05660d7cb068bea866b0ccc011801b02b3081c0ac8c1e866707f4011801b0706153c19984ed053e2d4c5a387f90e361cfc201870a86670e0c2d68c30865b0ccc663817483eb2db436581f506590cce0118b470046006c199841f16d90cce2aa8c49183e0bee27b834a85db2a9c57542eb87462bc2174c13106264c9a0c2c53d158505d61738555004605d4930818485cf0b7c011818500461554aea817506e22b0c73a82a5053e1fdc2af872506e20c5c62b8b6c85bf006c0118b66855b04c4993429f8aa6264a143c31921e1095e59f82951641062e23a818b076907f615281511b664cac18c8286831718c4a62412d862628ba01ec2430db1008e0118539040e00f207cc34d067e0b7a01ec18b007a008c00d81fd025a0ab401e8023003613dc152837b07120b9c1748391034e4ccc1c9855f04ae1ca407c412d8a720a7c0fe82eb09ee0e2429c8947249e1b1432a825705da04b41c88289097e1972176cbc306be0aca12bc53915ee1fdc41b89470d8a095c2238b832a662ed212bc25717850baeafc8b2a85d32f0cb178c0e85cf14e4afc865b17e507f617384f70a72251c57b86c50fee1db40fe844715a2337c5c142e78a720a7cafc886315b9062e0c5803d004614e400d820713fe539cb06853909ee0e2457b924f0fea19548f182e905ce54044318ae485d3229c4318b0485cf218c56842ad8aaa14e43da87d515ee327c558418b8046006c0c58539040d062e0c589fe853f1ed43ea886683170e242aa8863090256ac583403d804614e400d803d040e062c4ff853910c60acc576835f29ce2f3a01ec0230a72006c01e820789da1b2c4a3403d8712155401e818b8a7205661ae82b2807b12046134023804627e40118159003614e44ff84ed053e062c2aa8563055a1fd48f18a0308ea1e7c3f7865513e2081c104803d077a0a2496f92d107590ab638d90ea83171bbc25d95932ad20dd42aa8539140611d42b087f523c6229c4fa838d047a062c37f80d4853f006c4ff85390aaa13b42b187f7106e44844ff84ed13fe14e42aa85630fee20dc3fa91e3071a43b48ef86cb0fde42f400086550f7e0bd443f415980460562138c01b13fd07f65e18cdf15c905662aa8539003627fc27685630fee1db4af2801b13fe05641b9853909da07f43778a0308ea221c22893c3047a197c36f82e705da0bac43f866b0b2d07f629c855f140611d444394cb13e9056627685390aaa158c3fb8837071a477c52287bc804707f40ac80230036155429c855f16b211d45aa84ed0ac21fd48f188a7166a041413885ff020a09c43948cb12a6a1704589864d048a244a12bd533182107f60ac802306ea155400d855f03fa0a7c64f87f50fee1fe48f1878f0e7e108415694bd23be1c8490d80cd16322c34318825716210ab621084750a721b8a12bc3650d9653e43f783130dd60ccc33c8256853f108458e41fd871a188a0acc01b0aaa008c29c829f09da056455f8b590ac60ed423a88870fee2c9459a8105001218d20acc53909da158c3fb876d055a11d4443815903fa04148ef80090afa16da156cac919e6477c5a6429f8aaa0a7c29c8b71158a11d444383b5167616c4595429f89ee155429c85630fee20dc5b88ac5055e2dca0fed1df05f5056627685390ac21fdc41b91df02b107ae08180970225008e01181fd09ea1554320853909ee158c3fb8837164a54cc0f58b5a83fb14e400d81fd0aaa13dc2b187f523c62d5485e8b3483fb008c00d81fd0a72155427685630fee20dc3fa91e3071a477c52290bd0ea907f62aa95ab03fa14e42b187df0382040c15641fd9daa1fdc41b91df16e654ccab28bce8047008c00d81fd157e155429c842b158a13b42b18ab90fee20dca99859883fb008c29c855503fa13dc2b187f70eda33cc3b6855f1e0614e45a195db072208f40c485690c6907f60fe89870fee1db466f8539085615f41528371062e487462b871b166107f600d85550a7210ac27b85630fee1db417440238a72006c0fe80230036155429c84f70ac61fdc3b68cdf0aaa13dc2b187f523c6323419a86cb217a0a7c9308b32866b) (q (ReplayFast.packedGroup 6 0x2acc14c84eb26fd0b1e29c82c3abb21fd48f188ec857305644e342a180824baa12dc53b03e508ee29e892c842313fc3c141d5aaf2051420141b389fe32a20c8c09f032214b20c2c721156905a62a1961482c34224200907a82ab01f40b54141a112427c205906a825f028c04b802480bf1cf4180402f805e477c02f40098dde0024140810103a1042e5cf83a3176d017e02f80f1005d017e394802f2c1a04ba02dc6d3000100be01785b1025d00be0978141071a00bc38d9486805f2d2c02f831316d204bc0a094e7158e0e3402f83810a8233cc3b591e316ea2cf4486838b0cb21fbc3898b6f0d8a1b2455a805b005e0c7458d402f8542152c5ba8b3d0cb2017c098816d025e0e0437781550de60c14181815702d2059c932802f163606140438fcf00a20844273825b0c7d016e2a08cf30ed608ec3b787a30ece1dc43a0813106ce0b0c16381610daa0ae43138185030e1d3c085805b2c8505560d481d11a4200340aa4181820a03dc144416182620d9c0d282c3036607543b593f104cd056e2f4846882832d5c0c08b4b0712017c5b4842b158d017e0978141070201ac16a812f028219140b089c109fa012c02f40c18c8a152c1e580c10d76056a1e5c54b0d6a03020adc15b01ce579a0b0c16116ad0506097838102823dd40354355815a04620b0c393028204bc5b4816107950606a73812f825e0d54930818086ab0d545ab443f833202ac9b5435586aa3a7c097435580d60d5418a843e86ab07f409741478cce14a2097c12f03ee0d5460d812f02da051c6104355825e07dc2288355180604bc1c8818123ae12c2228c12f02da051c5b4435588a20d545ab4139855604e49e5435586aa2da2228c12f23ae2b1a097c1811daa04bc58d4447851e2e3a21fc389165a2b1c6488b68825f06041c286af025e2d5c0358389087e2f145738c91181110fe1c4843f17a22bbc1478e26887f530c3d7876d087e2b7c098899b17d910fe56389a316d104be5ab818116962a9c0978b6e830306045ba439f820a09660578116846f040c0e04181830207dc0b6814083032cb40c08259073e4fcc58d4181846e2b1c53b8b4b06260e7c12c813106ca2da43188cdf01a604143b8876f0f221d9c0c08b1a846f08dc1cf4259967a0e7c5b48c9d158e08de2108b1a83030c74489820928de08dc0ab8259030207542f8439f96ae10fc1cf8c4a887f0e7c5f6829512a510e61888b98873f2cb45ba839302820c5414a8631056e0e7c3d9874125362b1c14a83930e520504a9a8cb10b82193430e861f16c22a8c86b8b6e88634d94185404f8706153ca9d804e885715045ca43cbac1a2d2a1d0c099047e04da121c0ad1c7d05860a08147163601ac0558321167a0c44035824316de1b2c85e854b1092030439f86ab0dd21b9c27384ef0bf2068c0b08b60872f1b14a0d424382ca13fc0d04161895610ea0a3c06b0282051c1cb83a1165a0e24648830d07222d2c58d837d054a02ac1049275088e567c5de885d1aa208b43018161004a1b4416982430add0e865968397062210aa1cbcac70a9e0e0c1d0921b0432024c0808116828f051c03583cb17f60df4152831b2ad60e5c5c7442b871232421e5c389178a0c448eb8c9115cd051e0a389a316590e5eabe945301fe577a1aacb2d070e0a3c1888396828f01ac0a38ac72ad62d2a0a3cac70562153c1c183a1243616ac10c8099163505065b48b5706aa1c9c035814116ea0f2c0a38b1a8797193c5fa9151052a2cb20a0cb7506aa1c9c5bb862d167a0a4c1e5840f22a104d6071837f037604d40a085fb021e0d2c212c1030049100e213819886ab2d5c1aa8b1a87bb04148be435580d60f740a38b750712475c1aa43dd8e52413c5ba829316790d565968355158d0f2e32c829322a9051e1049275095a0c840a343c9812600920a3c10101fa27340124137826e051c01243af83c20c9c3ad43a385262e3a1a5c23f2a1908ee21f86570c5608ec30d41cb826e00920e4c1c903961e9219ac5470e3a15d2199c3e3259226ba196c3c929f10bb604393c702310bae31995331b3e20f2085c4730bfa1a1203fc1032b0501ae0358a77021601fa174c21d08d50a7e18e93b685331b2c55940d7847a0e44a6b407f94e601fc537409186de252a03fc9c914ee01ac03f8a6729b229ec1b1853f0712035c9098091019a0b9c6578b7d0eea189c18688410df61aac4f68a6c8123536453d80d70712484c14c830d012229b214cc38924260f943138eb914d9035ea7b8a5881230a941bc81e112621b9203fca7700d6035c4e48a7314de29a403f829900fe151c14f838914b2337c648876b061a0c448f18a6714da53e41c88209088e0df453a87510d9e0244915429f8e320a6653d8d5514b104ee1bd8d53027605e4961407f8a92199c082925f05120454234811700fe037c2fb842505324acca3780b881af29dc06b829f154a2a3454c8389051e49143d691e329f24f14556429f81ae29ac534829f14dd035e53b806b14e629ec06b8a6f14d229644d18a6a853f14fc14f42e39d065482035c06b14ed076615282e280d70764aa4806b14f229bc53982e9052a29a2174c38914d218c4b1787ad0f66478c3a094f9253629d41d78a7085cf1504b0242df8872435a035ca7914e607647f9806a859b19ec85042cb85964fb2101c3810c8e16ec387406b94e2) (ReplayFast.packedGroup 6 0x2aec55e82fd15890ad601e8b39168e2ca417e8b668227005c01e83c904e20a9c08989a316462c9c2aa84710899044e21f8b21166e15542388112854f0f245608ab9157611c4052960884e30f2459c8b5d165202942aa82a6849313cc2a84245848a2af2089c5650fee1ffc3a28112848b2c8c5a38d55169d044e3b6960523aa06941244017822645f40a3866708a611a400b84430bee3aba0e6c0fb039a4f420c5c5230a5e046a089c113157e2c9429e8b5307b6062a11dc7a1166907e661e8d551889044e0fc811304ae08ec5978343159108ee01e82b506ba0f24273823b16522c8423a847b0aa60b8211dc27115860c0455d411382262cbc5648b6b1aaa2de42a58b1d0156082450b959f16120a2419f824526f21a92089c1f9079208ec1388b2909ce044c170c3c31655044e2a984e9193e2c9c3fb80ad0eda581c0894271856e139c2758b67012213cc5ae423b807a0ad42738ac305c2327c2a98ac509e6024456041f98476095c13881f9165e0d0e2c9920316d507e601e82b506ba07e45948b2108ea0e1c3f041f984e20e5415b81f884770f24138823b165e0d0c5b543c98a7a14e4561423b84e208ec1c4924f147e216c32a86c5061a0934586423b84e20adc11d41f98f6a1f54557856716ce07e41d5c4ff012109c601e82710569062e5928b5916a6034c0c542b5969a2c8c5a382b7157909c65648ac305c20ad212bc27104ad0e56afc8b39056e2cfa170cab9052a0b821bec35d0aaa0e24493437b890613fc220878084930d941c49623049224da1a2c9e5154e279a192d169049e447a182cfd9049e3f1a17ec28f13290b861889620841b2de45ad8631052a45420a6c60d0b22083207cd273281502963fb87ff0eda1d14afc95dc807b03e4158803d014a57540118029060903e65298158807b05640a68a53007a029417e403d82b200f40f480f9014a2c7c6aa8b1681f302940a6853d05c9029674f8158807b05340ac814b05c203e4052803d05fb57540f98aca814b03e40ac82e1064e05341c9855f0a7a02944ff872520c2413c1ca83a285cb07cc59840a582b20b840d68327029613fc6fc819d23da01bc052848d004905360ac920f14a62c9455f814d07910a9e2798562829b05649078a53157e14f42af82fd16aa13ac192814c851702acace41e9864e0a94104927521ca566401280fd1b0905369078e9a807b0dec193803d003e3fd207cc6bf02b2052c170832705ca301470280f9068a0aa415381e901ee0354145403d864e0dec1529275007a43940a6802482870c6c0a1432582b20c942aa85630fee1db466f8b528687337c3b687f712dd08ee5b5829504750c961be8325075508ee2aa823a85c3056417084bf0dde0df4152831b06850f261e48b5a891b03b424644bf998e28144ef89f31aaa27f21a1c34326d508ee1c4823a879335545a942e182b20c6c17043ab8e360eaa1a1c2a521ca00f409b42e182b247b49ca81591d3e0b8201ec1ab00790b860ac82a50722157c3928eff029613fc28582e1033252a4839908307f62c52170c4a105c105660ac82b1079212ec2af800906861c941a18f031b7d12ee15883c902b2157c1a18f030cbe0a0225bc0011fca130483a415982b213ac16f4159998e0562237c475052a588a16fc01b05bd05660ac846f0aaa158c0ac87f70eda12c65398a5919be29a2237c53d0a722982170ccb909460b82106c20d030110de02295c882f73f040bd8efe8793477c21f802302b20f241c383a30a7a331c52c43c982b229ba180cab915920e2c1804023a3be008a1d7c09f07910a660e781a080470ebc02c843f086e11bc0118539053207cc5b94299aad62b144d1960d1655008e29c80230962298c4d18a8f2c1a0a62258c9ff03fa2acc3ee8e6f151d11be1d78b54886f0ebc5b34433886e11ba1e1c4f301222c9a1d7c43f075e0f0c25895b903e50f0e25895b90036281427f83c309e602445b243c3870e0e5c51f43af96a6006c25889f909fe157c048872516a213cc23891b484771ccc11d860085bf056453a410782da0562048c4830aba0f8c056843307a61a2c22180ff08cd016621f8cc701222b145b88b5506c20a4c1c389bd0256041c5b9805916cd041e1c38293073a1ed43ea87af0fa2041c2738b6708ea12dc64f4107870e0a4c1ce87b50faa159c23a8b66812310fc0838cc709620f0c0488ac916f214f40f94091870e157c3958293097e139c25d84f3090656e41b0839d0f5e1db4b0280cd137a04ac00d84cb2c2a01640488b2916ba14741d783e3015a0b7a265cb6d08ea424225fc293070e157c395801b09760d841ce87b50faa159c23a81f90a0a427225dcac300b22b2a1e1cb59157e2d6c1b7801b0976139c2798b51015a2d4c23a862d14ae14541e18d3c89772d6429e87a089630bf400d448b86c21652138c27105260a3c597427196b20a44592410784e227fc0078a190abe0bf473340eb81d6031c083443f860a2cca0a1c2a506f6050caa88427087d0c168ef83050a7607cc59a4305860a51d42458b3509572cec1c483a30a722ce2245c30505fa2d02182c30502b20e946638a5d0a7a0e8c00d8a9a8903056453544578a720e8a228c5912821100e2758c2e86030a4418043fd8a7a0e8e36583fc860b056454a402989d600a2180c5550cb218c434342d58142046214cc01b03e6))))) (q (q (q (ReplayFast.packedGroup 6 0x107c257419f93a2107c4ee419d897627420c8c5eb060d05360af95630049035e3338147020a415a060caa7157d0166004810714e6006c53a855301ae29e464f87f70eda056453684e114f603040a685b100b212c206bc009020e0564536801b14ea035c06093cd029b00240838a730a72006c53a83a50745035e20f8a7a81830024083815914da29bc00d8aa714e9016600482b2804701bc08b401d833a068404980a6801300241ee80172c2e008c13c801d087e035c02c838b0181035e5a6848b1685007600e83890859007613c802306ce0024060801d0aaa035c14687a716a5035e1d58b7081830ff413c4023802e585c01182790a7a053421f80d7018207cc5a7414d8046002413c83ab0a7a053459a802916a905361b3853d0712484c1388b728047005ca568017001202b413c853d0046035c1c4843307460eac5a440d7887e2d0c060c38b0491008e00482790a7a008c59a838b07560e8c5aa4023802e09e4158853d06220e2484b80cd0c8a09a40f58381015a0f2c0608139270a4e640f8401d87562cea004c0172c2e002400e801704f214f42d881b4803b035c004819116c5002613585550046035c13c853d09e6002423b85fd0ac21fd43fb87ff23c620dc3a2814d058e14f400e8016829b035c2af8729002e429c30a82c50299002627982790a7a00245ac81f316f1002613c853d0aaa005c2b187ff0e8a2d64a6180091699008e13580d704f214f427985550ac61ffc3a287f523c6067ca6188ed00460a9a0cfc23b16b1035e00b80d7002e585c107819f04f214f40dacb5103e62d920cfc20f04f2005c322838117fe14f41d1819f002e2d445a28b5d16be0c440da8b7d12ba139c0b28483019a04ac1d8878d09bd083e00b80d7041e09aeb0b8016841f09ac2af820f0e4a09e4279843f0a7a15541c58d710ac60e8c32a87f7033e1a5c41b862714962d3a135c20f04f213cc165862706ce14f42aa84bd0ac61ffc3a28298841f0b8400b8645070213cc21f82790a7a0e2c1d1819f04f214f42aa85630fee1db49bf86c507160e8c00b8b4716862d24173885b02ca03341868b1104d60d1c10742e1802e1914165c27909e606d629e80170aaa158c3fa87f70ffe478c3b68745036a530c0668269247e2cd45a990bd077613fc5aa401d803a2d6c7358b42803b23b424281f316e61b1400e8b4e858f09e49038299a9862d6a13cc017026a005c55b807f2afa04e4043418986360622139c145084909261d1819e848b0e44ab641d5869a0b2a0dfc5b304e5050e56b8142833f0ac4011414581b60d2a00bc14513e6005c0cf8145002e55740df8b27007a2c8c55c8b31165211c42aa82488367185483c40898112405a0a2c1450a16075400b803d03660ca430580b1046a328c21d41b393e2005c0a2819f815a142c8be8119063e067a0a2c1bf002e557401e8145168a2b045b286b1083e38ac5af812b063e06ca0a2c0172aba06fc01e814509e6005caae81bf2baa00f42aa85630fee1db441b8cdf05c209120a2cabd15960d9427981451585075600b855f03aa0ca410641d5963a075400b83290abe08361c686a683ab005caae8ab70aaa0ed458b41bf83ee005a040c081256d068e14c81a2833f02b414c8e4083232d743d38b3681030cfc04041458c6612f2040c1052975005e0408b25002e02044fc40178102005c0cf8145037a037c0c8820d0805067e00b8145037a037c0df81918322067a0dfc081002e475c5a98c35028a06f40df85630fee20dca99813902f2024c0ea83211741096e2e086c2841b02b40a281bd0a16109c0cd41bf8aa62d52075c633077d024605581d4810306fc594853905ca06fc59480910a72005c377820d13fe096c2798145164e0eb404080ea84b700f41be8b22841b00f45538b22812306fc5948539007a2c8c1068b2b01222cc412d8331164e04ac0568505241106460a28cf7032206f41e980d902bd096e0df803d16462cc4ab2883f0faa2ca429c847109e61ada106c1bf165214e401e8b23002e13ac8eb8b310d9625020dfc2c704b60b1c1068017007a27dc1c186ef034e530c3d691e30aba15540a284ff1cae33dc24a838905f209e20c8c14509fe120c0df81bd033a066c19e80d901260642168c1792af10b1e1068017028a13fc67b81bd009a03640cf815f05a109c62a98270841b08344ff82c713f9083600b814523ae06fc0de833b067e0832138c4eb124d0836066803d2b7209c410682ea84e356e4138420dab72157c392803d0c9e42b4106863306010bae5b3846f16e109c617e834316ce0bac138434386020e241964301968e1b2c275894085fb2dcc5a78995051e535c5a04271a9ae2cea106c20d16d9096e12d8a04814b10347934091a3ae005e04889f9002e041404880a48227142c0d040918226024400b810505fa09c4a6187ad154e478c59583972c4d09c60488017020a0bf41c4945f0f5a1ebc8f1876d19be09c42aa8aa70ba22d9a17ec03d16462d1c4d1843e85c348645b6413982ba04e2153cb4d114e10fa048c9df15860f2401e8abd002e0df42738105154e0a9c0488ac4856b02acacf4017802e27e400b8113807a27dc2d395e4802f044c00b80a58aaa2c9459a83c916a602942b2856308e2139c5a880912b5d044e00b81130a16024401e82b505c212ac4d18b23154e2caa170c03d1572) (q (ReplayFast.packedGroup 6 0x40148b381711fad0b2e56d862f160101de03b8b290c5e2db20f3c1e716d50926570836d15fd08ee4db8cb50596097431882e08397344c630816f1a81026612481e10476356c06d8099039507ce0cc82a703e607a40ac4199833201aa151c73b054507ce188819e83330c540144163805e1caa0afc1c703b60a54074415d8b7a170c34d403386f20d64473803301c20d0a09ad61702be04d40f981630696051408b81190206021c09b815d03310d36395834c84234f449fa80fa82c7051409c83ae82bf0d2c0a2801d069605140b1815f013e08421a5d61706950d9e78e8f2b07ea3c921b2c40d07f6443a1a5c13506960c6c0f9435d847a26321adc5af0e1219ec34191cc855f02a415c82a9055e0aca05ac0b50c5a03021abc7250d350d2e0b2834a869b185418090a686970d2c0a284ff03360d341f680a6869b13fc338434b828a02b404980ab075e4d343a5401d89fe00721a1c33d217d0cc61c4895080130024704410b8012042a193c009088d00be004802e80d70024035430180120d5a17ec00917e90bee00489e285f3002453b42f180122a42175c00917890b9e0048b3c85cb002460a42e18012295216fc00918990b2e0048a4c858f002423f42c580122dba161c009188d0af60048b608573002456342b380122da2154c00916e90a9e0048a008533002461b4297801230ca143c00917a109e60048c2084df0024614425d8012287a119c00917ed08be0048b2c844b00245ee420780122a120f2c0091731076e0048b84838f00245cf418380122ee20bfc00915e505ee0048afc82d70024577410980122b4a07bc009175d03a60048bb681ab002423e40c18012302205ac009182502c60048c02815300245bb40758012310a016c0091875009e0048be4801f009c1f9800f2a02160c104824704de01d4016822b044a02bc13493b10b8602a40588f49202e4104816947b0bae31b2058c3f301623d0c81e900f08961a8a058c683140502a680d9045210e3d340e39068805b01d41049501001e160c14c837301d2097c1138723214e3bfc8488f53209e40e485685a5005a060a03ac027041201d40f180a9045901d6104800f2a02160c14c833d25c6009c1bf8373047a480425680b104f209a4391822900ea002403592f102f64182058c39104120cf418192e306fe0dcc11e9201046608bc05880af04be079497892e90e464184853904f216e42b47e0867f057a28d2013c00f0b06540414c8027095a54042308209047a042448980d524ea02d4060823104be48fc03d86651485009e256950108c2003c2c1829906e608240f18269276216e4391802681d30a9c13440c1aa0217943bc860c80eb49d406a4027a14e424484183ff204a429c7a9904f2072076c848400f895a030c00781a706fe009c15480530181009e1c8800f06fe08f40d3856f247212b4a808209004e108439180e900ea05ac155846101ee0d6402985c31d3a3a047308df507ea4c8a074c20907220a1c007842101c6009c4ff89f9154e27da05bc72329721c82013c00f0c4a12b406183e9004e02dc6348206816f003c1c8837f047a069c2b7950103ca03da013c00f06fe0e4411e81a70ade540413c805301ed003e2568105001212b405b837306f2097410481af046208b42c1800f064201ac18685f906b6033414b80e902fe1db43d78026852f27bc4f286b1052e2b2431689ea852f002495f804d00d606bc1ad86f910761cfc37684e709f213c44ff8ea50e4615dc57c400f801e1c8c92c41af81860434a4c417f835e28da074c389052d02de25680c32a0208f41c8817f0552099c029804b016e03a4a34827e8553189c321809d018105fea8084ad041208f408280c31352538c95f949902fe078c153d3b10b7208c214cc23d2aa6482a140c66f0e4509e62dc93b084e316fc532426b81361852124c1e106f248041d08ff4848b01cc1f8423b86f20c9ca4e887310ba180c15480be842b2114107c45b28c107ce004818516ad07c62f2824483d702b430a41b58e46546a0c2c18529be067c0048389154e2c0c9098c4e833f00245a5419d810e04620c2c0092a0600ba0acc009163505260048439173d041e1bf85d90b3e099202cc009030900f61049470805300245ab401b8c5e18b45ec401780122ad2007ca3d0013002401e81590036483c2af8f030311002602c81f1002e585c083853d0012003c1618a2e801f016401482f1001d00a600784eb0011003e02c85550052003c29e85630fee1db475589c8801f00a400782b88053006c00b88ad00520022083c01b002e22b40048345001f041c00740c1847a0e442b780b7047a0e442b79217042a052405f8266801f016400780c102b2067c0f540c1801e557400495d309d61b2c330400f80b2003c0ce86ef034e005c00d828113ed003e02c800f2aba2722007c00f13fe00a655389f88013005c00484ae80370164014801b168210fc060820f14d50306014801b168210fc0da8016803700a400d80170901006e014843f003612bc55394ad166900a60f88017095e07cc00d80290a7a5754a56960d01822af2107c53b0aaa0bea0f9c1f30716041c16f845714e507ce00d8017095e55740f995b9005107ce257838b2c1a07cc22b8b4683e700a429c8aa716a507c608389c883d7003c4ff401b940627d43d389fc801f006c0078016836b) (ReplayFast.packedGroup 6 0xf52178c02f054d0bae0a78547054d0af609a82a682c305841b342b79dda10048314263890e098a052c0a5056e3c7c200918e814b46940529182856f0fd41fd8f2e85030eb414083f507f246ea140d18f07fe46720fcc30f040d07de21a8665004d03c625a826318b90266210815880eb414c82a83ff20b1009e04c8b51004e29c403a8281158203c45b28501168a0dc4a538b1481e30af438e81f701e22d120fbc02714e201d41408ac119e615045ae407580ea2d1415e82eb0eea210415e81f916ca0a04560836f0e3e07da0fcc075243a2d1203ac2bd00ea55245b241f796c62d746cd8b6480eb1dd44208281240e2b02016d4e32a31009e8f980270e3e1c745ae802d2c2e2c9a016c247005a0adc1408ac11aaa0bc464e8023180d00b614081f91581009e1408ac1005a585c01381f71aaa01d2140c28101322d42140c28116c6534c15e428185020af2046c08d21110a066638377050252e41af832d0cde27ec5a294f72a961ac432784a521510dde1af8b6485035504140835f8132550438e8b50865b0cb4aa0871d013230b43188bd729ee28e2196c2b729ee29243168a428623413c33f90a6856f0efc316862f17c10a36284806a813302644fd41518632126204cc2b702a20d8404c8389057a2c9c5ae8311166e0a4c146839d06ee155c3d7854716be1db4a70899b00d604ac58a813107462d12188c2b7164e08f44898b14856f02640a882b716b9054615e8151062106d64c0806a82a30af456081b52ad2054427d954b0579054615e94f7072605441ee835f05c62d7a0dac1b5013219bc2b841b5857a55045604099836a0cb415e871929b2151c04c8a71164e0d7c171857316bd0cb619693c505790cb604c8b6516be0d8c1718a70813306d41f782bd278a2d741c48b6516be2c541968aa706422c9c04c8b4487df06d4a9682bc836b0af40da8c4507de2aacaa1897f009d0fbe15e854729c231045538e9f169906d615e83930dea06d41b186f5057a0e4c555872305c654fc62043dd97ae2f2c5538be287b7552401743c9867a0cec98643b98ab2262a1d3c6bd13f90c3e0e3830f03c90dde5b282d716b90bc6076864f13d23d3a171c5570d960c5417142e59aba0f5201ec39100790a660cf83db0571089614393ef05e102d605a82e483df190c0f786c1299900ce0e8803282ff0a640bf82971aaa08921b6c36f0af60e621aec06323d20f0a181c31316990a0e1bb8eca842708ac30a41d7a11641f42008ef8837f42ac1b686750ce6450207cc2352a2608b2069c589112d008e1c78023074e0cfc48981d700464edc0698b1c81d311449bd402380460bd41ae831f063a0c340eb80d3037e084c1c7963100461b140748ab9163e1ac49039547107e139c3a185770e3e140454940e984260c0c358831f01a606fc03580e916d60a0c56440e984260c0c358831d061a075c0df80230d8a1c7c2bb84e72a8e03e429f8ace81a70e3c0eb83b901d206fc109963123be0c441898acb02da0e3c1d3833d0cde4f0c327813116da2cc403b80d31f9a3d740248b1f25e22ef21dcc0e906070e3c0eb9631063a2c7a074c0e900460c0c9e182f506b90c0e10981d706060c4c188d4df00d50c0e0eb8023071e58c410981bf060619bc32786b100ee45d40828b09278a4dea181c6b1063e01ac55b8b17161a0a0e098886e837f084c1c781d72c62008c36290ed084206fc186828306061ac403b92672a9620ec273882c860710840eb838f2c622c7a141c1d708420ee458e4213a3be084c18e8b108427477c1c783a7067e244c58841d782b203a618e838f074e0cfc4894023804600bc07480a8820319540eb4081a28e19cc8a440239fe6020418f831d020a045408b84e30202008c109414f8a8e00ba074c0810dea03a40d6831d063e477c181414785fa0c42074c081063a2adc07481470e3e1bd405b81c1278a053c1098cd3022d051e040831d0f8a2ada084c045023103a604080e90f8a0c7408440e98dea03a4337872081d3020418e80e90102051c10981c10571084e10981010791051e179814681030a0c04043db81524fbc17c4303830604240f293ef040d0a0e95b833d06e60e44181828307ba0f6a1f4c3e907de2e245d943ef8c5e18e21f4cb6b170e18cc5dd43dd87220c0c10490ed0ab6045c08a84530082031c2338ec925cd0f6e95b837706e60e4419e8303041243b41e543d3872253f21e5c18303b604246aa80f682d709bc143816b1aaa09e21e4c39108610f0e2ee93a0877f30fc3188be885b70c8c16d43bb8a8a4b4a1dac6030f290eb68d691a50816460a1d2c6d3222d0ab60cc939684cb0de413482ad04c90e8e18c8d5a83af075c52543a18d7e07621cbc32b03b30de40ec42578a8e080a11fcfe7047e3bda0e5ccd7039508fe0b78fb883fb141c91f40db8b8e086a065c31b24f5022e11f80db019611143a9405d95ea2c14027806b29be0aa2027c2a914062b24a7b8393062a0e5c90d956901b22cbc1af8389006e1edc2fc8257163a08240fe808b009e01721cbc31509e22de41c485570d9655143588cc716990b8e1c482e285d71c7407840b18162089414982ea872b0a6414982e4870f1c8469740b185220a54058437d8522076a1b6d1530d02471212ec233005e09720d1c10d03450d66000834b8d9627fa188c12b10490b8627883ee82e3))) (q (ReplayFast.packedGroup 6 0xe140ac403582a208ba005c3611aaa05a40fd82a900161ebcafc80c0801706940e48d550a861db441b922312e647bc37e812b006a033c129824b0d560dac3a5900f0f4a122408e86a10f361cdc3dd87d900160cbc06a8057224e490c2e580ff01e505461c482b901520a9c09a810902a20562099c2e7015208bc23c800905ce02a411795f9047204cc3d742a385fa193c058915082670dbc0d2876d106e0ce4911897323de00d408e81330d5a0a8a1f9c64f07df0bf48a843df85e23a1a1eec023054d0996066812b03c209921ecd12f226a07b478941e7a0ea41940f39086878b01e406d43c384720a442bf43bf86764d7a1d6d05320aa084477543a1a322469c0f68f3085b7421c16d906484d73c9c0ea8f2e849b0c84104959f04d6179c2f2824c87030e04139812d1e110e067858027224d0dde789827322850d9e017872b21b10d96ad582a6822317bc23083f121a204421afc6311fe601840dc868886b70664830434380d60cde2818184865b06e45014327808e0b920cbc159032e15e2187c0d3252d0c0e0bc81bc858f0fcc16342fb87e60f7a047c3f3011d0b761f983d8804f104401342db8826009a16ac4f9004d0ade20680268543102c0134281878a009a042c085004d09ce20b802684e3101c013423b880a009a108c401004d08161ff802683db0fec01341e787f2009a0ebc3f7004d07561fa802683a7106c01341cf8832009a0e6c415004d06e62fe8026830f0bc439541778c4e08ea0bac68f0371059e1b882da82c30434150406380c60f0a0a7c5eb04e104fe175962a825b10240134109833e02a417c894d057103e619381da80ef01dc0f340e182ce2aa2040c35b0e12020438486770cfa453a06dc5e90147083c1f84087862a04b2041c0a1012a009202ac04701b501460bb87472005001600280e105aa0014070808300aa00bca93954908da07b4028408380aa0c34002802f01c2549caa487b908d9015600280e100aa010c08c4055800a038402a8047023101560178381000a0384a6c95492a4e021c1348343029e01540518083065610dc38092f2810f03840844083804e18540414051810e01441d0408782a60152041d05120aa102c82c406188e6009a002c061000a045203acb6b00ba2d342a08174800b09cc01780612a0e0c3c2ad9549028a53dca6c814f0dde497caad811909ce020c0b0870101f204ac00a81230242064c29a845f00d6117403a8005061a061c3b2876d03a6021c19b81cc810f073c09f80870cee1a0c82441d3885e084a002c119048e074c7a2905120aa40ec829905d0cf600120e9d25f032601ac08181d31fe64e1c678830283a7497c081855b03a6194c9c341d3815e009c09f81cf171a0c1a09fc2dd0d061d8203ac02f0ab60184a8386ef029e09cc07c81230a6a117422f811924be064caad81610e020c3ca6c84a90a0e04fc013889d03a601d41408821057608145a641cd96d601744cd8b5881f300bcaad81610e02191c0a7830f0ab6536437780f882c300bc0308119029e497c18794d904d205840d8c0a5045218520b0c119085e029603d8b6b014a056e82390890d06427a052c2cd056d0186017855b0ca60182043d075205a0f4439a4061805e053c030925f020607440868381010e086c18786ef014a0506248845e814b009c017814f070248ac10d94d9048e07dc0b082032792512c2f581cd03ae410477887c320590186052802f0702021c10d8145029e497c08b814100c253840c583af015606340ea82110251050601780a5010e0c3c2ad954929ee53640d8815b0ca601ac01386150281056e0d8806b022e0294017814f0702021c915830f2a9253dca6c80af004e056c0a0c2fb056e05020adc02f29b2053c101815a85f717e40a082cd05f63ed42058fb085f72d3409893c500b90b7681e840b20810b3633e867f20810ade8349045210e1a042248b6a836300bc1c080870d7e086a08dd0531ef6415417d903a814b00bc0a78381010e55fc10d4087805e53dc3138647013a021c0d8811b014a06bc01794d91fe6056c377802f0ab6053c92f8ff31026009c18782b708b217f4834907907ea421a15bc027040b17f40e7d045059a421a052c11b0e0200bc0d882610c4e0274323830f29b2053c3778ff3014906ce22f8116814b091c013811704e6073c091845f014a07dc30685eb0b9e3b840d981cd8b160ada0d9d0170b6a06cc88583651e0906ce2fa82052ca23c620d8c02f029e4bcc377814f005e53642ad830f0c8e1c0407c415ba792056c30640f98c4e027425a812f0a5609cc07c418b81264ad2043c02f029e4bcc0d88273010e00bca6c8647061e053c3778701096a14ac0c541b1810e0c3c0a7811b0e0204be24384b48237556c01740f982360732043c6ef005e053ca6c830f0c8e0984313809d01f201ac1af812b16d603342ad9549028a53dc1c0925f2ab6139c380805d0a8206c43b8876f0fa61d9c1b38083035e334c0c3812f004e204c21e832d08aa102c1fa82dd010e025403981b285bb2aa4181412f861a0964097846d02420b721b3c12b0a8206c43b887d3013a156c08b8273024614d422f843d065a11542c58653004d03e6030925f032a064c07c81170c2a09ccae581f686bf0c3c017833791161c04a9f432d8a820cdc0d8418b83160732187c381005e3fcc06dd3d901b6) (q (ReplayFast.packedGroup 6 0x1b2c5b94147a34207b479540db83da035e9948f0481a33b5c0f68f6081373bc40f69074809f0c74027407f85aa1ac4211404f8c0e0c840358319169a026c03f8b590552164c215805d009e035a04dc22b266901fe15480678b7a16ec445405984ee05f2003cd89005608ac8e080672361000e2de85b90b76181c3048585005601641548b6b1406000c0968449056e07546c4907b000e08ac79a8f3d00cf15b408b807f01b5001e1548a030892075483d800711164a52003cd89056e04b40158f351e7a026c2b68215022d000e30485bd000e000c115813a800718242de80070006088c09d400380b2181c5b585bf0b7216f400380030b7a16e403d4003a0d640a4501822d021a40f483190131efa178c13a80d1000605f2003c0590c0e182450182a9005616fc2de85b90b76051c05580a1012a08ac111806b031e0b54837929520ce206c266800722ba44748b0910321b640042b6824f00ce1a4c397915e828f181c02c8a03022e182430385bb0b7a0164154888b043904ee776821120c5025e15b8ef680d31a0433981e880b3182403082b300b207d40b0860900c216fc2de85b9012e051c594813b00d602ac08b81e708c20874281814b00d219ec79c413b80c217e416a886d02760a5418a912b22460adc1158f0e8277305c03f813b15e205ec52783c282f72bc46008cef2769051e04b81610c1201842df85bd0b7216ec123901d2152130c835409780b207d40b0860900c216fc2de85b90b7618bc340900f165253dc04b8af10ab6260403593ef03be40f204bc09700d60c54a7b838906da2b0a04bd4f70156570c19b806880b305842de85bb0c0e025c44586f5294e0dc402c40978c1201840a38097084205ea04bc14703ea182403085b90b0a16243689259037e062c365809683171b2c57d414782c2182403081470586156c0da93ef23be307a0a3c16103ea1bd430480610b7a16e42dd860703f6062c035850f27de09e4259832310ca051a0c5d6170156062c17e883903cd07ee0fa85b90c1216142c486d124b21b2c0dfc1bf004605d20fac1610b7a16ec30381f503f627fc2dc86070b0e16142c486d10d9642ac0bb837300a619b40df41fb91160a9a0fac2a70a8a1bd429341618c1201842dd81f502c20a9c16c8a5082c31824030820303ea10843ce81f50b760b64304806117e216fc2de85b9123e031499a8c0d052207ea062c55b0c0e161c2c280a10446058407780c5018e11ac33692c1050907d6304806103ea0a9c101c02f05bd07d6304806103ea28ec2de85b90b7629442a38203027e28745198295132a222c4ff41f58b72182403085bb0c0e082c34081f516b6001410d8bd9067e0a444898c0083eb0a54594800503e9082e304806116a616f42ad8609036a0c5481d903d04560adc77441fb9dd20adc81e41ef83ce1a04339912d056e3c420f4d12d03aa44ca0f3c1e703aa084478e41e7a3020adc79241c187c2178c78281ed2215025e0f382370a92035c33781e72a96501c08b81c100fe025c03984a30c2a04720e0c1c103cf2d545b3839301ae19bcaa0872303ce01ac18a8549199e2cac06b838904161ecc3a0829506bd079eab4921b0316086206bc0d716e2534c5aa40d796e206b492c8ac50e32331cad580d729ba16a459581e716e5035e59d855b0ca6035a0f3c42916cd072636686b8838f3ed47db81cf1db506967ea82c12349062615b906882ff07b415b91a28277152409d4169969a18c460b40f981f2469479781ed231d052e15b8273232d04de80b945b007e3c6207cc0f92306084478f40f9856e09aa079c2711de103ae1248ab90c620b2a00dcb5b00362f7c31780eb16d5039e20e84a305ca0fc2070c2db1de1032e8d891a12566401a05fd073213a009c77f400b8a8a002a034c381225244dc15b8f0c80170a9c05f82eb001651d439281651bf20c6c07982a50a3a0fac1f680690d321a5c6a785b901fe184c1d78137004a032c42e84cd06761e22034c0bf01e60bac00594750e4a059428c93110d9a1334073815d029601a205fc00b02ca146428d84ff09b9002e079851d0a3254c405f8151142a038417587250015038671285251161002e17580bf02a203cc2a680e101f2487434c846107da002c3e5817e81f317a430985b90d2e11841f687cb079502fe0b480f902a203cc2a682eb0d36062436786cd017e0f2a0c4c5190a36136c24d811c81f305440c480f30a9a0bac28c851b01f2069430981c905ee071c26e41c985d60544079854d0a32146c26d81c7893e07bc1e541a582a2062407c80f305d6148428f851d0a32146c36785e509b6139434b849d093e0bbc66582c903b10626175872503121b3c2f588b083130a94392861306e20c5caf8415182a205a6175961082a30c6407c411d83ce047483481d520f10476150820520c503e690e82eb055903ce17580f3023a487415682eb01f2047490e81e9026a035208ec2eb0e4103e6175851f0e4248740798615060245cc8a68199021606240af40f3862e0c641a640d585460aa2067c0f9038d03061b18f910dfa1aac31384890e4a0da201ac2a705e206b40608151015219bc1c482b1045e00d414782e6806b0ae41b081a503f635542a1839d255a25a43d7876d244625cc12587a5023a1a843cd87d901aa4102005c2a701520e2415882b9006a05a4154800b0183) (ReplayFast.packedGroup 6 0x19bc18f89f513ee4f0c36586b101da193c1d3803f01d23dc206dc04d0231035e9e282a6818b052439282e7224a1f5c7cf4089867a017a029d35100064f2201fc1770c9e42aa017c3b7054d00860f380e4800f1c940a495888007000c01f92588007014c2df8003202e00fc00385b90b76181c15391c1238e45bc017824f0112066409a8021046502261d48016807f16e40019089000e000c2df85bd0b7216ec30380dd202e041c01f87230766095c044813f01da031406d9054818b035c062905481af05a45e440c5862a0d0a044c08900f62ca201fc1470c0e0dcc0bb80c50c0e16e42df800701ba182400181070b760b640a3837102020d042b6901701ae00ac08c8115276a088c1e28175007e19d409540c58c0e16e42df800701ba182400181070b7a16ec16c814706e204041b98375068215b480b80d7005603b40629335022e05d41e2812b029719d402741478c0e16e42dd81070436529c391412ba3860aec8b541078b7616e408340dd81ba16e42dd8607020f1c84141872882031c8c5d683cc81af035c003800320a903762de85bb1291035e30385bb0b7216fc0018007202e035c5a680db8576423206bc13f2c4a478439140d181364192028c0d71e5900fe2df8003202e001c2de85b90b7601443c2923d007e449a028c00300a1021606e8f0480a343fc9949130809f013c893403f807e0f9c1929447005b44fc12791be804f456c8b181ed1e29008630382a9000e16fc2dd862f0d620a1c70281990e420ea2009c18d077a49b2003c053044208ac00185bf0b7a16e43049017026e004c0728c9b0eee47a4010800701b63c82003c6090b7a000c115822100a616fc80b8027005a004c2dd80f9026e16e40728c9b0eee47a4010877f0f8207b47ea8007065d0086885932922f5004e013802d0b7e000c80b822b0b7a16ec40d80211e32463c7e980132005008601383d7005a139c2df8003202e16e42dd86090b0a014401091bf0196004c7ec4021800616fc11585bd026e405c02985a300410146013802d0b7e000c115901700a616e42dd8f2b1e5e3b7412782c1000e077a013c5bf000608ac2de8137202e014c11085b90c12168c02880271e56008664d877f0f820f3c003c00700420a9a013c051010a009c88891b119361ddc8f4869d236611840ff8fa280a302148c3918b1e32442c64d824f0eee1dfc8f4874d0d3a46342308fa119c6527c2f091910a4a0142042c085230e3c6411d917a810b021401381ed233d021679081d71e5100b62df8003045616f409b901700a608842dc86090b460654068806b01ca326c3bf87c1005a143c25c8085079e001c153408581ca326c3bb92711e3245ec04281c0805b03442df8003202e014c11585bd026e18242dc80e519361ddc8f4802b044200b47218f19221645ec34e8d3f01ae3e842ad845d102500b62df8003202e014c11585bd026e18242dc80e519361dfc3e085a3005a0f3a072c1472315037688581ed221d035e0bf918c81a3127c304819501ba00ac06b80d081bb13247c640d7800635ea068c003045616f402982210b72181c30483c501a209ec14481172112035c50186752319035e1158117054e008451440d188b2204a009c16f0025014e00190408043001c30480030b7e16f42dc85bb202e00b406880210f0a48f41f3824701124ea402940d18b7a16e41d9825701da01ea010c5450c12001c016831d0442181c010858101ad008630380030442001c016831d078e16e406e881b01a244ec87f8ffd089e00847ac91411352129a068c221000616fc2de85b90b76181c30485f901a21de40448a19136e288c55c8a0302020a2206ec31d0ab6181c28640d78056087422f84d3078a135439183b881a326a4029c88b107100b600180070c1208ac2dc8607028e113c068802d01da0ecc4db402d8c12000c11582210b7e405c12383e70eee47a40278067000e16e40a3844f01a2181c2c38585005a26a41bf80530cd900b63048003045616fc2dc8147089e03442dd85bd005a039408380dd04c500b63048003045608842df9017048e0f9c3bb91e904ae16e40038147089e03442dd85bd01f2181c01694e3299a47740a985d8805b00b406b8f20805b113c068802703da467c284802d0296280c3168a3680cf019c7908f0527ba3cb2033c1ed02fe1a74887404f9e1607b489840078632013c30482810456000c2df85bd0b7216ec303901700ce00bc003812b096605840a3814b0c5a09ba0b0c02f10361c843be412ba27e46fc09580f8800f019c001804f045616e42dd860902c2001c89f91bf025719d499891c2800f182430385b9000608ac02785bf202e019c0958161005e001c0c5862d05fa09bc15f817a831700ac6c48f2b004e46c408b849f041d05ee01786070ef2038c06682b90a8206dc3ba8841055d058601781470c5a02a2033c067000d052e0d282c103da3b72003c04f044208ac00185b90c12052c017816104563cac0a38027000d05862c285890da20ecc00285bd089e18c4315816107423dac868883882c316ec2dc802f04361c1c2df85bd02c219d40bd90170bc216142d181c507ce1ddc8f4802108c61a7c80489d901f105ee88a8175020a0efa0b0d00f038a0f9c3bb90ff0b461784231869f227d052e02780030b72181c18e8723238218b42c285890da2181c39180032392)))) (q (q (ReplayFast.packedGroup 6 0x2e00480170442002c02f4017800e0bc439080090bd6001c7fb814f002e14c400380090bd63fdc17883ef002e001c154837d054e008c17340178016001c1538017003e07e40b19060803f005c00580090bd6001c15381990c1e058c892886502bd005e00b801f0562001c00480b505e202a42f5814f0c1e3fdc2de80311b02057a018c0070552403c8a8912f0c5a18bc0ef4017801217ac1798007145602d417880a9055258e410b8a1502160bd402b8017226a455c7ff9159029e183c7fb85df0d3e130480785a322a20bec0e2862904a9007e195800b801217ac00382a7003a002c01182091fee04d400382a702c60bc40af83ee803b1854001860c8017002c00485eb003a0c7c00f86050225007e153801d063e09641aa850b0345007600382a9003a0af4058401d801200741108007054e058c0a7800b02da17ac1b38f13224a00c40478749247a511c8ab801f225e1fac8a2807f0dba456203fc00300120bc415382ff05164ba200fc00705e20f9c12380d4803b001c1538163001217ac7fb810b00fe454200bc0090bd6001c08586110b7a0f62004c00902b1003e04980168013002415380af015608ac001800705e218342f28721001e0b9c05680bd0331003e0048007054e000c11580af0c1a00fc0f8400b800e0a9c05581ea8013003c004801d063a001c15482f1030603dc005862d198e0bc40c1800703ca509c75d401d8012003c00f801d2c2e0ae40488099040e4fbc8ef81e48133002418e800e81230bc404c401d85720b9c178801d0122026618e81828123001c15482a726760f0a00ec2f103b608cc19183290449002600f8007055202d400480b1209d002605a801f000e0aa41788009072a413a004c00f003e0c3400e862701220ae4014800907c902462dc82a706fe038c048944f0375007605a8099000e0aa4856904f0526007204cc0070552370c14b401f801e0a9c00f8159044e0264541951e8133001c15482f1013209741ee8b5b052a0f7a05ac007030d0266117801f000e0aa431790ad0127001c1788720803f05642dc800705e2007c41180b50c95007e11e8913054d003e153800f012608b400f80990182098412f81e3021e09fc15588768183001c17892d726b602d6310858c813300d4007872d000e0bc439382a701320b9c0568135033102b68bc912504ee442204cc035000e0aa40588ece8127002c0074091800e0bc4153864904821ea203fc2f10306001c154862d01ed017e00382a702c60d6a007c00705e247d4007800705e20bf4153816301ca03548a8819902be0e7c126400f800e0aa415382f1006a058c159800f1b86060a007c0350566001c153816305520bc405f800f0c5a0b9c8a88293005100d6003820c803b001c17880b48017001c17887151fed001e00391df05e2001c153802305ce0e2c02f82b9003a02a49f7806b063e002ca1582c48017002c153401d85e200d402f816a8017002c00e405f8132001e0038028806b001c01491df057a0bc41b2829880170594121400787260bc405f8725000e1a6434d86550c4e002c0cc836307120e6c9c587af0a22393a005c03500be002a01ac07f054e0ae401a818480ff0a9c003801d0a0a02b4a52405f854e024c09c82d080170a9c08c81170272040c0bc4007801605b40038393017e0d8c17882c5154e0cc4a92819f061a07cc02f88470572397c099405f861a0a9c0a180910291002e00380bf06c60be417182c4800f0e4c05f836305e21c941c4866f0182386c70e9143000e017c062819907321eb48f180cf0016037489a83eb2686184c03f85b9228a1a4c34b40dd83aa08448978ca51e25033e25c83e3058e44d43ec927105ba176c2ef8712818b0a9c00e81650636090a003c2a7018a0e4c003806a81830e4c15382f10e4a144c0608135003a070c067405f85e21c94305831900be05440cc8e3b0de607241da40c18726066405f83630712056490280bf0c0e030429f82b281830e4c17880c1017d001e05f836307120bc43928199000e450c1cc91250f5a1ebc8f1883701d208ac30586031e26037410882b7226a44bc95984a304f903a617883570d32189c32a928f2aed0396178864f05fa45da06dc839001a3e3a062c3ab003902fe17880a8814f011c06d409f8142036a044ca152aae11a2030c061140501fe8a1812d225d017e4c4801d814e0bc404482a7015604d400e87250a2602fa00ec0a705e20224072807f054e02ac049816500be0d1c00e809f2a19007603f81650039027e05382f101120a9c09a80ab017e1c94072809f012604343cc930f018a031c0a680ee818b0594053807f060e0bc404480e5054e024c055805f069200ac2ae846709ae002c06240e580fe0a9c05581350aba0a9415583af088603fc23380bf2a62285406240bf8e4e057c1f94089814e01fc0b2838d01120a9a053c4ff01ca05940158483076215740cd80a70356110c24b80be81cb0594241941b07621b3c0d0831f0e4a0dec0cd81ab014d03761bb91448113024c055802301123dd206bc03f0322183203fc321032d00fe30a8003108500f61b789fd1b3620d48f1803d01ae1fbc4ff403d8cb219544fe836f1b3620ec39f8541035a0a9c01f89f523be0ccc4fb81b900fe01ac0b2803d13e101fe189807e807f27fc8ef803f00d627dc35882e0807f477c4ff89fd0c5a) (q (ReplayFast.packedGroup 6 0x2dac116830d0646006c2c98b7c8043046403d8cad16d6247c03483d11781000e00a861501fe007c01f809908ca14ac0328021195a020c00181250c2a015c25a861702ce1c8a03bc06500cf01dc021d09f2112081483d403f802a007c07f81030132015c015845b007e117c0d4834f013a0b4c01280490122211417480428093072c035403f802a007c02b802b0a5e01bc02b802b0a5e08541e28103098a03fc032802501260c0c03583bd007e06bc025823f00870a741f4403f814e019405240158946007c07f810300ca00fc021810d270e005405280038426000c06b403f81fe040c08c8049004a04f4077401f81fe040c02b8065005607440088025003e019c03e812308be019425181f7007e00742f58121010e513c541830a80ff07bc03f8050810f07dc00e858501ad01fe01081ef029501f603281030022007c07f802503a2026402b802b00de11942958a3080df121c22f4067821a09a406281b080230044176401f8206074407f805700ca00ac00a8025024e117c033806f0c2a3e3c03a801f0a6501d630b84b480df055cad584e700ca02040fb80c501ba1284a668093169a01ac0e3807502621e7456a4067821a09a4a0b80c502390196015862701d2015c04c8065003201fc9ec8067006603dc04e92b303ee01bc0438443004a047c03e808d08861174229800501921c8a046c0650032019c07b807f27b203a401992b303ee00ac02b80990c4e027404384430c3e14ac234801504d9021e0c68535098e049c867406780fe4f6400c806501d20024936806710360382033c07f00ca03a4936801900124f640fb80531eaa007430a85eb048e1c5402f870101f2013c0338785247a042c11381e1004e021c0714067810a0144033869d1e3101fe00c806501d201fc07e803301ee4acc08e407f803201940748627001201fc959881b0a4a023438a407f81d20064004809300fe1b1c05d811d0b72210c7aa801d0bd6084c38a8705277e1d7203fd0751de2026c1389065210e03142508f55003a17ac80b908d048e173c4d2902c80fb55a430c864e803303a40058691003204740748035003201ac313809d00fe1a4403080650132015c01584a3018a4f642e191f70d8e03f4250848f037a27fc29a861f0ca20764043810105e60eb200cc03500ca03a4267807d003243849ec401981d2015c032807d00fe4acc6658035099e4c040158019028a0ef40519309004a047c09783a304b50066074805700ca01fc01a868d0d224acc2fb8ccb29ea0062080d4db00db27844bf8a0a8033133c95985f7199601f498083bd02aa4b7c9368127003212d4167825b0b9a2822032c0e901c603a4005802b01d2015c03680610d2201fc346810102da0194313809d0cde047442280a3048a01cc9d985cf1996091c0a2810908be0454167826101ea043c100902d20620a84814410f8f0a1e1c91e879707ce0a6c81e41098922121c2498025010601141cb83068147189c04e81170206117c0518487033a332a032c10100da1a3434880e9023a01940058845059e0a244fa4065805603a402b806d0d22189c04e8101023a083c0368691020203a408e80790056015c313809d13fe117c5bd80648203189c036809d00fe1a4403080e90132015c01584a3018a170c8fb86c701fa06f4049800b0942123c03589ff0a6a187c32881c703b20d1409889f680db03a4080806d0d8e03f400481091fc901b6080806d01ee0472064c0050046103a036c10100da3d5408e406d820201b42348053023901b608080e900da18540fb8093017501b6004810101d2026403685c503c603240fb884300a60e8423293a306950326049964680db040403687050e2a007408e406d848e043c074805700da4dcc30c81af0202026408e8d0300a60322087c0e90012040404c91d103ee16e400e85eb0c92173c77080850e0203e47cd810b826e559c80b410981363bc483284a31f6a05bc0714101820200cc00487150bd217cc313808c820303a402b862700560404084408d811a016c843410980120074083c32d210d028e03c80a2820302740838101022d041e08180a28203002c12240fd814e4f6207bc69100660072076d295043a045a074c08b0159039e134807b123e2ca201ac08f0069001e073800681cb0c9c00340e3851a001a02ac055000d0376172800681ab4a7c00340cf8776001a062c1fd000d030614f8006817f0cd400340bda4b2001a05ad52d000d02c69738006815f4f1400340ada4be001a054c653000d02662b580068127142400340918a06001a047c55b000d022e2a2800680ff1c6400340618e3e001a02fc71d000d015e2b68006806b26040034033972e001438a4031a08e0b348224029814e07da00fc3230e45005e2838006801f4bcc003400b89f6001a004c06113f9001e0058009000e003a005c029000e02fc154838900160b9c14982d70565002e1c48009002e002c0b682f1054e17240844009802e0a9c73791df000e0a9c0b191df000e0aa415c801f002e0024178904f06220e540858caf04ca209200fc01706f2001c15382f1003e03f4045401f803e005c153823d07220f4c7818032803f0e3c1788007070d005e004800705520bc417e864f02b5002e035800b063e00d2005c2a7026a001c153816302b2002400382a705e20ad406a40098016002400b82210069) (ReplayFast.packedGroup 6 0x45c34a83d5091e11740108534802303a42508015007200b400640098022002408e800d013e024c05e806b09464f64021801300ba00c45a681311f6e3ecc1028fb48063128c250831904a21c8a009c2cd00621a04843401180120474006809f094656acab493d900cd0026049811d13fe004400980472c8e00241ea84b70b124eac234402da47e08c411a869902ba174c17a88fe805300dc65280e9001a00dc05093d9011603a401f800d012a00dc059848f0d3600ac29a80490052128c25080a107aa48fc02585a301a603d4000802d043e1b4c36d916c805b1754026802d060a3f147b98fc723521d7a016c03b24de0774016404d8eee47a499483a48093421c014c0e9006e08140268051009200a408a404981d20034250821f0d361a5432a811526b2034c00080490dae4162028c20501d200dc25184a107ae19bc363923f01ea01448188f8300863edc13a803b02f901468a591011f9201d4994403787ae014401b811c80a30f5c234804d81d200341eb810d017a013408e8691009f08a4073404d817a00ac074803f069e022c247853500970064652845d0d290126857868f21450116358921929660b82020c00d01d100de34780bc8053005c8fb4023811e02a2008c0110045009e04680d08023004410881cf20f1008e83a80f3210d0036006800b06b2009c0118093002e003405d800b061e03840e78188804f008c0498017001a02ec0058eed004e00041878ef505420382013c00b001a0d2a011c0bd0046018400b802b001600344ff80990946123c049806b00da022c0d381bd0c3214d402692528047005c00680090c2a041a008cef5040a3bba006c0930016005c05e80650052003407688450022118408280810d2a0f445c84011822e045403984e2801b005c006861500460472006c023002e02f40328093001a04643e7804501cd0036011800d002201ec0fb4011802e02f401f800d00a61192006c0bd00c2008c014801700ca024c0358055001a009ca1a832b0782018c0868041006e405c8ad9169220a3e746e69162801b002c00b808b00aa0c3c05e8053018e14ac011802900ca1ae402c800d0022010402580f10092013c02890170b764c1412785eb030225e40424059998e02f402980c70cde0194077805b202e36045138089021a0124027813700a20164042405b818e331c0778247017a014c03285bf0c2617ac513810d0092013c02880850f863bc202ac023002e0472011c029002e02f4032802b012601ac01f800b0116128424784a3247e029c7c783d50f9e008429a80c700fa008c030832b0782034c8b6805b20b1008e00b80bd00ca024c05387cf0942128c91f802b011600fc24783d5004214d4063807d1f1e00a40358055022e11a49d3802306560f0408d817080ab02f400b80968053005c05e8065005600fc049800b011601fc01484a1091e128c91f80a71f1e0f540108535018e024403e807100aa025e086845d0036000a038c06100e101f666394cd01dd01c6035832b078201f202ac093002e02f40328029022e029c05c807107aa01fc91f80210122161c234858500461c8c33683bf00a9008e2c38585004619b2048c48f002e00ac0458007036500a603f8017017a024c0148091021a02e40398097144e185204bc0b900e60472048c017017a01940058117012203b4230801b010d024600b808c805301fc00b800b01be010401480ed011b04ec0ea82b71ddd00a600b80bd00ca0034008800b0052006c08880878d2a000a03fc01701261f3c0538119008a02f403280e6804f0cac1e0802680fb029c7c783d501a6000482c82050da6459203cd3f500f2019434a407b821a035203cd29527ea1a62034c0730d264fd2031c32b08da447a024c0491dee08448444049a0f6012403180971e55018e02482b72111012602480631d6639442de817280c741ac04780690092362403180cf1b12036c04591b70a6a09cc24791ca80c748fc034804908b61164057884501b646dc13991cb0942128c87c8fa9239a446c8e78fdd00c601d68f581dc80d3012478e8f370b7a0f54045800d1072002c056404980923c740348f35039a3caa034c069099e128c11f80e280d321147838c8b1b1248fc2518f011dbe022c250848f011e117c79d85351db2077422c877706ba3ce2024c1cf009201a403a8079108a48fc251808b0942123c7ec816f039e074c1eb8d891d1a444c80b91bf0196117c0ee85ef1f4a1ddc8de91e919d501e603484cf094608fa03ac1cf03a646c2034c1cf03a6038c8d84049839e462a003c073008e001a01fc099017900de0388308804b179400e4021834e0d041a9818f04ce434200fc389006d006e00282eb0232045c061801b0946124c25281f700f203c200dc00b0126046408b80c3000a0bac377956901de4344014804b07e2012442285850b1e17cc14e80b502820f6c1de864d027e0f247654007a6ee001a001c00308d2045c039809908d604540638041004a03ec032801b01de007c0358091032602ac0c683f1025257043b98585067a466200fc117022a0104234807302da02e43ce87228037000c234811700e602642358115018e0104012813d016d000e00f803f00ee000c00ac0a71f1d000e00a80b7003a17ac30a80ff020a007c01f809908ca14ac02b8065000603ac01080cd021a03bc03f80750096))) (q (ReplayFast.packedGroup 3 0x2bc0768079048a000c002800708a5003600480bd005603a402b8001011e06ac07f844300d211aa004c0090002045c23080e90036022c0078065010d002600080af01d9001e90d838301b254ba000c007001a0074019802500820004234800904520434073400d80020472003c001023a010400080bd0d22001c0278118800f02f400380098002009a003c10d144d0006074800d247e00540038235000203a400d966d0179001e00080e90946005404780bd01ca001c00480bf0f3a01da000c011008e03a400a84a301ca128400383d501a60004014907f0da641e2008d23f002a023c074801100ae006401580a70232) (q (ReplayFast.packedGroup 2 0x1ac4fe853f008a27da002c001000a27e2004c05f0179001e0008a04800b000c000803500d6280c0748017001606e44ff8315003d000e0478001006a010406080030162002c4ff800506a22722002c00113f1000e00080b51409000601180e90082000400480bd0142025402b802b001a020c0d4806900de) (ReplayFast.packedGroup 1 0xa002400080af13fe001400591df00060004002803500d627f45018007007a14fc02289e4801700045028001000a02bc01789ff006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39455 : (runProg 6 (evenMask 217) (s39455,get4 s39455 0) p39455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h63 h64 h79 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s39455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,Z7343,(R u1 Z3 1)⟩,⟨(R (R Z958 u20 20) u27 27),(R (R (R Z4779 u8 8) u15 15) u79 79),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1825,(R Z5533 u102 102),Z1825,Z1825⟩,⟨Z2660,(R (R Z6462 u88 88) u104 104),Z2660,Z2660⟩⟩,⟨⟨Z139,(R Z4042 u8 8),(R (R Z7459 u16 16) u80 80),Z139⟩,⟨Z1192,(R Z4942 u20 20),Z1192,Z1192⟩,⟨(R Z2056 u8 8),Z6002,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2856,(R Z6600 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z332,(R (R Z4215 u15 15) u79 79),(R Z7572 u88 88),Z332⟩,⟨(R u91 Z1407 91),(R Z5163 u102 102),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2273,Z6154,Z2273,Z2273⟩,⟨Z3195,Z6801,Z3195,Z3195⟩⟩,⟨⟨(R Z586 u16 16),Z4430,Z7736,(R Z586 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5318 u20 20) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3496,(R (R Z7075 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R (R Z7408 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1024,(R Z4809 u8 8),Z1024,Z1024⟩,⟨Z1848,(R Z5620 u102 102),Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z6496,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z179,Z4084,(R (R Z7475 u16 16) u80 80),Z179⟩,⟨Z1254,Z4986,Z1254,Z1254⟩,⟨(R u106 Z2176 106),Z6036,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2902 49),Z6632,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4256 u20 20),(R Z7636 u88 88),(R u65 Z440 65)⟩,⟨(R u91 Z1447 91),(R (R Z5208 u15 15) u79 79),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2317 109),Z6190,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6848 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4548,(R Z7771 u104 104),(R Z616 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5371 u20 20),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6356 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R Z7129 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z4857 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5775,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2771,Z6536,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z195 1),(R Z4126 u20 20),Z7492,(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5063 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2209,(R Z6070 u104 104),Z2209,Z2209⟩,⟨(R u106 Z2992 106),Z6674,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z496,Z4316,(R (R Z7665 u88 88) u104 104),Z496⟩,⟨(R u93 Z1487 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,(R (R Z6932 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z721 u80 80),Z4702,(R (R Z7811 u64 64) u104 104),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5422 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3991 u8 8),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1140,(R Z4912 u102 102),Z1140,Z1140⟩,⟨(R u103 Z2022 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2817,(R Z6568 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z285,Z4182,Z7516,Z285⟩,⟨Z1357,Z5098,Z1357,Z1357⟩,⟨Z2239,(R (R Z6112 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u60 Z3067 60),Z6766,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u91 Z546 91),Z4364,(R Z7696 u64 64),(R u91 Z546 91)⟩,⟨(R u29 Z1503 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2456 u64 64),(R (R Z6294 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3422,(R Z7001 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z920,(R (R Z4752 u8 8) u20 20),Z920,Z920⟩,⟨(R Z1791 u39 39),(R Z5464 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z6428,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3696,(R (R Z7293 u16 16) u80 80),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R Z7374 u104 104),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),(R (R Z4785 u8 8) u20 20),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1829,(R Z5554 u102 102),Z1829,Z1829⟩,⟨Z2670,(R Z6470 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4055 u15 15) u79 79),(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z163 u8 8)⟩,⟨(R Z1197 u88 88),Z4953,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z6010,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2866 u64 64),(R Z6608 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4231 u15 15) u79 79),(R Z7587 u64 64),(R u103 Z345 103)⟩,⟨(R u91 Z1411 91),Z5183,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u106 Z2281 106),Z6162,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3206,(R Z6819 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z593,Z4446,(R Z7742 u104 104),Z593⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5325 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,(R (R Z7080 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z7413 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1031,(R (R Z4817 u8 8) u102 102),Z1031,Z1031⟩,⟨Z1858,Z5645,Z1858,Z1858⟩,⟨Z2736,(R Z6504 u104 104),Z2736,Z2736⟩⟩,⟨⟨Z183,Z4098,(R (R Z7480 u16 16) u80 80),Z183⟩,⟨(R u93 Z1287 93),Z5015,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2180 106),Z6046,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2942,Z6644,Z2942,Z2942⟩⟩,⟨⟨Z455,(R Z4276 u20 20),(R Z7645 u88 88),Z455⟩,⟨Z1456,(R (R (R Z5213 u15 15) u79 79) u102 102),Z1456,Z1456⟩,⟨(R u109 Z2321 109),Z6198,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6856 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4576,(R (R Z7775 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1654 u88 88),(R Z5378 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z6364,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3596,Z7158,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z1098,(R Z4866 u8 8),Z1098,Z1098⟩,⟨Z1936,(R Z5805 u102 102),Z1936,Z1936⟩,⟨(R Z2781 u102 102),Z6544,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,(R Z7501 u88 88),(R u65 Z233 65)⟩,⟨Z1335,(R (R Z5069 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2220,Z6080,Z2220,Z2220⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6692,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4326,(R Z7674 u88 88),(R u106 Z500 106)⟩,⟨(R u93 Z1491 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R Z6246 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4734 u8 8) u15 15) u79 79),(R (R Z7817 u64 64) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1734 u42 42),Z5432,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2557 113),(R Z6402 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3645,(R Z7232 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3998 u8 8),(R (R Z7447 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),(R (R Z4922 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5978,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6576,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4194 u15 15) u79 79),Z7525,(R Z295 u102 102)⟩,⟨(R u91 Z1389 91),Z5111,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2247,(R Z6122 u88 88),Z2247,Z2247⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u91 Z558 91),Z4382,(R Z7707 u104 104),(R u91 Z558 91)⟩,⟨(R u29 Z1507 29),(R (R (R Z5280 u15 15) u79 79) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3437,(R Z7012 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z924,(R Z4758 u8 8),Z924,Z924⟩,⟨Z1800,Z5471,Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,(R (R Z7305 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R (R Z7400 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),(R (R Z4793 u8 8) u20 20),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1833,Z5575,Z1833,Z1833⟩,⟨Z2677,(R Z6478 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4064,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z167 u8 8) u20 20)⟩,⟨Z1205,Z4961,Z1205,Z1205⟩,⟨(R u106 Z2165 106),Z6018,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2877,(R Z6616 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4236 u15 15) u79 79),(R Z7605 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 Z1426 60),(R (R (R Z5195 u15 15) u20 20) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6825 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,Z4514,(R Z7746 u104 104),Z605⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5336 u20 20),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2512 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,Z7084,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R (R Z7417 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R Z4828 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1865 u104 104),(R Z5719 u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2750,Z6518,Z2750,Z2750⟩⟩,⟨⟨Z187,Z4106,(R (R Z7484 u16 16) u80 80),Z187⟩,⟨Z1307,Z5043,Z1307,Z1307⟩,⟨(R u106 Z2185 106),(R Z6054 u88 88),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z2959 60),Z6654,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z471,(R Z4290 u20 20),(R (R Z7652 u88 88) u104 104),Z471⟩,⟨(R u29 Z1473 29),(R (R Z5220 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6206,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z6861 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z693 u16 16),(R Z4602 u102 102),(R Z7798 u104 104),(R Z693 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5386 u20 20) u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z6376,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,(R (R Z7192 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3975 u8 8),(R (R Z7434 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1111,(R (R Z4874 u8 8) u102 102),Z1111,Z1111⟩,⟨Z1945,Z5864,Z1945,Z1945⟩,⟨(R Z2785 u102 102),Z6552,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z256,Z4151,(R Z7507 u88 88),Z256⟩,⟨Z1346,(R Z5082 u20 20),Z1346,Z1346⟩,⟨Z2225,Z6088,Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),Z6704,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4334 u102 102),(R (R Z7681 u64 64) u88 88),(R u106 Z504 106)⟩,⟨(R u93 Z1495 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨Z3373,(R (R Z6944 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 Z1752 106),Z5438,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3672,Z7245,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4012 u8 8),(R (R Z7451 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1149,(R (R Z4927 u15 15) u79 79),Z1149,Z1149⟩,⟨Z2041,Z5986,Z2041,Z2041⟩,⟨Z2841,Z6584,Z2841,Z2841⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4200 u15 15) u79 79),Z7536,(R Z299 u102 102)⟩,⟨(R u91 Z1393 91),(R Z5139 u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u60 Z2252 60),Z6134,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z568,Z4402,Z7714,Z568⟩,⟨(R u93 Z1527 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6310 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3455,Z7028,Z3455,Z3455⟩⟩,⟨⟨Z928,(R (R (R (R Z4768 u8 8) u15 15) u20 20) u79 79),Z928,Z928⟩,⟨Z1815,(R Z5479 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6444,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,Z7310,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R (R Z7404 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1017,(R Z4802 u8 8),Z1017,Z1017⟩,⟨Z1837,Z5602,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z6488 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z175,Z4078,(R (R Z7471 u16 16) u80 80),Z175⟩,⟨(R Z1223 u20 20),(R Z4970 u102 102),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u106 Z2172 106),(R Z6026 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6624 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4246 u15 15) u79 79),(R (R Z7611 u64 64) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1441 91),(R (R (R Z5202 u15 15) u20 20) u79 79),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2313 109),Z6180,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3304,(R Z6840 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z612 u80 80),Z4534,Z7750,(R Z612 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5347 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2516 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3550,Z7092,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R Z4849 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u104 104),Z5748,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2757,Z6528,Z2757,Z2757⟩⟩,⟨⟨Z191,Z4116,(R (R (R Z7488 u16 16) u64 64) u80 80),Z191⟩,⟨Z1321,(R (R Z5058 u15 15) u79 79),Z1321,Z1321⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨(R u106 Z2982 106),Z6662,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4298 u20 20),(R (R Z7661 u88 88) u104 104),(R u106 Z489 106)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5226 u15 15) u79 79) u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2331 45),Z6218,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z6874,Z3325,Z3325⟩⟩,⟨⟨Z714,(R Z4614 u102 102),(R Z7804 u104 104),Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5410 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6384,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R (R Z7197 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z3983 u8 8) u15 15) u79 79),(R (R Z7438 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1120,(R (R Z4904 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u103 Z2015 103),Z5962,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 Z2796 63),Z6560,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z275,Z4167,(R (R Z7511 u64 64) u88 88),Z275⟩,⟨Z1353,Z5092,Z1353,Z1353⟩,⟨Z2235,Z6096,Z2235,Z2235⟩,⟨(R u60 Z3060 60),Z6743,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z516,Z4354,(R (R Z7687 u64 64) u88 88),Z516⟩,⟨(R u93 Z1499 93),(R (R Z5264 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6278,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,(R (R Z6974 u88 88) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z905 u20 20),(R Z4745 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1786 u39 39),(R Z5455 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6420 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3689,(R Z7267 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u8 8),(R (R Z7455 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1158,(R (R Z4933 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z2051 u39 39),Z5994,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2847,Z6592,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R (R Z4210 u15 15) u79 79),Z7552,(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨(R u91 Z1400 91),Z5152,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u60 Z2262 60),Z6144,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6789 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z575,Z4408,(R Z7729 u64 64),Z575⟩,⟨(R u93 Z1531 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6316 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3489,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z933,(R (R (R Z4773 u8 8) u15 15) u79 79),Z933,Z933⟩,⟨Z1821,Z5511,Z1821,Z1821⟩,⟨Z2628,(R Z6454 u88 88),Z2628,Z2628⟩,⟨Z3760,Z7316,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7354 u104 104),(R u1 Z4 1)⟩,⟨(R Z959 u20 20),(R (R (R Z4780 u8 8) u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨Z2661,(R (R Z6464 u88 88) u104 104),Z2661,Z2661⟩⟩,⟨⟨Z141,(R Z4044 u8 8),(R (R (R Z7460 u16 16) u64 64) u80 80),Z141⟩,⟨Z1193,(R (R Z4943 u20 20) u102 102),Z1193,Z1193⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6004,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2859,(R Z6602 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4216 u15 15) u79 79),Z7578,(R u103 Z333 103)⟩,⟨(R u91 Z1408 91),Z5178,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2275,Z6156,Z2275,Z2275⟩,⟨Z3196,Z6809,Z3196,Z3196⟩⟩,⟨⟨(R Z588 u16 16),(R Z4434 u102 102),Z7738,(R Z588 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5321 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R (R Z7076 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R (R Z7409 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1025,(R Z4811 u8 8),Z1025,Z1025⟩,⟨Z1852,(R Z5621 u102 102),Z1852,Z1852⟩,⟨(R u113 Z2719 113),Z6498,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z180,(R Z4086 u102 102),(R (R Z7476 u16 16) u80 80),Z180⟩,⟨(R Z1278 u27 27),Z4987,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u106 Z2177 106),Z6038,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2921 113),Z6636,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u20 20),(R Z7638 u88 88),(R u65 Z441 65)⟩,⟨Z1450,(R (R Z5209 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u109 Z2318 109),Z6192,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6849,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4556 u102 102),(R Z7772 u104 104),(R Z617 u80 80)⟩,⟨Z1639,(R (R Z5373 u20 20) u102 102),Z1639,Z1639⟩,⟨Z2522,Z6358,Z2522,Z2522⟩,⟨Z3566,(R Z7145 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z4859 u8 8) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5781,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,(R Z6538 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),Z4130,Z7495,(R u65 Z221 65)⟩,⟨Z1328,(R (R (R Z5064 u15 15) u79 79) u102 102),Z1328,Z1328⟩,⟨Z2210,(R Z6072 u104 104),Z2210,Z2210⟩,⟨(R Z2994 u124 124),Z6676,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z497,Z4318,(R (R (R Z7666 u64 64) u88 88) u104 104),Z497⟩,⟨(R u93 Z1488 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z722,Z4714,(R Z7812 u104 104),Z722⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6394,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R Z7203 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3992 u8 8),(R (R Z7444 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1141,Z4915,Z1141,Z1141⟩,⟨(R u103 Z2023 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),(R Z6570 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z287,Z4184,Z7520,Z287⟩,⟨Z1358,Z5105,Z1358,Z1358⟩,⟨Z2240,Z6114,Z2240,Z2240⟩,⟨(R u60 Z3068 60),Z6770,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z547,Z4370,(R Z7697 u104 104),Z547⟩,⟨(R u29 Z1504 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6296 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3427,(R Z7009 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z921,(R Z4753 u8 8),Z921,Z921⟩,⟨(R u103 Z1796 103),Z5467,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),Z6430,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,(R (R Z7298 u16 16) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R (R Z7376 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z968,(R (R Z4788 u8 8) u20 20),Z968,Z968⟩,⟨Z1830,(R Z5555 u102 102),Z1830,Z1830⟩,⟨Z2673,(R Z6472 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4056 u15 15) u79 79),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1198 u88 88),Z4956,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),Z6012,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,(R Z6610 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4232 u15 15) u79 79),(R Z7589 u104 104),(R Z347 u79 79)⟩,⟨(R u91 Z1412 91),Z5188,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u106 Z2283 106),Z6164,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3207,(R (R Z6821 u88 88) u104 104),Z3207,Z3207⟩⟩,⟨⟨Z599,Z4450,(R Z7743 u104 104),Z599⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5330 u20 20),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2509 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R (R Z7414 u16 16) u80 80),Z35⟩,⟨Z1035,(R Z4822 u8 8),Z1035,Z1035⟩,⟨Z1859,Z5648,Z1859,Z1859⟩,⟨Z2737,Z6506,Z2737,Z2737⟩⟩,⟨⟨Z184,Z4099,(R (R Z7481 u16 16) u80 80),Z184⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5017,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u106 Z2182 106),Z6048,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,Z6646,Z2946,Z2946⟩⟩,⟨⟨Z459,(R (R Z4277 u20 20) u102 102),(R Z7647 u88 88),Z459⟩,⟨(R Z1465 u124 124),(R (R Z5216 u15 15) u79 79),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2322 109),Z6200,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3316 u124 124),(R Z6858 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4584,(R Z7781 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1655 u80 80),(R Z5380 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z6366,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R (R Z7188 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z4870 u8 8) u102 102),Z1105,Z1105⟩,⟨Z1937,(R Z5807 u102 102),Z1937,Z1937⟩,⟨Z2782,Z6546,Z2782,Z2782⟩⟩,⟨⟨Z244,Z4146,(R Z7502 u88 88),Z244⟩,⟨Z1342,(R (R Z5071 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6694,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4330,(R Z7675 u88 88),(R u106 Z501 106)⟩,⟨(R u93 Z1492 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6248 u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3353,(R (R Z6939 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4735 u8 8) u20 20),Z7818,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5433,Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R Z6404 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3647,(R (R Z7237 u64 64) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4000 u8 8),(R (R Z7448 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),(R (R Z4923 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5980,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6578,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4195 u15 15) u79 79),Z7529,(R Z296 u102 102)⟩,⟨(R u91 Z1390 91),(R Z5118 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u60 Z2248 60),Z6126,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6782 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4384,(R Z7708 u104 104),(R Z560 u79 79)⟩,⟨(R u29 Z1508 29),(R (R (R Z5281 u15 15) u79 79) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2467,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2467,Z2467⟩,⟨Z3451,(R Z7014 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z925,(R (R Z4759 u8 8) u102 102),Z925,Z925⟩,⟨(R u103 Z1808 103),(R Z5475 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),Z6438,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,Z7307,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R (R Z7401 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),(R (R Z4795 u8 8) u20 20),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1834,Z5577,Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R Z6480 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z172,Z4066,(R (R Z7468 u16 16) u80 80),Z172⟩,⟨Z1210,Z4962,Z1210,Z1210⟩,⟨(R u106 Z2166 106),Z6020,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2887 u104 104),(R Z6618 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4238 u15 15) u79 79),(R Z7607 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1429 60),(R (R (R Z5197 u15 15) u20 20) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2301 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6828 u64 64) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,Z4516,(R (R Z7747 u64 64) u104 104),Z606⟩,⟨Z1606,(R Z5341 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,Z7085,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R (R Z7418 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R (R Z4829 u8 8) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1866 u104 104),(R Z5720 u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2754,Z6520,Z2754,Z2754⟩⟩,⟨⟨Z188,Z4108,(R (R (R Z7485 u16 16) u64 64) u80 80),Z188⟩,⟨Z1310,Z5045,Z1310,Z1310⟩,⟨(R u106 Z2186 106),(R Z6056 u88 88),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z2961 60),Z6656,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4291 u20 20),(R Z7656 u88 88),(R Z483 u42 42)⟩,⟨(R u29 Z1474 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6210,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R (R Z6862 u64 64) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z694 u16 16),(R Z4604 u102 102),(R Z7799 u104 104),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5388 u20 20) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,(R (R Z7193 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3976 u8 8),(R (R Z7435 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1114,(R Z4890 u8 8),Z1114,Z1114⟩,⟨Z1946,Z5954,Z1946,Z1946⟩,⟨(R Z2786 u102 102),Z6554,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z267,Z4152,(R Z7508 u88 88),Z267⟩,⟨Z1347,(R Z5083 u20 20),Z1347,Z1347⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨(R u60 Z3054 60),(R Z6708 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4336 u102 102),(R Z7683 u88 88),(R u106 Z505 106)⟩,⟨(R u93 Z1496 93),(R (R (R Z5259 u15 15) u79 79) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6262 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3375,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4740 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1753 106),Z5439,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2577 49),Z6414,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3675,(R Z7249 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u8 8) u102 102),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨Z1152,(R (R (R Z4928 u15 15) u79 79) u102 102),Z1152,Z1152⟩,⟨Z2042,Z5988,Z2042,Z2042⟩,⟨Z2843,Z6586,Z2843,Z2843⟩⟩,⟨⟨Z300,(R (R Z4202 u15 15) u79 79),Z7537,Z300⟩,⟨(R u91 Z1394 91),Z5143,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u60 Z2259 60),(R Z6138 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z569,Z4405,(R Z7722 u64 64),Z569⟩,⟨(R u93 Z1528 93),(R (R Z5301 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),(R (R Z6312 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3456,(R Z7045 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z930,(R (R (R Z4769 u8 8) u15 15) u79 79),Z930,Z930⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z6446 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,Z7311,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R (R Z7405 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1018,(R Z4803 u8 8),Z1018,Z1018⟩,⟨Z1838,Z5603,Z1838,Z1838⟩,⟨(R Z2705 u61 61),(R (R Z6490 u64 64) u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z176,Z4080,(R (R Z7472 u16 16) u80 80),Z176⟩,⟨(R (R Z1224 u8 8) u20 20),Z4973,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u106 Z2173 106),(R Z6028 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6626 u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4247 u15 15) u79 79),Z7618,(R u1 Z408 1)⟩,⟨(R u91 Z1442 91),(R (R (R Z5203 u15 15) u20 20) u79 79),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3305,Z6841,Z3305,Z3305⟩⟩,⟨⟨(R Z613 u80 80),Z4538,(R Z7753 u64 64),(R Z613 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5350 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3553,Z7093,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),(R (R Z4850 u8 8) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1870 u104 104),(R Z5756 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2762,(R Z6530 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z192,(R (R Z4122 u15 15) u79 79),(R Z7489 u88 88),Z192⟩,⟨Z1322,(R (R Z5059 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2197,Z6064,Z2197,Z2197⟩,⟨(R u106 Z2989 106),Z6664,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z491,(R Z4306 u20 20),(R (R Z7662 u88 88) u104 104),Z491⟩,⟨(R u93 Z1484 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),Z6224,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,Z6875,Z3326,Z3326⟩⟩,⟨⟨(R Z718 u80 80),(R Z4615 u102 102),(R Z7805 u104 104),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5413 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6386,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R (R Z7198 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z3984 u8 8) u15 15) u79 79),(R (R Z7439 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1128,(R Z4905 u20 20),Z1128,Z1128⟩,⟨(R u103 Z2016 103),Z5964,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u63 Z2805 63),Z6562,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z276,Z4170,Z7512,Z276⟩,⟨Z1354,(R Z5093 u102 102),Z1354,Z1354⟩,⟨Z2236,(R Z6098 u64 64),Z2236,Z2236⟩,⟨(R u60 Z3061 60),(R (R Z6749 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z536 u27 27),Z4355,(R Z7689 u104 104),(R Z536 u27 27)⟩,⟨Z1500,(R (R Z5266 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6284,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3413,(R Z6979 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z906 u20 20),(R Z4747 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1787 u39 39),Z5458,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6422,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3690,(R (R Z7271 u64 64) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4033 u8 8),(R (R Z7456 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4935 u15 15) u79 79),Z1167,Z1167⟩,⟨(R (R Z2053 u8 8) u39 39),Z5996,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2850,Z6594,Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4211 u15 15) u79 79),Z7553,(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u91 Z1403 91),(R Z5159 u102 102),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u106 Z2269 106),Z6146,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z6790 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z579,Z4414,(R Z7733 u104 104),Z579⟩,⟨(R u93 Z1532 93),(R Z5313 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,(R (R Z7071 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z934,(R (R (R Z4774 u8 8) u15 15) u79 79),Z934,Z934⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u60 Z2633 60),(R Z6456 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3762,Z7323,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R Z7371 u104 104),(R u1 Z8 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R (R (R Z4782 u8 8) u15 15) u79 79),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1827,(R Z5542 u102 102),Z1827,Z1827⟩,⟨Z2666,(R Z6466 u88 88),Z2666,Z2666⟩⟩,⟨⟨Z150,Z4050,(R (R (R Z7461 u16 16) u80 80) u104 104),Z150⟩,⟨(R Z1195 u88 88),(R Z4947 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6006,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2861 u64 64),(R Z6604 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4219 u15 15) u79 79) u102 102),(R Z7580 u104 104),(R u103 Z336 103)⟩,⟨(R u91 Z1409 91),Z5179,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2277,Z6158,Z2277,Z2277⟩,⟨Z3199,(R Z6810 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z590 u16 16),(R Z4435 u102 102),(R Z7740 u64 64),(R Z590 u16 16)⟩,⟨Z1553,(R Z5322 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R (R Z7077 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z1029,(R Z4813 u8 8),Z1029,Z1029⟩,⟨Z1853,(R Z5623 u102 102),Z1853,Z1853⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨Z181,(R Z4087 u102 102),(R (R Z7477 u16 16) u80 80),Z181⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5003 u102 102),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u106 Z2178 106),(R (R Z6042 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2928 113),Z6638,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u20 20),(R (R Z7642 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1451,(R (R Z5211 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6194,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6851,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4566,(R Z7773 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1645,(R Z5376 u20 20),Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z6360,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,(R Z7147 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4862 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5784,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2775,(R Z6540 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z4134,Z7497,(R u65 Z226 65)⟩,⟨Z1329,(R (R Z5067 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2217,Z6074,Z2217,Z2217⟩,⟨Z2999,Z6680,Z2999,Z2999⟩⟩,⟨⟨(R u106 Z498 106),Z4319,(R (R Z7672 u64 64) u88 88),(R u106 Z498 106)⟩,⟨(R u93 Z1489 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6238,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3339,(R (R Z6935 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4716,(R Z7813 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1725,Z5426,Z1725,Z1725⟩,⟨(R u113 Z2555 113),Z6396,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R Z7219 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3994 u8 8),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z4917,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5974,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2820,(R Z6572 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z290,(R (R (R Z4190 u15 15) u20 20) u79 79),Z7522,Z290⟩,⟨Z1359,Z5109,Z1359,Z1359⟩,⟨Z2241,Z6116,Z2241,Z2241⟩,⟨(R u60 Z3072 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u91 Z548 91),Z4378,Z7702,(R u91 Z548 91)⟩,⟨(R u29 Z1505 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6298 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3433,(R Z7010 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z922,(R Z4755 u8 8),Z922,Z922⟩,⟨(R u103 Z1797 103),Z5468,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2602 113),Z6432,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3719,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R (R Z7398 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z969,(R (R Z4789 u8 8) u20 20),Z969,Z969⟩,⟨Z1831,(R Z5557 u102 102),Z1831,Z1831⟩,⟨(R Z2675 u124 124),(R Z6474 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z165 u20 20),Z4062,(R (R (R Z7465 u16 16) u80 80) u104 104),(R Z165 u20 20)⟩,⟨(R Z1199 u88 88),(R Z4957 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),Z6014,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,(R Z6612 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z380,(R (R Z4233 u15 15) u79 79),Z7590,Z380⟩,⟨Z1413,(R (R (R Z5193 u15 15) u20 20) u79 79),Z1413,Z1413⟩,⟨Z2286,Z6170,Z2286,Z2286⟩,⟨Z3208,(R Z6822 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z600,Z4454,(R Z7744 u104 104),Z600⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5331 u20 20) u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2510 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7082,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R Z4824 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,(R Z5708 u102 102),Z1860,Z1860⟩,⟨Z2748,Z6508,Z2748,Z2748⟩⟩,⟨⟨Z185,Z4100,(R (R (R Z7482 u16 16) u64 64) u80 80),Z185⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5023 u102 102),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u106 Z2183 106),Z6050,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z2947 60),Z6648,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z460,(R (R Z4278 u20 20) u102 102),(R Z7648 u88 88),Z460⟩,⟨(R u29 Z1468 29),(R (R Z5217 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R Z6202 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R Z6859 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4599 u102 102),Z7784,Z671⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5384 u20 20) u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6368,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R (R Z7189 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z4871 u8 8) u102 102),Z1107,Z1107⟩,⟨Z1940,(R Z5809 u102 102),Z1940,Z1940⟩,⟨(R Z2783 u102 102),Z6548,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z247,Z4148,(R Z7503 u88 88),Z247⟩,⟨Z1344,(R Z5075 u20 20),Z1344,Z1344⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨(R u91 Z3041 91),Z6696,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z502,Z4331,(R (R Z7677 u64 64) u88 88),Z502⟩,⟨(R u93 Z1493 93),(R (R Z5243 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6254,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3357,(R (R Z6940 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4736 u8 8),Z7833,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1736 u42 42),(R Z5434 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2574,Z6408,Z2574,Z2574⟩,⟨Z3649,Z7243,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4006 u8 8),(R (R Z7449 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R (R Z4924 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5982 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2835 u127 127),Z6580,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4196 u15 15) u79 79),Z7532,(R Z297 u102 102)⟩,⟨(R u91 Z1391 91),Z5121,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z565,(R Z4386 u102 102),(R Z7709 u104 104),Z565⟩,⟨(R u29 Z1509 29),(R (R (R Z5283 u15 15) u79 79) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,(R (R Z6308 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3452,(R (R Z7015 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z926,(R Z4764 u8 8),Z926,Z926⟩,⟨(R u103 Z1809 103),(R Z5476 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3737,(R Z7308 u88 88),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R (R Z7402 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R Z4799 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1835,Z5579,Z1835,Z1835⟩,⟨(R Z2679 u124 124),(R Z6482 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z173,Z4070,(R (R Z7469 u16 16) u80 80),Z173⟩,⟨Z1216,Z4966,Z1216,Z1216⟩,⟨(R u106 Z2170 106),Z6022,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6620 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4239 u15 15) u79 79),(R Z7608 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1432 60),(R (R (R Z5198 u15 15) u20 20) u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6831 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z607,(R Z4520 u102 102),Z7748,Z607⟩,⟨Z1611,(R Z5342 u20 20),Z1611,Z1611⟩,⟨(R u113 Z2514 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,Z7086,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R (R Z7419 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),(R Z4834 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1867 u104 104),(R Z5723 u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2755,Z6522,Z2755,Z2755⟩⟩,⟨⟨Z189,Z4114,(R (R Z7486 u16 16) u80 80),Z189⟩,⟨Z1311,Z5047,Z1311,Z1311⟩,⟨(R u106 Z2187 106),Z6058,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2978 106),Z6658,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z486,(R Z4292 u20 20),(R (R Z7659 u64 64) u88 88),Z486⟩,⟨(R u29 Z1475 29),(R (R Z5224 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),Z6212,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,Z6864,Z3321,Z3321⟩⟩,⟨⟨(R Z695 u16 16),(R Z4606 u102 102),(R (R Z7802 u64 64) u104 104),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5406 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6380,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,(R Z3980 u8 8),(R (R (R Z7436 u16 16) u80 80) u104 104),Z87⟩,⟨Z1116,(R Z4894 u8 8),Z1116,Z1116⟩,⟨Z1948,Z5956,Z1948,Z1948⟩,⟨Z2787,Z6556,Z2787,Z2787⟩⟩,⟨⟨(R Z268 u8 8),(R Z4154 u102 102),(R Z7509 u88 88),(R Z268 u8 8)⟩,⟨Z1348,(R Z5084 u20 20),Z1348,Z1348⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R u60 Z3055 60),(R Z6712 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z506,Z4347,(R (R Z7684 u64 64) u88 88),Z506⟩,⟨(R u93 Z1497 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6264 u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3382,(R Z6951 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z883,(R Z4741 u8 8),Z883,Z883⟩,⟨(R Z1761 u102 102),Z5441,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3677,(R Z7257 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4016 u8 8) u102 102),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z125 65)⟩,⟨Z1154,(R (R Z4931 u15 15) u79 79),Z1154,Z1154⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨Z2844,Z6588,Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z4203 u15 15) u79 79),(R Z7538 u64 64),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u91 Z1395 91),Z5144,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2260,(R Z6140 u104 104),Z2260,Z2260⟩,⟨Z3158,(R (R Z6787 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z573,Z4406,Z7724,Z573⟩,⟨(R u93 Z1529 93),(R (R Z5303 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6313 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3458,(R (R Z7068 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z931,(R (R (R Z4770 u8 8) u15 15) u79 79),Z931,Z931⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6448 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,Z7313,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R (R Z7406 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1019,(R (R Z4804 u8 8) u102 102),Z1019,Z1019⟩,⟨Z1846,(R Z5608 u102 102),Z1846,Z1846⟩,⟨(R u113 Z2708 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z177,Z4082,(R (R (R Z7473 u16 16) u64 64) u80 80),Z177⟩,⟨(R (R Z1226 u8 8) u20 20),Z4981,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u106 Z2174 106),Z6030,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2893,(R (R Z6628 u64 64) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4248 u15 15) u79 79),(R Z7633 u88 88),(R u1 Z414 1)⟩,⟨(R u91 Z1444 91),(R (R (R Z5204 u15 15) u20 20) u79 79),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3306,Z6843,Z3306,Z3306⟩⟩,⟨⟨(R Z614 u80 80),Z4546,Z7756,(R Z614 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5363 u20 20),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6352,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,(R Z7120 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R Z4854 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R Z5757 u102 102),Z1871,Z1871⟩,⟨Z2764,(R Z6532 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z193,(R (R Z4123 u15 15) u79 79),Z7490,Z193⟩,⟨Z1323,(R (R Z5060 u15 15) u79 79),Z1323,Z1323⟩,⟨Z2198,Z6066,Z2198,Z2198⟩,⟨Z2990,Z6668,Z2990,Z2990⟩⟩,⟨⟨(R u106 Z492 106),(R Z4308 u20 20),(R (R Z7663 u88 88) u104 104),(R u106 Z492 106)⟩,⟨(R u93 Z1485 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6228,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,(R Z6877 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z719 u80 80),(R Z4616 u102 102),(R Z7808 u104 104),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6388,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R (R Z7199 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3986 u8 8) u20 20),(R (R Z7440 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1138,Z4907,Z1138,Z1138⟩,⟨(R u103 Z2019 103),Z5966,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),Z6564,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z281,Z4174,Z7513,Z281⟩,⟨Z1355,Z5096,Z1355,Z1355⟩,⟨Z2237,Z6106,Z2237,Z2237⟩,⟨(R u60 Z3062 60),(R Z6756 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u91 Z541 91),Z4356,Z7692,(R u91 Z541 91)⟩,⟨(R u29 Z1501 29),(R (R (R Z5268 u15 15) u79 79) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6286,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3417,Z6987,Z3417,Z3417⟩⟩,⟨⟨(R Z907 u20 20),(R Z4749 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1788 u39 39),Z5459,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6424,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3691,Z7278,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u8 8),(R (R Z7457 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1186,(R Z4939 u20 20),Z1186,Z1186⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5998 u104 104),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2852,Z6596,Z2852,Z2852⟩⟩,⟨⟨Z329,(R (R Z4212 u15 15) u79 79),(R Z7565 u64 64),Z329⟩,⟨(R u91 Z1405 91),(R Z5160 u102 102),(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u106 Z2270 106),Z6148,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z6791 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z580,Z4426,Z7734,Z580⟩,⟨(R u93 Z1533 93),(R Z5314 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3493,(R (R Z7072 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z936,(R (R (R (R Z4775 u8 8) u15 15) u79 79) u102 102),Z936,Z936⟩,⟨Z1823,Z5517,Z1823,Z1823⟩,⟨(R u60 Z2645 60),(R Z6458 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3763,(R (R Z7335 u88 88) u104 104),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R Z7372 u104 104),(R u1 Z9 1)⟩,⟨(R Z962 u27 27),(R (R Z4784 u8 8) u20 20),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1828,Z5549,Z1828,Z1828⟩,⟨Z2667,(R Z6468 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4052,(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1196 u88 88),(R Z4948 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6008,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2864 u64 64),(R Z6606 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4220 u15 15) u79 79) u102 102),Z7581,(R u103 Z342 103)⟩,⟨(R u91 Z1410 91),Z5181,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u106 Z2279 106),Z6160,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3205,Z6813,Z3205,Z3205⟩⟩,⟨⟨(R Z591 u16 16),(R Z4436 u102 102),(R Z7741 u104 104),(R Z591 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5323 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R (R Z7078 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨Z1030,(R Z4815 u8 8),Z1030,Z1030⟩,⟨Z1854,Z5641,Z1854,Z1854⟩,⟨Z2734,(R Z6502 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z182,(R Z4088 u102 102),(R (R (R Z7478 u16 16) u64 64) u80 80),Z182⟩,⟨(R u93 Z1286 93),Z5007,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2179 106),(R (R Z6044 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2933 113),Z6640,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4270 u20 20),(R (R Z7644 u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1453,(R (R Z5212 u15 15) u79 79),Z1453,Z1453⟩,⟨(R u109 Z2320 109),Z6196,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3314 u127 127),Z6853,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4570,(R Z7774 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5377 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,(R (R Z7151 u64 64) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z1095,(R Z4864 u8 8),Z1095,Z1095⟩,⟨Z1935,(R Z5802 u102 102),Z1935,Z1935⟩,⟨Z2778,Z6542,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z4136,(R Z7500 u64 64),(R u65 Z227 65)⟩,⟨Z1330,(R (R Z5068 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6688 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z499,Z4320,(R Z7673 u88 88),Z499⟩,⟨(R u93 Z1490 93),(R (R (R Z5238 u15 15) u79 79) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),Z6242,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,(R (R Z6936 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4733 u8 8),(R (R Z7816 u64 64) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1733 u42 42),Z5427,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2556 113),(R Z6398 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R (R Z7230 u88 88) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3996 u8 8),(R (R Z7446 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4921 u15 15) u20 20) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5976,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2823 103),Z6574,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z294,(R (R (R Z4192 u15 15) u20 20) u79 79),Z7524,Z294⟩,⟨(R u91 Z1388 91),Z5110,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6780 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),Z4380,(R Z7706 u104 104),(R u91 Z554 91)⟩,⟨(R u29 Z1506 29),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6300 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3434,(R Z7011 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z923,(R Z4757 u8 8),Z923,Z923⟩,⟨(R u103 Z1798 103),Z5469,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),Z6434,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3722,(R (R Z7302 u16 16) u80 80),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨(R u91 Z970 91),(R (R (R Z4790 u8 8) u20 20) u102 102),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1832,Z5573,Z1832,Z1832⟩,⟨(R Z2676 u124 124),(R Z6476 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4063,(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R Z166 u8 8) u20 20)⟩,⟨Z1203,Z4960,Z1203,Z1203⟩,⟨(R u106 Z2164 106),Z6016,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2871,(R Z6614 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4235 u15 15) u79 79),(R Z7597 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1425,(R (R (R Z5194 u15 15) u20 20) u79 79),Z1425,Z1425⟩,⟨(R Z2293 u124 124),Z6172,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3209,(R Z6824 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z601,Z4462,(R Z7745 u104 104),Z601⟩,⟨(R u93 Z1581 93),(R Z5335 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R Z7083 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7416 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),(R Z4827 u8 8),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1864,Z5711,Z1864,Z1864⟩,⟨Z2749,Z6516,Z2749,Z2749⟩⟩,⟨⟨Z186,Z4102,(R (R Z7483 u16 16) u80 80),Z186⟩,⟨(R u93 Z1299 93),(R Z5025 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2184 106),Z6052,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z2950 60),(R Z6650 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z465,(R (R Z4280 u20 20) u102 102),(R (R Z7651 u64 64) u88 88),Z465⟩,⟨(R u29 Z1471 29),(R (R Z5218 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),(R Z6204 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R Z6860 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z692 u16 16),(R Z4600 u102 102),(R Z7797 u104 104),(R Z692 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5385 u20 20) u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6374,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3974 u8 8),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z4872 u8 8) u102 102),Z1108,Z1108⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R Z2784 u102 102),Z6550,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z255,Z4150,(R Z7506 u88 88),Z255⟩,⟨Z1345,(R (R Z5079 u20 20) u102 102),Z1345,Z1345⟩,⟨Z2224,Z6086,Z2224,Z2224⟩,⟨(R u91 Z3045 91),(R Z6698 u64 64),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u106 Z503 106),Z4332,(R Z7678 u88 88),(R u106 Z503 106)⟩,⟨(R u93 Z1494 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6258,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3359,(R (R Z6941 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u8 8),Z7834,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1737 u42 42),Z5437,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2575,Z6410,Z2575,Z2575⟩,⟨Z3651,Z7244,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4008 u8 8),(R (R Z7450 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1148,(R (R Z4926 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u103 Z2029 103),(R Z5984 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2840,Z6582,Z2840,Z2840⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4198 u15 15) u79 79),Z7533,(R Z298 u102 102)⟩,⟨(R u91 Z1392 91),Z5122,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u60 Z2250 60),Z6132,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6784 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z567,(R Z4388 u102 102),(R (R Z7711 u64 64) u104 104),Z567⟩,⟨(R u29 Z1510 29),(R (R Z5298 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2482 u104 104),(R (R Z6309 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3454,Z7017,Z3454,Z3454⟩⟩,⟨⟨Z927,(R Z4766 u8 8),Z927,Z927⟩,⟨(R u103 Z1810 103),(R Z5477 u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2613 113),Z6442,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3739,Z7309,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z24 65)⟩,⟨Z985,(R Z4800 u8 8),Z985,Z985⟩,⟨Z1836,(R Z5599 u102 102),Z1836,Z1836⟩,⟨(R Z2680 u124 124),(R Z6484 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z174,Z4072,(R (R Z7470 u16 16) u80 80),Z174⟩,⟨(R (R Z1222 u8 8) u20 20),Z4969,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u106 Z2171 106),Z6024,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6622 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4240 u15 15) u79 79),(R Z7609 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1440 91),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u102 102),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6178,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6839,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z611,Z4530,Z7749,Z611⟩,⟨(R Z1627 u16 16),(R (R Z5343 u20 20) u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,Z7089,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R (R Z7421 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1042,(R Z4836 u8 8),Z1042,Z1042⟩,⟨Z1868,Z5745,Z1868,Z1868⟩,⟨Z2756,Z6524,Z2756,Z2756⟩⟩,⟨⟨Z190,Z4115,(R (R (R Z7487 u16 16) u64 64) u80 80),Z190⟩,⟨Z1316,(R (R (R Z5057 u15 15) u20 20) u79 79),Z1316,Z1316⟩,⟨(R u106 Z2188 106),Z6060,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨Z488,(R Z4296 u20 20),(R (R Z7660 u88 88) u104 104),Z488⟩,⟨(R u29 Z1478 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2329,Z6216,Z2329,Z2329⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩,⟨⟨Z696,(R Z4608 u102 102),(R Z7803 u104 104),Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5408 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6382,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R (R Z7196 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3982 u8 8) u15 15) u79 79),(R (R Z7437 u16 16) u80 80),Z88⟩,⟨Z1119,(R Z4899 u8 8),Z1119,Z1119⟩,⟨Z1949,Z5958,Z1949,Z1949⟩,⟨Z2791,Z6558,Z2791,Z2791⟩⟩,⟨⟨(R Z270 u8 8),(R Z4156 u102 102),(R Z7510 u88 88),(R Z270 u8 8)⟩,⟨Z1349,Z5089,Z1349,Z1349⟩,⟨Z2232,Z6094,Z2232,Z2232⟩,⟨(R u60 Z3056 60),(R Z6723 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z512,Z4350,(R (R Z7686 u64 64) u88 88),Z512⟩,⟨(R u93 Z1498 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6270,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3384,Z6956,Z3384,Z3384⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4742 u8 8) u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R Z6418 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3679,(R Z7266 u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u8 8),(R (R Z7454 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z4932 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2047,Z5992,Z2047,Z2047⟩,⟨Z2846,Z6590,Z2846,Z2846⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4204 u15 15) u79 79),Z7546,(R (R Z323 u8 8) u39 39)⟩,⟨(R u91 Z1396 91),(R Z5148 u102 102),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u60 Z2261 60),Z6142,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6788 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z574,Z4407,(R Z7726 u64 64),Z574⟩,⟨(R u93 Z1530 93),(R (R Z5305 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6314 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3488,(R (R Z7069 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z932,(R (R (R Z4771 u8 8) u15 15) u79 79),Z932,Z932⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z6452 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,Z7314,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R (R Z7407 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1023,(R Z4808 u8 8),Z1023,Z1023⟩,⟨Z1847,(R Z5619 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z6494,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z178,Z4083,(R (R Z7474 u16 16) u80 80),Z178⟩,⟨(R (R Z1227 u8 8) u20 20),Z4985,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u106 Z2175 106),Z6034,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u49 Z2895 49),Z6630,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4254 u20 20),(R (R Z7635 u88 88) u104 104),(R u65 Z434 65)⟩,⟨(R u91 Z1445 91),(R (R (R Z5206 u15 15) u20 20) u79 79),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2316 109),(R Z6188 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3310,Z6845,Z3310,Z3310⟩⟩,⟨⟨Z615,Z4547,(R Z7769 u104 104),Z615⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5368 u20 20),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6354 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3560,(R Z7127 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z4855 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),(R Z5759 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2769,Z6534,Z2769,Z2769⟩⟩,⟨⟨Z194,(R (R Z4124 u15 15) u79 79),Z7491,Z194⟩,⟨Z1325,(R (R Z5062 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2199,Z6068,Z2199,Z2199⟩,⟨(R u106 Z2991 106),(R Z6672 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4314,(R (R Z7664 u88 88) u104 104),(R u106 Z495 106)⟩,⟨(R u93 Z1486 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z6230 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,Z6918,Z3333,Z3333⟩⟩,⟨⟨(R Z720 u80 80),Z4686,(R Z7809 u104 104),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5421,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6390,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,(R (R Z7200 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3990 u8 8),(R (R Z7442 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1139,Z4911,Z1139,Z1139⟩,⟨(R u103 Z2021 103),Z5968,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2816 103),(R Z6566 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z284,Z4176,Z7515,Z284⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨Z2238,(R (R Z6110 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u60 Z3066 60),Z6759,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z542,Z4362,Z7693,Z542⟩,⟨(R u29 Z1502 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z6293 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3418,Z6994,Z3418,Z3418⟩⟩,⟨⟨Z908,(R (R (R Z4751 u8 8) u15 15) u79 79),Z908,Z908⟩,⟨Z1789,Z5460,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6426,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3694,(R Z7291 u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u8 8),(R (R Z7458 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1187,(R Z4941 u20 20),Z1187,Z1187⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6000 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2853,(R Z6598 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4213 u15 15) u79 79),(R (R Z7570 u88 88) u104 104),(R u103 Z330 103)⟩,⟨(R u91 Z1406 91),(R Z5161 u102 102),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u106 Z2272 106),Z6152,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3183 u61 61),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z585,Z4428,Z7735,Z585⟩,⟨(R u93 Z1534 93),(R Z5317 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R (R (R Z4778 u8 8) u15 15) u79 79),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1824,Z5532,Z1824,Z1824⟩,⟨(R Z2651 u20 20),(R Z6460 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3764,(R (R Z7342 u64 64) u88 88),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39455 ok39455)
