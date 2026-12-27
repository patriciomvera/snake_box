import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s33775 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966986424372) (lf 1099005860212703280) (lf 57349)) (node (lf 352291) (lf 8264925054926368129048) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 1130485978969063432) (lf 13490512007) (lf 13490512007)) (node (lf 7315742765) (lf 1130534363923857512) (lf 7315742765) (lf 7315742765))) (node (node (lf 1188963496369373188) (lf 900806791725080606) (lf 9003083094431732973676) (lf 1188963496369373188)) (node (lf 59926672416805) (lf 8855301932278463594524) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096333) (lf 85221681004558) (lf 7584096333) (lf 7584096333)) (node (lf 974951) (lf 90169349013516) (lf 974951) (lf 974951))) (node (node (lf 9731956871) (lf 963880284506996808) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 94569274900524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 16846094424) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 101165136543766) (lf 3277077) (lf 3277077))) (node (node (lf 14429642899) (lf 11678122030) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 7084360467899201519662) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 138004279394352) (lf 7852630117) (lf 7852630117)) (node (lf 3359063) (lf 17181474884) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597579) (lf 774702701744513048) (lf 8560262128882793775160) (lf 1597579)) (node (lf 125906229469349) (lf 10201169944) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 1044920334828765192) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999))) (node (node (lf 110512261111941) (lf 1597608) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763625100) (lf 900812295054622750) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254295) (lf 1130493676355878932) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338862825560) (lf 8707691942095406694412) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 9731948684) (lf 702645114417414168) (lf 9731948684) (lf 9731948684)) (node (lf 16577257623) (lf 963875884648546368) (lf 16577257623) (lf 16577257623)) (node (lf 761885) (lf 137999715532836) (lf 761885) (lf 761885)) (node (lf 3178789) (lf 1153049058022850582) (lf 3178789) (lf 3178789))) (node (node (lf 48932092846089) (lf 1008916277358231624) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228243487) (lf 117659421818926) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041038983332) (lf 1071957876786708536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309923) (lf 134155988795496) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10000343173) (lf 1080953530968047640) (lf 9002902928456405270596) (lf 10000343173)) (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 119310502109321) (lf 10403020812) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856913457) (lf 7305658325498614562824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 1008900885470511148) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 7379481342685233922078) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 738675561106538518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1720439936224313406) (lf 9003074035555431710734) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 29139004497941) (lf 864776900026302492) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 1080987067146436704) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1130537657895387172) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 127554489745446) (lf 3244337) (lf 3244337))) (node (node (lf 972878684850667656) (lf 702645109854011416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 141300197728441) (lf 1080962874132234292) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 1130534361507938372) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 7231952429390097743908) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764852231) (lf 107212853313564) (lf 8707908146763358076998) (lf 4764852231)) (node (lf 1044928033423917192) (lf 94568469331996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315496973) (lf 1044920335097200652) (lf 7315496973) (lf 7315496973)) (node (lf 7986913395) (lf 8560181037701221892104) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293082253) (lf 963869287243235380) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 900806791993557022) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 11007123492) (lf 123709622509769) (lf 123709622509769)) (node (lf 3350935) (lf 891794094777827348) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 105564391735360) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 1130533259983028262) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 107764488110136) (lf 3260741) (lf 3260741))) (node (node (lf 846763051944411276) (lf 864783497632940056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953832472922519257092) (lf 1080973869248512072) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789159081) (lf 1130537660177088582) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408255) (lf 140749836845104) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964250185800) (lf 1099009158747635760) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 810731500911099928) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1130493675550572552) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 1099009161364930670) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1188989885655097350) (lf 10603749406) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 90673421238057828838834188) (lf 10469605404) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 184725470281800) (lf 972862741193359374) (lf 184725470281800) (lf 184725470281800)) (node (lf 16577781975) (lf 118756651761676) (lf 16577781975) (lf 16577781975))) (node (node (lf 96217938911371) (lf 1335372) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 95668786528302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 16846258284) (lf 1728715) (lf 1728715)) (node (lf 3277079) (lf 127553416003606) (lf 3277079) (lf 3277079))) (node (node (lf 14429642887) (lf 98965710798900) (lf 14429642887) (lf 14429642887)) (node (lf 499757) (lf 7379562416274619760686) (lf 499757) (lf 499757)) (node (lf 7852564517) (lf 134150821412912) (lf 7852564517) (lf 7852564517)) (node (lf 3391835) (lf 130855172161606) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 783709902542848024) (lf 1153040264211398712) (lf 1089541)) (node (lf 6641602578041397330052) (lf 117657945423896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 1071941932593037320) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192090799) (lf 90169080578056) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 110512261243017) (lf 878297596391964716) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189316623) (lf 1008898686111711262) (lf 26941189316623) (lf 26941189316623)) (node (lf 103366625961301253300994070) (lf 1130504671472320532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 9003074034455920082956) (lf 2056435) (lf 2056435))) (node (node (lf 1543675923) (lf 783709907710230552) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 13423149128) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510338135) (lf 1130511269615927332) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 108862657576996) (lf 3309861) (lf 3309861))) (node (node (lf 119307280507029) (lf 131951059927116) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575599) (lf 8855446057362144362542) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 1130538758749208632) (lf 7047274567) (lf 7047274567)) (node (lf 3309929) (lf 135255768875116) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 92369916755996) (lf 8707836088069808390212) (lf 11074117765)) (node (lf 101716168335525) (lf 810740302372831260) (lf 101716168335525) (lf 101716168335525)) (node (lf 972888033719779464) (lf 747682759690207244) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194609) (lf 1071931485487235080) (lf 7584194609) (lf 7584194609))) (node (node (lf 1155085) (lf 900815593925050414) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 7084360459103108497438) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 882790749182656534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248813248) (lf 9932505108) (lf 17248813248) (lf 17248813248))) (node (node (lf 99516071190675) (lf 92369581113374) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973658265) (lf 7895990184446622285868) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709958095064) (lf 91269867372582) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 135251071254566) (lf 3424565) (lf 3424565))) (node (node (lf 1286299) (lf 6346391613663047041048) (lf 1286299) (lf 1286299)) (node (lf 140750441922744) (lf 8855401024664405458996) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 1130538759554515012) (lf 16577781927) (lf 16577781927)) (node (lf 3449251) (lf 8707908128071660404772) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 1008895937198424092) (lf 8707908156658962727000) (lf 9597689991)) (node (lf 1400875) (lf 7379481341585722294300) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 1071941932861472780) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 8560262102494514708488) (lf 16577880275) (lf 16577880275))) (node (node (lf 774698310208405636) (lf 12886237248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864357) (lf 8855337962174994251806) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159866687688) (lf 1269808) (lf 123159866687688) (lf 123159866687688)) (node (lf 3547567) (lf 9002839851673342902292) (lf 3547567) (lf 3547567))) (node (node (lf 10256777027746147745798) (lf 117659019640918) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 1107976778201088038) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 129754720993336) (lf 3211591) (lf 3211591))) (node (node (lf 1302559) (lf 1008898685709058072) (lf 1302559) (lf 1302559)) (node (lf 125357748953282) (lf 14362001484) (lf 125357748953282) (lf 125357748953282)) (node (lf 1049465172316979368) (lf 140754334302278) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539327) (lf 1071964470836232240) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 117660831580246) (lf 7305793459875714990136) (lf 1335429)) (node (lf 10773348927599370608674) (lf 864774696439644184) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 40136939708425) (lf 137997836484616) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 1130538762775740532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110510650499207) (lf 94569275613228) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460010125) (lf 117658213859356) (lf 103915460010125) (lf 103915460010125)) (node (lf 12470512451469747699730) (lf 1130534357884059662) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913337) (lf 134149814779916) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671480967) (lf 131954482479180) (lf 10671480967) (lf 10671480967)) (node (lf 16577454265) (lf 864790095776448564) (lf 16577454265) (lf 16577454265)) (node (lf 1663131) (lf 16510050422) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 17181098006) (lf 3473693) (lf 3473693))) (node (node (lf 31337759301653) (lf 900825488254632000) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 17181925424) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 900803493190197272) (lf 8781713129760258621496) (lf 4630585349)) (node (lf 1368103) (lf 756691609286066204) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1107970729612066824) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 108860778528776) (lf 16040943791) (lf 16040943791))) (node (node (lf 7379454317793297612932) (lf 900814488306475052) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 96218744414351) (lf 7084324430306089467934) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748119) (lf 972862741596012564) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914994659388) (lf 108861181181966) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 12013707411) (lf 83572548010008) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 1376332) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054815) (lf 1130522264732368932) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 134151425392676) (lf 3227943) (lf 3227943))) (node (node (lf 101715094446217) (lf 1080981567977685078) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 7896071253637961613364) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 1130512371275055172) (lf 7449927719) (lf 7449927719)) (node (lf 3309933) (lf 135256305746036) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221798021) (lf 878297595318222876) (lf 8707908145663846449220) (lf 13221798021)) (node (lf 128105521160359) (lf 11275567132) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 828747552983023628) (lf 1663051) (lf 1663051)) (node (lf 141303419363565) (lf 7305793433487435923464) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 42334217805837) (lf 1008901984982138926) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 1044920335768289302) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 127553281785876) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190661) (lf 864777999537930270) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 7379508371979579588652) (lf 499739) (lf 499739)) (node (lf 843877) (lf 1130511269750145062) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 13288128560) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 711652309108768792) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 12885524544) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 1130522267014070342) (lf 7584161865) (lf 7584161865)) (node (lf 3391869) (lf 9002839861568947552294) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 9003074076237361938520) (lf 10134610055)) (node (lf 11611234443) (lf 98966515908636) (lf 11611234443) (lf 11611234443)) (node (lf 130856783528134) (lf 1107970729880502284) (lf 130856783528134) (lf 130856783528134)) (node (lf 958579) (lf 8707908112678497615880) (lf 958579) (lf 958579))) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 123155906297886) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 13153894427) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 9002902902068126203924) (lf 3293449) (lf 3293449))) (node (node (lf 87421443301511) (lf 864785696119324716) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056363) (lf 963864884029259820) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 138001057775664) (lf 1990851) (lf 1990851)) (node (lf 3293515) (lf 17181376568) (lf 3293515) (lf 3293515))) (node (node (lf 86441664369572064459407374) (lf 7379472332187444281368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125357547602052) (lf 1080987063388209228) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960523) (lf 1130534362850115672) (lf 7449960523) (lf 7449960523)) (node (lf 85771571191836) (lf 1062958370958917680) (lf 85771571191836) (lf 85771571191836))))) (node (node (node (node (lf 1335431) (lf 702645109250031640) (lf 9002893914660080746552) (lf 1335431)) (node (lf 99517413531813) (lf 8855301930079440338968) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745223) (lf 1130511267736879112) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080994218402152620) (lf 7231754255613330292744) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84122371432581) (lf 98967322124340) (lf 84122371432581) (lf 84122371432581)) (node (lf 846771849111306380) (lf 774711505488019486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089988771729391762) (lf 698140415546802196) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852597337) (lf 9002749775282748817420) (lf 7852597337) (lf 7852597337))) (node (node (lf 79724190736521) (lf 15033172035) (lf 79724190736521) (lf 79724190736521)) (node (lf 12013854871) (lf 963869287578779700) (lf 12013854871) (lf 12013854871)) (node (lf 794717) (lf 2097403) (lf 794717) (lf 794717)) (node (lf 3408159) (lf 1098960780235505686) (lf 3408159) (lf 3408159))) (node (node (lf 48932092846103) (lf 1080969473349779520) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 8855337970971087274030) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1130512370469748792) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 135254426697816) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 1153055657374416952) (lf 2483200005)) (node (lf 1324114368157466630) (lf 7084261378811794538524) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107668906183) (lf 698136016963354636) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946281) (lf 130851011411976) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1006739467) (lf 11543085091) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 7895981169550786134046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415255) (lf 1130537656821645332) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652382) (lf 135249460641806) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7748434236364146507923) (lf 92369446895644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 14362673238) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 1130533259848810532) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 101166210285606) (lf 3375405) (lf 3375405))) (node (node (lf 828746454143238280) (lf 6420169582758764707864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047702576) (lf 8855337974269622157364) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 1130531062973005892) (lf 16040927463) (lf 16040927463)) (node (lf 3309935) (lf 1153012775078117412) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2617319431) (lf 864776894858919964) (lf 9003074065242245660740) (lf 2617319431)) (node (lf 128104447385737) (lf 6641602571436743295004) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 891797947766325260) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507124990184) (lf 9002893888271801679880) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 95117487743115) (lf 900818892459933748) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308936883) (lf 105563719991326) (lf 16308936883) (lf 16308936883)) (node (lf 6510288969) (lf 1130537656955863062) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 135249863294996) (lf 3227907) (lf 3227907))) (node (node (lf 810733705035423890) (lf 1080950781652107294) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 1892581) (lf 1130522264866586662) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 15972810800) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606860) (lf 8855148807692109463576) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663171) (lf 131954281152576) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 1130533262130511942) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506557) (lf 8707908129171172032550) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13355901063) (lf 810734798842003486) (lf 1153051262549065832) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 864776895462899740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783495310) (lf 10403037198) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443654324) (lf 8781713103371979554824) (lf 16443654324) (lf 16443654324))) (node (node (lf 87420906365067) (lf 109964249628744) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025317) (lf 783720904437121068) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 13288824902) (lf 1810643) (lf 1810643)) (node (lf 3244301) (lf 8781713109969049321492) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879239) (lf 1080958478233501740) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575925) (lf 123156845821996) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 138001997414448) (lf 7315726437) (lf 7315726437)) (node (lf 3244369) (lf 129755526299716) (lf 3244369) (lf 3244369))) (node (node (lf 999903581552459918) (lf 8855211858086892765208) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736542807803314182) (lf 698134917183275016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 140751985139800) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 94568939913260) (lf 1062968266563715120) (lf 94568939913260) (lf 94568939913260)))))) (node (node (node (node (node (lf 90117) (lf 107214464483380) (lf 140753058463792) (lf 90117)) (node (lf 417827) (lf 8855220865286147522584) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 10402988040) (lf 15503909063) (lf 15503909063)) (node (lf 7584194661) (lf 1071986464089030764) (lf 7584194661) (lf 7584194661))) (node (node (lf 9740205143286557491204) (lf 900827138461597726) (lf 1153056760912593012) (lf 9740205143286557491204)) (node (lf 59926672416781) (lf 900805692481929244) (lf 59926672416781) (lf 59926672416781)) (node (lf 7584096329) (lf 882790748645785614) (lf 7584096329) (lf 7584096329)) (node (lf 974935) (lf 9395634188) (lf 974935) (lf 974935))) (node (node (lf 96217938927759) (lf 1080973869248479267) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 1008900885806055468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 15570526312) (lf 1827019) (lf 1827019)) (node (lf 3293461) (lf 107762206408726) (lf 3293461) (lf 3293461))) (node (node (lf 10671546503) (lf 963865987433283630) (lf 10671546503) (lf 10671546503)) (node (lf 4094074909) (lf 7379508373079091216430) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 129752774836272) (lf 7315693637) (lf 7315693637)) (node (lf 3424599) (lf 118760544075846) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 774708756306296856) (lf 8707836081472738623544) (lf 1335443)) (node (lf 125905424130181) (lf 963853888912982040) (lf 125905424130181) (lf 125905424130181)) (node (lf 4899512329) (lf 1130531058946473992) (lf 4899512329) (lf 4899512329)) (node (lf 7584210991) (lf 82472499068936) (lf 7584210991) (lf 7584210991))) (node (node (lf 92919001391241) (lf 123156577386531) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 92369580556318) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 747682760227078164) (lf 65426781003799) (lf 65426781003799)) (node (lf 1693418338862694456) (lf 9002839847275296391180) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 9731948680) (lf 711652313672171544) (lf 9731948680) (lf 9731948680)) (node (lf 855785096216887446) (lf 1008911880922333248) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101304989) (lf 828752501791981604) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 8781713111068560949270) (lf 3195173) (lf 3195173))) (node (node (lf 10330573028832560988180) (lf 1080973871396290632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516143) (lf 123156980039726) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1130534360702631992) (lf 1892455) (lf 1892455)) (node (lf 3178857) (lf 135255500439656) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074084997) (lf 1080971123154092056) (lf 9076689904751377694788) (lf 11074084997)) (node (lf 11745419399) (lf 8264852999531353325596) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 16845471756) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210993) (lf 882780298319101960) (lf 7584210993) (lf 7584210993))) (node (node (lf 11476787339) (lf 1080958479508570156) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 95668115193886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 747682760361295894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419248833) (lf 82473304375316) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 29139004465157) (lf 900805697045331996) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416524441) (lf 6641611587432091074604) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348696) (lf 1107975678689460260) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162419) (lf 129753513033766) (lf 3162419) (lf 3162419))) (node (node (lf 972878684850651272) (lf 85772107743256) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115624304824) (lf 117659824472116) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 1098986071620747332) (lf 16040911047) (lf 16040911047)) (node (lf 3375481) (lf 9002839860469435924516) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617434119) (lf 10940022812) (lf 9003056051943247773766) (lf 2617434119)) (node (lf 8560118005452542083208) (lf 7895981168451274506268) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 1130531059214909452) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 8707754990291166740488) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049477) (lf 1008905283517022260) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579221) (lf 109961766567966) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509721) (lf 16845668388) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 1044916484390125588) (lf 3449251) (lf 3449251))) (node (node (lf 17044108140563) (lf 109962438246472) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 1071947981182058534) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 108863999754296) (lf 3293509) (lf 3293509))) (node (node (lf 990878240020267148) (lf 900812294651969560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 117661166649416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 1107994370387132486) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3441023) (lf 972885277557686320) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 10939924556) (lf 1108016358136594480) (lf 1106053)) (node (lf 1466531) (lf 98966247473176) (lf 1466531) (lf 1466531)) (node (lf 4899528773) (lf 747682759421771784) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 1130537662861443182) (lf 7315693645) (lf 7315693645))) (node (node (lf 1188989885655097348) (lf 13087522846) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 95119232770189) (lf 963856087936237596) (lf 95119232770189) (lf 95119232770189)) (node (lf 184725470445644) (lf 1044920335231418382) (lf 184725470445644) (lf 184725470445644)) (node (lf 135805928259798) (lf 127552744914956) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671480971) (lf 622659) (lf 10671480971) (lf 10671480971)) (node (lf 12416606375) (lf 11678318638) (lf 12416606375) (lf 12416606375)) (node (lf 2056403) (lf 15973179502) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 129752439291926) (lf 3424537) (lf 3424537))) (node (node (lf 7895918115861830975622) (lf 12080775220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499741) (lf 864786791067549742) (lf 499741) (lf 499741)) (node (lf 6778560549) (lf 138005084799024) (lf 6778560549) (lf 6778560549)) (node (lf 3440987) (lf 134153707094086) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 810731499300347928) (lf 9003056044246666379320) (lf 872488965)) (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 1130534357481406472) (lf 7047159881) (lf 7047159881)) (node (lf 16175194343) (lf 9127198728) (lf 16175194343) (lf 16175194343))) (node (node (lf 6198790635083801870468) (lf 810742501865848876) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060967) (lf 1080956280149770270) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038939215151126) (lf 882790749048438804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 91268994875406) (lf 2056427) (lf 2056427))) (node (node (lf 3422724115) (lf 810731505474502680) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287171734) (lf 963880282695057480) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 794719) (lf 891802896575283236) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 118758262374436) (lf 3326245) (lf 3326245))) (node (node (lf 101715094462601) (lf 14362476630) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 7379562419573154644020) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 140749837656120) (lf 7047274535) (lf 7047274535)) (node (lf 3342697) (lf 17181802604) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221601413) (lf 774708756574732316) (lf 8781623064364780814404) (lf 13221601413)) (node (lf 92919941079177) (lf 864783497901375516) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 1130494775330652172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161841) (lf 1098953083654111240) (lf 7584161841) (lf 7584161841))) (node (node (lf 42333143932939) (lf 900827139535339566) (lf 42333143932939) (lf 42333143932939)) (node (lf 62126769446957) (lf 7379508364282998194206) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 1130511268676403222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303352131776) (lf 101165002326036) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99516339626131) (lf 774706006990356510) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288604825) (lf 8264925065921484406828) (lf 106115288604825) (lf 106115288604825)) (node (lf 140752589668572) (lf 137999849750566) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 17181229094) (lf 3359035) (lf 3359035))) (node (node (lf 1302683) (lf 6420178589958019465240) (lf 1302683) (lf 1302683)) (node (lf 140750441906360) (lf 900825483691229248) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 140750642962500) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 8781695104366632828964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 1080953531236483100) (lf 9003056061838852423768) (lf 10134560903)) (node (lf 3154485291) (lf 95667980976156) (lf 3154485291) (lf 3154485291)) (node (lf 16040681615) (lf 1130534357749841932) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 8707836055084459556872) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907479523466) (lf 12885450816) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325255864341) (lf 10603823134) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687640) (lf 2056240) (lf 123159866687640) (lf 123159866687640)) (node (lf 3178761) (lf 7969876226739257507860) (lf 3178761) (lf 3178761))) (node (node (lf 87421443301523) (lf 131952670802032) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466523) (lf 8265042159511796252716) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 1130538757541249062) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 130854232637496) (lf 3227975) (lf 3227975))) (node (node (lf 10551960965571011592206) (lf 6420241640352802766872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 109964384813188) (lf 15033172044) (lf 109964384813188) (lf 109964384813188)) (node (lf 1080992019110232232) (lf 1044953871208480856) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 89620399390744) (lf 1098986069003108400) (lf 89620399390744) (lf 89620399390744))))) (node (node (node (node (lf 1597573) (lf 131952335257712) (lf 7969876246530466807864) (lf 1597573)) (node (lf 10773348923200854310916) (lf 105563317338136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286983) (lf 828747552714588168) (lf 5973286983) (lf 5973286983)) (node (lf 132507057823917) (lf 140753864188020) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 92919001325703) (lf 107213927809068) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884133) (lf 123155772080156) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 1098963530759962638) (lf 16309215443) (lf 16309215443)) (node (lf 7986815065) (lf 135249326424076) (lf 7986815065) (lf 7986815065))) (node (node (lf 11745222791) (lf 14362632278) (lf 11745222791) (lf 11745222791)) (node (lf 12416508055) (lf 900818892795478068) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956932425629850) (lf 16846340214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 7305658333195195957270) (lf 3490077) (lf 3490077))) (node (node (lf 48929945346069) (lf 105562780565568) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 900815588086579246) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 882806692436803640) (lf 15638241445) (lf 15638241445)) (node (lf 3375457) (lf 129756868477016) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 900827138058944536) (lf 9003074058645175894072) (lf 1409392645)) (node (lf 1324083581831888902) (lf 6346391615862070296604) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 119310502125765) (lf 1130538755527983112) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 118756383326216) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767399558) (lf 900827139401121836) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384971431) (lf 7379472335485979164702) (lf 131403384971431) (lf 131403384971431)) (node (lf 122610110881991) (lf 1044920335634071572) (lf 122610110881991) (lf 122610110881991)) (node (lf 208914457788476) (lf 127552879132686) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 14161191059) (lf 10201727000) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 117659019165772) (lf 4362543157) (lf 4362543157)) (node (lf 778271) (lf 1044925283906158628) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 135250937036836) (lf 3309863) (lf 3309863))) (node (node (lf 119307280490633) (lf 5829873772398985314328) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 900818886621462580) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 972885282054144068) (lf 7986798663) (lf 7986798663)) (node (lf 3162479) (lf 17181868148) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1105927) (lf 810737553593761820) (lf 9003056050843736145988) (lf 1105927)) (node (lf 128104447402121) (lf 963862689703706652) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328511995280900106) (lf 1130504670935449612) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 141303419363561) (lf 7969876220142187741192) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887652997285959254020) (lf 1080959579020197934) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11289920812058490978322) (lf 8855247890182446678046) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5973401673) (lf 1130533258909286422) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626117) (lf 900806796556959774) (lf 99516339626117) (lf 99516339626117)) (node (lf 516123) (lf 810742496027377708) (lf 516123) (lf 516123)) (node (lf 876645) (lf 891803996086911014) (lf 876645) (lf 876645)) (node (lf 3408193) (lf 14496235568) (lf 3408193) (lf 3408193))) (node (node (lf 10478020865789331144716) (lf 86871619387416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 680003) (lf 1008911876090331200) (lf 680003) (lf 680003)) (node (lf 13282160193960349040712) (lf 1044943975603830854) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3416479) (lf 1153022670817132582) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208351879) (lf 878296495940796446) (lf 9076897081329353392216) (lf 11208351879)) (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 122059348295822) (lf 1130538755796418572) (lf 122059348295822) (lf 122059348295822)) (node (lf 958517) (lf 9003056017858387312648) (lf 958517) (lf 958517))) (node (node (lf 25840603750411) (lf 1080969471201927232) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573477) (lf 131951999451166) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 13154607172) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 8560262109091584475156) (lf 3326217) (lf 3326217))) (node (node (lf 10671562903) (lf 900814493138354220) (lf 10671562903) (lf 10671562903)) (node (lf 2056347) (lf 1008900880974053420) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 107762541953072) (lf 1990819) (lf 1990819)) (node (lf 3457357) (lf 108864805060676) (lf 3457357) (lf 3457357))) (node (node (lf 855771350710796430) (lf 774702703892070424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1130537661385048152) (lf 16040960235) (lf 16040960235)) (node (lf 107212853870620) (lf 1071965570347876400) (lf 107212853870620) (lf 107212853870620))))) (node (node (node (node (lf 1597575) (lf 711652308504789016) (lf 1153029269094957112) (lf 1597575)) (node (lf 95119098552453) (lf 900803493458673688) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 1130512367248523272) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957302050988) (lf 81372987424776) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 92918464454789) (lf 98967321337908) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 783718704742776862) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 9932333076) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 972854491231944716) (lf 7852597305) (lf 7852597305))) (node (node (lf 79724123619464) (lf 15033983072) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577355943) (lf 1008905283852566580) (lf 16577355943) (lf 16577355943)) (node (lf 6510321693) (lf 747687708499165220) (lf 6510321693) (lf 6510321693)) (node (lf 3440927) (lf 140747555078166) (lf 3440927) (lf 3440927))) (node (node (lf 31337759285257) (lf 109960827076680) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 11677564974) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 972878684984377400) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 17181638744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 963853888912908312) (lf 1153056756886061112) (lf 4630683653)) (node (lf 11745435815) (lf 7379409283991684235292) (lf 11745435815) (lf 11745435815)) (node (lf 119310502125705) (lf 698139315498287116) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211053) (lf 134149546344456) (lf 7584211053) (lf 7584211053))) (node (node (lf 5033287691) (lf 11544059948) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260774) (lf 8264916051025648255006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 140747891441684) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640652350) (lf 17181032462) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1220629) (lf 774704907478728732) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 15033761888) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 1071946881670430756) (lf 1827031) (lf 1827031)) (node (lf 3457325) (lf 107763280150566) (lf 3457325) (lf 3457325))) (node (node (lf 972861642219094152) (lf 6641530511643681980440) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047669808) (lf 12080218164) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 1062957274601717828) (lf 16577798375) (lf 16577798375)) (node (lf 3342703) (lf 972867685371478052) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4764803079) (lf 900809546141335580) (lf 8560262136579375169606) (lf 4764803079)) (node (lf 128105521160329) (lf 7084324429206577840156) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241755205) (lf 1130512367516958732) (lf 6241755205) (lf 6241755205)) (node (lf 140753663541484) (lf 9076680864566774104072) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293049483) (lf 12080021539) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466515) (lf 7896071241543333707806) (lf 1466515) (lf 1466515)) (node (lf 53332287234073) (lf 1107970730551590934) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 17181081620) (lf 3260675) (lf 3260675))) (node (node (lf 810731505810817156) (lf 94569275457580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548459) (lf 8855247897879028072492) (lf 1548459) (lf 1548459)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 16375513136) (lf 3178821) (lf 3178821))) (node (node (lf 85837127663780156267462668) (lf 774711505085366296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 8855401031261475225664) (lf 1728707) (lf 1728707)) (node (lf 132506789388489) (lf 1071965573368102982) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539325) (lf 882806686598234160) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13356032135) (lf 864780749256523806) (lf 9076897090125446414440) (lf 13356032135)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 16845488142) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 134706416615604) (lf 1153051256106614792) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 96216999387275) (lf 13422362659) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 810742502201393196) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 16845946950) (lf 1810635) (lf 1810635)) (node (lf 3162383) (lf 9003074038853966594068) (lf 3162383) (lf 3162383))) (node (node (lf 14429659287) (lf 810743600102408238) (lf 14429659287) (lf 14429659287)) (node (lf 4362575917) (lf 131952938975276) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 118757658394672) (lf 7852597349) (lf 7852597349)) (node (lf 3293521) (lf 130855037943876) (lf 3293521) (lf 3293521))) (node (node (lf 8191210140077751713934) (lf 6641611576436974796824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 1130480481410842632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1062977065811017832) (lf 1941613) (lf 1941613)) (node (lf 107213927612460) (lf 140751984590896) (lf 107213927612460) (lf 107213927612460)))))) (node (node (node (node (node (lf 90119) (lf 105564056191040) (lf 1099008059235991600) (lf 90119)) (node (lf 1351843) (lf 7084360455804573614104) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 16845438984) (lf 14430036103) (lf 14430036103)) (node (lf 7584194637) (lf 1130534364192292972) (lf 7584194637) (lf 7584194637))) (node (node (lf 1188989884648439812) (lf 107212987531294) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926403915789) (lf 109961632350236) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890715720) (lf 1130511268139532302) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 7986798679) (lf 107761535320076) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671497359) (lf 1080973872671359048) (lf 10671497359) (lf 10671497359)) (node (lf 9002839869819446395028) (lf 1080958479844114476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 16846225512) (lf 2056415) (lf 2056415)) (node (lf 3162391) (lf 108861718052886) (lf 3162391) (lf 3162391))) (node (node (lf 118208171532423) (lf 864790094165835828) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 810743595539005486) (lf 499765) (lf 499765)) (node (lf 7315693605) (lf 138004547862576) (lf 7315693605) (lf 7315693605)) (node (lf 3490135) (lf 127556637229126) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 783709901133471768) (lf 9002983986652628320312) (lf 1597587)) (node (lf 99517413499013) (lf 1008889885857775640) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 1062934733338279944) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143666995246) (lf 6124994647185017716744) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 110511187435657) (lf 131952670957680) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189349415) (lf 11275583518) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426780905495) (lf 1130494775867523092) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338057388088) (lf 7969876222341210996748) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 9731932296) (lf 92369178460184) (lf 9731932296) (lf 9731932296)) (node (lf 1107989974287270054) (lf 1080969474960392256) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15034196124) (lf 1130504672546062372) (lf 15034196124) (lf 15034196124)) (node (lf 3227941) (lf 11006246948) (lf 3227941) (lf 3227941))) (node (node (lf 10330573028832560971784) (lf 1179724) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516127) (lf 131953073193006) (lf 516127) (lf 516127)) (node (lf 7449944167) (lf 1098979474550980664) (lf 7449944167) (lf 7449944167)) (node (lf 3211625) (lf 17181769832) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221568645) (lf 734173611149213724) (lf 1153030369411907652) (lf 13221568645)) (node (lf 15503581351) (lf 8855148809891132719132) (lf 15503581351) (lf 15503581351)) (node (lf 128107668906121) (lf 738675560435449868) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584194665) (lf 972852292208689160) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624270987) (lf 810743601377476654) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 8264925058224903012382) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 85222217875478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248944352) (lf 90169885884436) (lf 17248944352) (lf 17248944352))) (node (node (lf 10182836929063844724740) (lf 10470162460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288703145) (lf 7084333445201925619756) (lf 106115288703145) (lf 106115288703145)) (node (lf 141302345490649) (lf 1130538757407031332) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309875) (lf 130853024677926) (lf 3309875) (lf 3309875))) (node (node (lf 237595) (lf 8264843990133075312664) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 123157382692916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015)) (node (lf 3408249) (lf 9002893903664964468772) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 1153049061244076102) (lf 4764917767)) (node (lf 1044936279962468488) (lf 8855211860285916020764) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939107644646129676) (lf 1062934733606715404) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 9002902895471056437256) (lf 16577896691) (lf 16577896691))) (node (node (lf 6346382602072256233604) (lf 1080962877555081268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 7896107270340352737310) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441666201) (lf 11141341222) (lf 119311441666201) (lf 119311441666201)) (node (lf 3482023) (lf 1062930883168043028) (lf 3482023) (lf 3482023))) (node (node (lf 17044108140551) (lf 11275468876) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564827) (lf 8855301941074556616748) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 1098969578946330662) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 118759604551736) (lf 3342661) (lf 3342661))) (node (node (lf 990895282651873428) (lf 92369177903128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 123158724870216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110461608) (lf 1130538759688732742) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473791) (lf 1044942872669356080) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 13087408204) (lf 140753863868464) (lf 1138821)) (node (lf 1351717) (lf 7896017195049270280216) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 1130494775062216712) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315497005) (lf 1108016360619688046) (lf 7315497005) (lf 7315497005))) (node (node (lf 84122371432583) (lf 963857187447791646) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 1008892084881031196) (lf 130303739125925) (lf 130303739125925)) (node (lf 184725470445640) (lf 1130531059349127182) (lf 184725470445640) (lf 184725470445640)) (node (lf 7986913385) (lf 129751768203276) (lf 7986913385) (lf 7986913385))) (node (node (lf 11745222795) (lf 1597516) (lf 11745222795) (lf 11745222795)) (node (lf 12416606359) (lf 963865989043896366) (lf 12416606359) (lf 12416606359)) (node (lf 1728667) (lf 16846274670) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 130851950936086) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 1008905282241953844) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 138005219033136) (lf 15906709733) (lf 15906709733)) (node (lf 3490139) (lf 135253218738246) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 810737553325326360) (lf 9076843020541638803512) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 131951596797976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286921) (lf 1098963530357309448) (lf 5973286921) (lf 5973286921)) (node (lf 132507192058031) (lf 101164197019656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7379382255801213173892) (lf 864785697394393132) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060943) (lf 6420241643651337650206) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038389123694614) (lf 1130511268542185492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 208914994790492) (lf 9529851918) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 3422740499) (lf 864774701003046936) (lf 3422740499) (lf 3422740499)) (node (lf 1107989973884518550) (lf 1008916278968844360) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510338079) (lf 1130512369127571492) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 127554355527716) (lf 3162407) (lf 3162407))) (node (node (lf 119307280507017) (lf 15033565280) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564847) (lf 864790089602433076) (lf 1564847) (lf 1564847)) (node (lf 7986864231) (lf 140754334187576) (lf 7986864231) (lf 7986864231)) (node (lf 3195245) (lf 135255903092846) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074183301) (lf 783715955829489692) (lf 9002983993249698086980) (lf 11074183301)) (node (lf 128104447402149) (lf 900812294920405020) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296258696) (lf 85221546786828) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13577312605488510992432) (lf 140746615554056) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42333143932933) (lf 95668450983982) (lf 42333143932933) (lf 42333143932933)) (node (lf 1369155862660497452) (lf 810734799445983262) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1777753) (lf 891797948437413910) (lf 1777753) (lf 1777753)) (node (lf 141303352131776) (lf 108861583835156) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86321931657349) (lf 783713206245113886) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845361676440) (lf 8855220876281263800364) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 140752589668568) (lf 1130504672680280102) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 12348489776) (lf 3391803) (lf 3391803))) (node (node (lf 1269907) (lf 6641539518842936737816) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 140754334285892) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 1153055656032239652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 1080949679992627228) (lf 9076843038133824847960) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 7895990175650529263644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966907023) (lf 1098963530625744908) (lf 14966907023) (lf 14966907023)) (node (lf 9224480056519836713138) (lf 9002983960264349253640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 13087801408) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 1008893184392658974) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311374549144) (lf 12349300792) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211529) (lf 9002893894868871446548) (lf 3211529) (lf 3211529))) (node (node (lf 10268893331) (lf 783720902826508332) (lf 10268893331) (lf 10268893331)) (node (lf 2056371) (lf 8855337969871575646252) (lf 2056371) (lf 2056371)) (node (lf 1925315) (lf 140748629696550) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 134152767569976) (lf 3293511) (lf 3293511))) (node (node (lf 10551960982613777399830) (lf 6641602569237720039448) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026930679425286276) (lf 16107044940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992018976014504) (lf 1130533263338471512) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 107212585435160) (lf 140750642249776) (lf 107212585435160) (lf 107212585435160))))) (node (node (node (node (lf 1138823) (lf 131954482741360) (lf 8707746009480191049784) (lf 1138823)) (node (lf 10773348927598900822020) (lf 7896071238244798824472) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028807) (lf 1130504670667014152) (lf 7047028807) (lf 7047028807)) (node (lf 131957302051044) (lf 140754334679156) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 110511187370119) (lf 95668787241006) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739076749) (lf 131951865233436) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1130537656418992142) (lf 14430134419) (lf 14430134419)) (node (lf 7986815033) (lf 17181016076) (lf 7986815033) (lf 7986815033))) (node (node (lf 11745353871) (lf 14362001475) (lf 11745353871) (lf 11745353871)) (node (lf 16577405095) (lf 98967321411636) (lf 16577405095) (lf 16577405095)) (node (lf 1810525) (lf 2097179) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 891795194289455126) (lf 3522845) (lf 3522845))) (node (node (lf 31337759301641) (lf 12886081600) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 109962840309806) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1130511270958104632) (lf 16443613413) (lf 16443613413)) (node (lf 3408225) (lf 130856380121176) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 10939990040) (lf 1153052358839484472) (lf 2483134469)) (node (lf 1324114368627269666) (lf 6420178592157042720796) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 128106595147973) (lf 140747891343368) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080995317913796782) (lf 127552476479496) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7379454317793767399556) (lf 94568939356204) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458746023) (lf 774706002426953758) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804250415303) (lf 1130533258775068692) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 129751902421006) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14161207443) (lf 1080947483117223960) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 123156577386572) (lf 3825639449) (lf 3825639449)) (node (lf 15101321431) (lf 1130531060825522212) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 17181212708) (lf 3326247) (lf 3326247))) (node (node (lf 119309428007061) (lf 756690509505986584) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806208975238779568176) (lf 109963242962996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 1130522266879852612) (lf 7986798631) (lf 7986798631)) (node (lf 3244399) (lf 17181884534) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1006706695) (lf 810733699330375708) (lf 9076843027138708570180) (lf 1006706695)) (node (lf 101716168319113) (lf 1008898685977493532) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925323) (lf 882790748511567884) (lf 1925323) (lf 1925323)) (node (lf 141303419347177) (lf 8560172030501967134728) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887797121270128132100) (lf 1080971124630487086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482931) (lf 7379562407478526738462) (lf 1482931) (lf 1482931)) (node (lf 48934106505241) (lf 1071941933532561430) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 130851816718356) (lf 3195139) (lf 3195139))) (node (node (lf 6641530511650192507012) (lf 86871082893342) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11584834534455200006170) (lf 98967589650476) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 876647) (lf 1130512369261789222) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 15570108464) (lf 3506497) (lf 3506497))) (node (node (lf 10478164980977407000588) (lf 7895918115857467949080) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 1130531063107223622) (lf 132506789404873) (lf 132506789404873)) (node (lf 3441021) (lf 7969876236634862157862) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355835527) (lf 878297595452440606) (lf 8781713156148537688168) (lf 13355835527)) (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 130855441318030) (lf 140747891376140) (lf 130855441318030) (lf 130855441318030)) (node (lf 16443654372) (lf 9076842994153359736840) (lf 16443654372) (lf 16443654372))) (node (node (lf 25840603750407) (lf 109956263641123) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447589) (lf 8265105202209998159902) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765570287955020955674) (lf 16845930564) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178765) (lf 8707908119275567382548) (lf 3178765) (lf 3178765))) (node (node (lf 118208171548823) (lf 94567664287788) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150015983770) (lf 1080958476085723180) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 138001863180336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178833) (lf 118760409858116) (lf 3178833) (lf 3178833))) (node (node (lf 999886538786652302) (lf 94568200896536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736550504451858498) (lf 131955757547606) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726091) (lf 1108004265991782488) (lf 15906726091) (lf 15906726091)) (node (lf 107212988088350) (lf 1098987168514752560) (lf 107212988088350) (lf 107212988088350))))) (node (node (node (node (lf 1204363) (lf 878288798956634136) (lf 7969885253729721565240) (lf 1204363)) (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 972862740790706184) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307833233580) (lf 6051198663690790535176) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 110510650499205) (lf 13087604812) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 810740302507048990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426915254343) (lf 10403086356) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852466233) (lf 1098955282677366796) (lf 7852466233) (lf 7852466233))) (node (node (lf 79724123619464) (lf 16107044931) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819161239) (lf 105564391178304) (lf 12819161239) (lf 12819161239)) (node (lf 761933) (lf 1130494776941264932) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 7231952421693516349462) (lf 3490079) (lf 3490079))) (node (node (lf 48929945329673) (lf 13422952520) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592287) (lf 1008901980485681198) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 1130522266074546232) (lf 16443547813) (lf 16443547813)) (node (lf 3539297) (lf 129757942218856) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 963877532842246168) (lf 7969885260326791331908) (lf 4630814725)) (node (lf 96218610196615) (lf 711654508132024348) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 1130484879725854732) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946225) (lf 135249057988616) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9597722763) (lf 963864884028997667) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 6641611579735509680158) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804653068487) (lf 10403102742) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014640521278) (lf 9002839848374808018958) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15944596496403) (lf 783712106733486108) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416622745) (lf 16107503728) (lf 12416622745) (lf 12416622745)) (node (lf 14967038111) (lf 1130534359360454692) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 108862791794726) (lf 3178801) (lf 3178801))) (node (node (lf 972878684850667668) (lf 7084252369413516525592) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1441187618913452080) (lf 963869282075770932) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257863) (lf 1130533261996294212) (lf 15638257863) (lf 15638257863)) (node (lf 3457393) (lf 1098968476816900132) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1543626759) (lf 900827138327379996) (lf 9002983994349209714758) (lf 1543626759)) (node (lf 828755251310133384) (lf 7379472334386467536924) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315497029) (lf 972862741059141644) (lf 7315497029) (lf 7315497029)) (node (lf 140753663541480) (lf 1153029265873731592) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (node (lf 1990835) (lf 8265006123018195828766) (lf 1990835) (lf 1990835)) (node (lf 6510288921) (lf 140747891458070) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 8707601874500905631764) (lf 3293443) (lf 3293443))) (node (node (lf 810733704834072708) (lf 95668787085358) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548443) (lf 864785691555921964) (lf 1548443) (lf 1548443)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 16509747248) (lf 3195205) (lf 3195205))) (node (node (lf 103914386137229) (lf 783718704340123672) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 13422395464) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1130534361642156102) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359103) (lf 1062950674377408560) (lf 3359103) (lf 3359103)))) (node (node (node (lf 7305658333200028598407) (lf 864777994370547742) (lf 1153055660595642472) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 7896071240443822080028) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510190665) (lf 738675560569667598) (lf 6510190665) (lf 6510190665)) (node (lf 16443539636) (lf 81373255860236) (lf 16443539636) (lf 16443539636))) (node (node (lf 9731956875) (lf 13422362691) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 864785697729937452) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 14496235547) (lf 2056413) (lf 2056413)) (node (lf 3211535) (lf 1153055654958497812) (lf 3211535) (lf 3211535))) (node (node (lf 10671546515) (lf 864786795630952494) (lf 10671546515) (lf 10671546515)) (node (lf 4362575901) (lf 8265105209906579554348) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 138003205521456) (lf 7047258181) (lf 7047258181)) (node (lf 3227987) (lf 134153572876356) (lf 3227987) (lf 3227987))) (node (node (lf 303139) (lf 7084333434206809341976) (lf 303139) (lf 303139)) (node (lf 14430052551) (lf 698139315229851656) (lf 14430052551) (lf 14430052551)) (node (lf 7584194667) (lf 1130533264412213352) (lf 7584194667) (lf 7584194667)) (node (lf 95668451541038) (lf 1062977062656868400) (lf 95668451541038) (lf 95668451541038)))))) (node (node (node (node (node (lf 155655) (lf 105562780491840) (lf 140753326932016) (lf 155655)) (node (lf 1368227) (lf 7379508360984463310872) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 738675560167014408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 1130537662727225452) (lf 7584194605) (lf 7584194605))) (node (node (lf 9740205143286557491204) (lf 10940039198) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 8265042150715703230492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 184724396539976) (lf 891797947900542990) (lf 184724396539976) (lf 184724396539976)) (node (lf 16577880279) (lf 108861046964236) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 1080973874818842696) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 900815594260594734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 15838961772) (lf 1826971) (lf 1826971)) (node (lf 3211543) (lf 118757322850326) (lf 3211543) (lf 3211543))) (node (node (lf 14429708439) (lf 900818891184865332) (lf 14429708439) (lf 14429708439)) (node (lf 4094009373) (lf 98967723868206) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 138004682096688) (lf 7852564549) (lf 7852564549)) (node (lf 3359067) (lf 129755660517446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 783715955561054232) (lf 9076770962947600744504) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 1080947480969445400) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 1130533257969762312) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194347) (lf 7305586267904576503816) (lf 16175194347) (lf 16175194347))) (node (node (lf 110512261177481) (lf 783720904101576748) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026184060971) (lf 963862689837924382) (lf 61026184060971) (lf 61026184060971)) (node (lf 103367511432038939215151174) (lf 828747553519894548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693417238545760312) (lf 8707836057283482812428) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1204243) (lf 774702708455473176) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270038) (lf 109962437689416) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 107763145932836) (lf 3260709) (lf 3260709))) (node (node (lf 84122774184073) (lf 117657408553036) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581247) (lf 8265105211006091182126) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 1130537659237564472) (lf 7986815079) (lf 7986815079)) (node (lf 3228009) (lf 134156257230956) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000375941) (lf 878288799225069596) (lf 8560262135479863541828) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 783718704608559132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044953874296258756) (lf 1130493675819008012) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722695729) (lf 1062924286098276360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7453250302387237781643) (lf 864786796906020910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 8855220868584682405918) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 137998776008726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248944320) (lf 91269397528596) (lf 17248944320) (lf 17248944320))) (node (node (lf 86321931657363) (lf 1080949682140479516) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 7379481350381815316524) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474265) (lf 140748495478820) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326259) (lf 134151559610406) (lf 3326259) (lf 3326259))) (node (node (lf 253979) (lf 756691609017630744) (lf 253979) (lf 253979)) (node (lf 140750441922748) (lf 131953475846196) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 1107993270875504708) (lf 16577781959) (lf 16577781959)) (node (lf 3424633) (lf 8707836070477622345764) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4765048839) (lf 13087506460) (lf 9003074066341757288518) (lf 4765048839)) (node (lf 1044936279962452104) (lf 7084333436405832597532) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040681671) (lf 1130533258238197772) (lf 16040681671) (lf 16040681671)) (node (lf 16443662547) (lf 9076689871766028861448) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 900827140743299136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638464533) (lf 8265042151815214858270) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622395033) (lf 16845684774) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 8707691946493453205524) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 1376400) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 900814488574951468) (lf 2056383) (lf 2056383)) (node (lf 1892547) (lf 1130537658029604902) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 127555697705016) (lf 3162439) (lf 3162439))) (node (node (lf 990895282651873420) (lf 963862689435271192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512599404548) (lf 131954818023496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8855486620552901755048) (lf 140750777180230) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506559) (lf 1062957271447273520) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 1179715) (lf 140753998102576) (lf 1204357)) (node (lf 10773132750418740527108) (lf 7379562404179991855128) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 85221278351368) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 1130538762373087342) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 92918464454791) (lf 963877533244899358) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125901) (lf 1080949679992700956) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513271053890715720) (lf 1071941932995690510) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 7986913369) (lf 130851279847436) (lf 7986913369) (lf 7986913369))) (node (node (lf 96217938911367) (lf 123151745384515) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819308711) (lf 1008901985317683246) (lf 12819308711) (lf 12819308711)) (node (lf 2056395) (lf 16846323828) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 135249997512726) (lf 3391773) (lf 3391773))) (node (node (lf 13745439023113) (lf 1080962876280012852) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 7896071250339426730030) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 17181138992) (lf 16443580645) (lf 16443580645)) (node (lf 3539291) (lf 17181491270) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 864774695634100248) (lf 1153049060304551992) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 8855446045267516456984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 1130537656016338952) (lf 7047028745) (lf 7047028745)) (node (lf 16175194287) (lf 107761266884616) (lf 16175194287) (lf 16175194287))) (node (node (lf 7379454313395251101828) (lf 900814494413422636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748167) (lf 891797948303196180) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914994790460) (lf 107761669537806) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10134659219) (lf 900803498022076440) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1080973873006903368) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 972867689868099620) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 129753378816036) (lf 3211559) (lf 3211559))) (node (node (lf 119309428007063) (lf 16107307120) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564831) (lf 105565196386356) (lf 1564831) (lf 1564831)) (node (lf 7449927751) (lf 891820488761327684) (lf 7449927751) (lf 7449927751)) (node (lf 3244397) (lf 17181818990) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 783712101566103580) (lf 1153040265016705092) (lf 13221666949)) (node (lf 101716168335497) (lf 92369446338588) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874296242312) (lf 137998104920076) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192107241) (lf 9002839845076273135624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42334217674757) (lf 107214061273134) (lf 42334217674757) (lf 42334217674757)) (node (lf 1369155863667154990) (lf 98966650126366) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6510288983) (lf 972862741730230294) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 118757188632596) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 99516339658901) (lf 810734804009386014) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 140752589652184) (lf 882796796832153638) (lf 140752589652184) (lf 140752589652184)) (node (lf 3350935) (lf 13153894448) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 7084261376612771282968) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 7584161895) (lf 972886381565771846) (lf 7584161895) (lf 7584161895)) (node (lf 3375485) (lf 7231952430489609371686) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 1153049062452035672) (lf 13355786375)) (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 1130537656284774412) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 1153040260990173192) (lf 2007157) (lf 2007157))) (node (node (lf 774704907479523460) (lf 963875879145463872) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866572952) (lf 16845832248) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227913) (lf 9076680871163843870740) (lf 3227913) (lf 3227913))) (node (node (lf 118207768879251) (lf 810742500590780460) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 11543347244) (lf 1400987) (lf 1400987)) (node (lf 1925283) (lf 140754334040102) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 135252279214136) (lf 3342663) (lf 3342663))) (node (node (lf 10551960982613777399822) (lf 7084324427007554584600) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026930679425286276) (lf 1008923970718318668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 1071975468972752984) (lf 7449976939) (lf 7449976939)) (node (lf 89620667826204) (lf 1044943972181000240) (lf 89620667826204) (lf 89620667826204))))) (node (node (node (node (lf 1204359) (lf 734172511369134104) (lf 8781532985775163473976) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528713) (lf 882790748243132424) (lf 4899528713) (lf 4899528713)) (node (lf 1080994218402152620) (lf 140753998405750) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 110512261111943) (lf 98967321215011) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884109) (lf 8855401011470265925660) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309182611) (lf 1107970730014720014) (lf 16309182611) (lf 16309182611)) (node (lf 7986683961) (lf 7969732107153134878732) (lf 7986683961) (lf 7986683961))) (node (node (lf 6420178585566483398790) (lf 14362894422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405079) (lf 12080971828) (lf 16577405079) (lf 16577405079)) (node (lf 6510321741) (lf 2097307) (lf 6510321741) (lf 6510321741)) (node (lf 3359007) (lf 1062931982679670806) (lf 3359007) (lf 3359007))) (node (node (lf 48929945346057) (lf 1008911879311720512) (lf 48929945346057) (lf 48929945346057)) (node (lf 12684992669) (lf 8265042160611307880494) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 891813891691561016) (lf 15906676933) (lf 15906676933)) (node (lf 3440993) (lf 134154915053656) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 10201096216) (lf 9076897063737167347768) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 6641539521041959993372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 140754333794312) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 129751499767816) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 107213927055404) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 1071941933398343700) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986864191) (lf 130851414065166) (lf 7986864191) (lf 7986864191))) (node (node (lf 14161436819) (lf 711654512695427100) (lf 14161436819) (lf 14161436819)) (node (lf 4362543129) (lf 131952670539852) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 1062939682415673380) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 11140464678) (lf 3244331) (lf 3244331))) (node (node (lf 119309428007049) (lf 6346382606463792283672) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047702584) (lf 8265042163909842763828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 1044942876092203076) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 8781397866791225835556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 864780749122306076) (lf 1153049061109858372) (lf 1543577607)) (node (lf 128105521160357) (lf 1080956280015552540) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663115) (lf 1130511268005314572) (lf 1663115) (lf 1663115)) (node (lf 1153054011731837160) (lf 8707745983091911983112) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321394720907) (lf 864790095440904244) (lf 86321394720907) (lf 86321394720907)) (node (lf 12148170899) (lf 864777994974527518) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 1098963531296833558) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847))) (node (node (lf 702645114753925252) (lf 10604380190) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 972868789379727398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 15838576688) (lf 3522881) (lf 3522881))) (node (node (lf 10478164998020038606868) (lf 8264852997332330070040) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 1062958374113345606) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473789) (lf 8781541983078813581350) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11208417415) (lf 810737553727979550) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 15772016811) (lf 7379562406379015110684) (lf 15772016811) (lf 15772016811)) (node (lf 130856783528078) (lf 698140415144149006) (lf 130856783528078) (lf 130856783528078)) (node (lf 134706416615604) (lf 1153049057083326472) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1215997189164187654) (lf 109962102145096) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101716973625493) (lf 8855401012569777553438) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 13288128539) (lf 1827037) (lf 1827037)) (node (lf 3195149) (lf 1153049057888632852) (lf 3195149) (lf 3195149))) (node (node (lf 10268893319) (lf 11543904300) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 117659287601196) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 108862053597232) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 127556503011396) (lf 3211601) (lf 3211601))) (node (node (lf 999903581552459926) (lf 7895981166252251250712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027664485213765386246) (lf 131956428636256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726059) (lf 1130538760896692312) (lf 15906726059) (lf 15906726059)) (node (lf 11275624592) (lf 140750776483888) (lf 11275624592) (lf 11275624592))))) (node (node (node (node (lf 1335435) (lf 92369916723224) (lf 9002902921859335503928) (lf 1335435)) (node (lf 99517145063557) (lf 8855337958876459368472) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973286981) (lf 1130522262853320712) (lf 5973286981) (lf 5973286981)) (node (lf 131957302001836) (lf 666607514862911496) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 92919001325701) (lf 1376419) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763674252) (lf 864783498035593246) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48934106488855) (lf 738675560972320788) (lf 48934106488855) (lf 48934106488855)) (node (lf 7047159865) (lf 7231952416195958210572) (lf 7047159865) (lf 7047159865))) (node (node (lf 79724123619464) (lf 1080981571400237142) (lf 79724123619464) (lf 79724123619464)) (node (lf 16577454247) (lf 12886278208) (lf 16577454247) (lf 16577454247)) (node (lf 6241755165) (lf 90170355744804) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 8707908120375079010326) (lf 3522847) (lf 3522847))) (node (node (lf 48932092846101) (lf 963880281084444744) (lf 48932092846101) (lf 48932092846101)) (node (lf 532543) (lf 1080959575597350958) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 1130533261190987832) (lf 15369543845) (lf 15369543845)) (node (lf 3228003) (lf 130857453863016) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9463472261) (lf 1008895936929988632) (lf 8707755023276515573828) (lf 9463472261)) (node (lf 127005338443943) (lf 86871887822876) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 698140415009931276) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211049) (lf 17180983304) (lf 7584211049) (lf 7584211049))) (node (node (lf 11476770955) (lf 963864889196724268) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 7084333437505344225310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 16845553686) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014103650366) (lf 1153022669206519822) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 29139004465171) (lf 810733704497758236) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 1008923975550238806) (lf 12953526441) (lf 12953526441)) (node (lf 1826975) (lf 1098968479434702884) (lf 1826975) (lf 1826975)) (node (lf 3211569) (lf 118758396592166) (lf 3211569) (lf 3211569))) (node (node (lf 7969822186296669536392) (lf 7379400274593406222360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744825) (lf 1008905279020564532) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 1071964473856475204) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 140748494602276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 89620667269148) (lf 1153040265150922822) (lf 2617368583)) (node (lf 1044936279962468516) (lf 774704902915325980) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167947789) (lf 1130522263121756172) (lf 5167947789) (lf 5167947789)) (node (lf 140753663525096) (lf 7969885227341442498568) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308920467) (lf 8855301933377975222302) (lf 16308920467) (lf 16308920467)) (node (lf 5973286937) (lf 11006148635) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 882786895388868628) (lf 3318163) (lf 3318163))) (node (node (lf 810733705035423876) (lf 98967321968692) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2056381) (lf 105564659515436) (lf 2056381) (lf 2056381)) (node (lf 1876163) (lf 1062940781927301158) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 2097200) (lf 3227973) (lf 3227973))) (node (node (lf 121506572181645) (lf 810740302104395800) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940561512800755778) (lf 1008916274136842312) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 128108474212521) (lf 1098987171132375110) (lf 128108474212521) (lf 128108474212521)) (node (lf 3383707) (lf 1098979471933243440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 878307491057238046) (lf 1153056760107286632) (lf 1122313)) (node (lf 26941055082509) (lf 8265006121918684200988) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583932489) (lf 747682759824424974) (lf 7583932489) (lf 7583932489)) (node (lf 2023543) (lf 82472767504396) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387271) (lf 13423370312) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 900814494748966956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 14496784472) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 10066722838) (lf 3244303) (lf 3244303))) (node (node (lf 118208171532435) (lf 900815592649981998) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 8855446056262632734764) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 127553751547952) (lf 7047258149) (lf 7047258149)) (node (lf 3342675) (lf 135253084520516) (lf 3342675) (lf 3342675))) (node (node (lf 319523) (lf 783709903146827800) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 698140414741495816) (lf 15503794375) (lf 15503794375)) (node (lf 7315742797) (lf 1071984265065775208) (lf 7315742797) (lf 7315742797)) (node (lf 107214061830190) (lf 1071984262045827120) (lf 107214061830190) (lf 107214061830190)))))))
set_option maxRecDepth 524288 in
private def p33775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e617d867aa3d70074076408b83fe01648f540898112000404551f7886a178a8fac3cd00620f928f9c0c90249479e1ea91e6a3e316dc8aa51efa3a618528afc46f02451d768af875ca3db07740ae51eb8b6a08e28f3c04f23cd47a60ff85b70471479e21f83eea2d707fc0ca916b011147961548236a3c71bcc8f0c74f0ede40da8efd0f30ed1451e8a38734a3bb1e4439951db8ad618d28ecd1370f45475e1558236a3ab185c8e9c56b0ce947461e6858707c9451e3a7876f07f113261eb8437228d131e26385010991473e332859b0ae9473627783fd09d5472e2cd9148a13b0f5484e51c98b6612941fd51c78f52471604386f18f221bc28e1c1ad238301ac058432b8b8e01bc203432986520d8419551bf807e04648c851bd8b1e17a2893c1fd224d1ede0ff87b6a3771cc437fc7c10dfd46e62b88565236f12dc20351b58016062a3dbc5ab00c608e2384c7b70e110c2612d844501650c161848359060946ce0e3852b074a1af484981eca36314ec1fe84c0a35f14dc2a551ad86fe0e245a751aba3563b2c0ce8f64a357066c0d08ecea3533ecc79a82ed1db538a670d8e3b05da38a23aac205009208a233ec39d0a5a1d5233cc12f02a9187e33e855d0cf1186e30f855b0c35469e3eb873b8f7e1cea062c47908e2031408b51a58b3e08ba8d1c10b004d46861d68322a33f15cc013519d825e062a8cdc5592333156c31a51978a0a11ca3d5c74f0f551b4e36987a2a32b04bc0ad5193817a045a8c8c0bd01d1463e332867aa2170f54885518d875243ea2a7c4f70a9d462e29b85490a9f13ec23843f187aa0fc20fbc53f03ed15362a784f70a9946262919128a30f0f542cd83f083f30ec40fc5185862e130a0f3c1c903cd460e1d48634a30314e42a4517f817a039a8bec1cf0392039a8bdc20904e2009a8aac05b22a945e6847834b02a941ce1d483c28ecf040409146d38da61d9c1fc50378b6e0fe61e783f887d30f541f45027a06e1a6c34c9026a06f40dc34f9072a2ef141c2395175879e019c1fd517387aa01141f8517185aa0dd288fc1ad223d4086348868f204145be1ae836f053145b610385c50ae945ae11c91698eae1baa258c135096212628b3c53708e5459612785c500da091a8b1c6731315458604287238e46457e3e686ec8e831f043a0515d8ba608dc8adc7570f451dee3c8877aa2b31f2c39e5157a26e1dd28aac3cf07f202148a9c7670f961baa8a8c42f082a306a8a7c26f057132e66d382e7197145360348472a29719cc58b514987aa11048a3c04507dd45162ba86a90cd2144a8a1c5950ca218528a0c43f0bc544fe2dc85e4842f07f48748216a27b0e6c1da513b86fa0eda89cc7d50f8f1a8c371c6e30f8d0f8e1e683e287eb0f3c1fa51378f961d9a109c1fd042544d603580aca26701a40378472a263132c276512f870a1aba896c5b90bc5199e3548666a2570f342be842107c51be637c8724a25314dc2a446678cce144a893c2e70afe00e410a512584de030c08b40ef825e055a075c0eb001a03ba84fc3af213d1d563aa8542a2230e6c88851238d061ae2890c3890c1a1aca3aac3b907971e643cd875482bf072c0fb415982b2003c0af43c9840a010c2ce82f904aa08b205ac3cb06ae0f22059c0b5001602ca88fc06b01651b5e02783ea8dab002436b86d4a23b1afc88dc7dd0f251c2e3e4870aa23316441f447038afe084a36fc6df0e05445e25a8406a22b0b741ba511385aa0c92888c37f0771443e1ea820500a2009a886c59707d1442e2cb83f0992309bc14c47b38f961eca647cc91191e144a884d1050f49441e2cf805107d91d8e3c88762a20b1f34391472b825e013417e815a8dc31b8439540c7839e031a87fc21b004d1c5e87f8716a207188415f46e78a461b9a880c115057d43fe3ef8792a1fb15ac33b50fb84de0afa87cc34b219907e629f81cb022a07e287bc391078d1be63e086f8a1d7072487547618ec21c063db87008f5f1f043d750f58cca19d2879c7cd0eb91e063ef8780a1e31c3c3ca50ef8fa21e523c2c79b0f0943b63718782a1d70e440f350e98ec61e4439450e7871e4312872c75d0f9a1e92871c39f07462e22870c673070a1ac286fc5f30c2d437613782baa1b716ec2f150d98b1e19dc2b285e28bdb17b434c869b1ec917b67b3869d1f2117ae2f585590bd9435e7b68f970d3e3e82177c2d105dd43561de87d88f7b03242fd90c48dcb1b943de50b3870e42ca869c7dd0f9d43463f090cf8fa24302866c38f078543061c190c0a1970d2c1e150c9868e4232161c32d06d20b0a863c20904160dd2862c26f053d430e347868d1f21430629086730d6142fe85583b6a17b1d4c387c7d30e1d42ee85583b4a17308641c98298a16f0f641ed8512a16b181c14350b38a42181c35950b185aa42be137839306e942b60e2852103ad42ae3e88752a1530cdc1998a06a14f0e540a781e4a14b079c0f1839502b5428e1a181c0a1431484358509f839605cc0fb509d8b360fba3abc7cb0e590eee38983ba8dd31ba43ab509b825e009a84cc1cb03f11f463e987d0a12f1d4484ac7df0e2d424e3f3871d8f361c723eec7df0fb94246064829ea11f0d14846c38d0785422e1c9829aa1130ee4389c7dd0fbe1d42373c39703cd0ef6373871283cb07240f243bb877a0d3c1dd50878152070a842c45508e1) (ReplayFast.packedGroup 6 0x4a8c24452cf8b1a1792334c66924cd456e924864b22b5496e1fc863f24b54b363d192cba26e40da964c03f0241497601b925ca58f1d5c11c52b9a572174a4f1c9e31656059c55052c584a602c236cc6d901ed4b0e3178474a583140c2a551438552450a95fc5bb0bd14af61c881e4a5770eac0f952b98aee0fba95bc477256b030407352b385ae04e2958c62f0bd54abe32985e2a55b094c03680aea5570b6c09c52a99e52102c79346d98dfe1b62953d1df07f54a962818548a5471de43af52a181721b5294fc04507d54a06022806f25014a7603787dea537011494552999a5634b428942c3875a0b0a94bc45f07c5488e91183e2a52b163432785e6a5274394942515ba2b64a12948d2850afa00ec947c7a5251b43cc929528b8b220fba944c45708ed492602f9248a50f16ac11b52858afa174a941c5c3080d4a06203855907dd49ce2d4864b07f2455c2464fcb8c96190c7e5526ba3ba47a292ec45f2255490603091c88e6b1cd481b523d8b2e0fba7e4c64b0c923f2290bc5010a1211ca904cf2d082a3ca28e7c0d7004d472681b85b705521cd28ddc6c30169457629c909883c7148c0f1514381ee46ec11b47358ede1cd411b51418ca617aa891d1290a6e49e286bc5c5048d42d63808008a14b062c1d7853f213140862e584068fbf16f420347d3a25214dc93547cd832648223e5c1c921491f262d5915c8f8315e492047bf839649723d0c067242d1e7e2f991428f370e2485a45ed8bda435a3ccc05524911e4631e923c8f1f01648f2478d87aa473a3c4c06723911e1e34690208e0707f4381477f8a5e448a3bec5912281075e0e281d683df071c0f7421183fa0842107c1fd041d08560fe821483b307140ec41db838a076a0e9c1c503a507560e281d487bf0f341ef43e1879a0f821f3c3cd07cd07c60e381f083db071c0f641eb838e07aa119c1ff04650fee1e783fa846f07fc11b423583fe08d23acc42524e51c7e3ac871e8e2b1d6438a47478f361d1a3a7c79b0f311b6e3a786da8de71d3c37944538f22114a36ec7910db91db63c8876c8ee71efc3b947498f921d223a2c7d30e890d563e983548e9b1f7c3a6426d8f8209b23bcc7c10ef11bde3e686f68e6f1f2c39b46d18f961b422abc7a10aad1dc63cf855689eb1e3c27a474d8f0e13d23a3c78d09e91d163c484f489231dfc24847438efa1242229c77108a50d563a6835485a71d1416947378e860b4a36dc74705a509b639b826c80131b6c00446d98db20022368c6d100111b7636e8008a3ab16548ea431f80c20c7a8c0c523230146e603c91b8861306dc18451e980ce47a2195c3d70655469610291a4a2cb081c8b244b187b612c281bc067206d1b5e1ea86d6a19b0ea4866510d87aa443288cc3d522311b9e0e486e68273073409c466d8d5219b213cc20904f1091e103824683c307240f041e38392078a117c205045d08b6102822c8457081411543eb87aa0faa2fcc6ab0bf1101e1eb840689330f6c24c4229840a08a20fac1cb03e907ee0e581fa83e7072c0f950a1871642823d6c5c70f59441e1ea9106a4ff0da41b18324a4fb009c2b38246a4f705ac013455381f2009a150c5530c490a7614e835b054149e627d8476a4ef166c26452758c5e1962939c03b07c949c60838120a4df10ec1eb84b5065549b627b926b89f611ca858c59707d90ad61d690b08567081c8b282b3056a0c2a934c2e102b51cd63a7873486170c2c1ba52678b821a2a8aec1ff055619048ae5265a2b6174a931c0450882470a930c5f32109451e2d49146a4bf16a4369525d875e07ca92dd1d90ba5496628484caa4af12dc27643e5879a15f41f252558266144a929c3cd07c908e60ff8238a4a3165487a524f8b520fe2926c02d033a021a925c10d004d475e0ff91d68f17129c3c1c4f50f061f243c552498b564792923c57d0b4a19042e9472d8f961cb43db51f98cca166c8fc52458be618523d5c6f30f56174a921c7ab0de5490632385d2a47f04a40c98168a47306c491c5201a2d2020225ec4bd240146de03c91b688db11b428947ad87ae01e425f840688f31f343d6447588ea140c23c46fb8f961bea3dac7c10f6948f6141858308c6481a8acd159059948de2db806703fe0aac91b520f83fe483a91dc1b32473010405852378bde08dc3ddc6250e6a1d3c3dd51e78b22479a91ac0b701ed48ce25c84eca463041c059474b8fbe1d2c1aa522f831a13b28fbc5bd23ed48b60ff82a9011245a4119522b87260c1a8f2c1ff23c948a6332868aa42f127c90b52278b1a17cc3278618a44b0bac0a252238aa20fe2910c6f30e9e1dbc1fbc3cf07ed485e1e785b7242e47a290fc1b3243b010405651e180ce47848f4521b834e02c28f0d1e10e6948661c7829887df0f541f75217a3ba0fea90ac3f9242703dc37f876aa423142428184c0a41f08dc1679159a2b21cb2906c5b700ce451a905c3a706460d641e151fb8b7e094c22191faa41300ec09483e502d21d6c382c7cb0e090fb61ea804b07d9478e8f18086a40f17bc307519385f605620fbc1f7232546de2de83d7087246da902c5670ad2009a186c30d06e947261e791c923d247768ee876ca4070f5c2c6804b086a0fb28fbc59123ed480625d8512a22f0f5c2dd8439222d0c7e2d783f886370c6c18f8374a3ff15448aa51fd8b7a10d48fdc5910bd1)) (q (ReplayFast.packedGroup 6 0x3c423d52598a76496423d548b84760af2a44c101080a11d2a43c5590ac6187432c5485819203c4090548384760d32a40c08f024551fe2598472a8a30e94a28547d847a0972160c3430482097215ec2c106c60af2a2cc39528b151ee083862f057d51e611d8328a8ef19fc192527fa4fe0aeaa3ac4e3231151ce2c9822ea8e31ba427a546f8a46429aa36c0f1224551ae361854ca8d30ea415d54678a324382a32c14728c7125409c50cb8752432aa30c041015d517e311945d874a14cc35f545b88ae031aa2cc14f03c14ffe09d93fea8af0ea486450fda1fa18628edc56523b5515628e86b2a8a744e48505451a12607c2881c0f12205513e29191aea88f511c86a81daa89b08ec15d544b8ce644baa24c26b058e0a1aa23c60d0a3a1ad2890c51d22415116317810708ed510e05183490385510629a854aa847115ca11543f84864682a1ec6130c2215d2a1dc39f282714bca0954398d0650de1cf86bca5bb0e9c96e543584de50ce08382b88caf18842e68656a8630cfc1e1542f84320b5c17f540d872e03840f08147029a0234051917b281950b603c81c0a84b037ca12542b84320bfaa14c5bf0bc5509e31186bea84b0364013542381fa031aa10c2d50605507e363854ca17742ec358541d8cfe0584194541ba1561acaa0cc5230dce079402380db028e009aa0bc52303c950461cb9410a82b18bc15d54138d061af2a08c52327955036070940ca81f1f3c870540d83c20a7c14c814d281716641165409871614842fd86b2a80f08641805405871e4f52a01d0e114dd50062018574a7ff19bc18153fd89f244a29fdc4e322514fe60398026a78715749e153f78ce62ed29f9c52327e54fd617d861ea7e71b0c8d753f18a72427a9f7c3a3074a2b029e8c3b127a14fb61d286bd27d7424c0f753e98fba1af29f3c14103ad4f963e890e0a7c70c1c9f0c36905354f7e1e193dd86c60a6a9edd0d30d614f6635193d78dc61f8a3a3c7470fcd4f561d483c6a7a70ea415f42e58a464af2144c2e505114f46081915ca79f0d2c05a47858f0a1f9a9e6c7d50dc61a9a9e5c0e103cd4f2614c93c784e618529e2c5950cee4f0e2b58614a11b0e9c19c908ca783013411453bf82c219fc1934f1384760ae2720c52321d5389e29181e69c4b3c4c713806700ca3892713cf131c82018c7134f1380ae016402d8f12a2a7016420d85b7010e454c1fd53bd8b164cd29ddc1a723394ee62c9804304554ede94e843d02f602c294ec43d25394ed602a8080a767066c999872301114ec601e935f21d2474284dc07121354ebe2db8236a75b458499a53ab805e45849c453a98b56016411c53a78b5615fc32585d2a74b012409252f180e64bc29d1c04723da057486391cea58f4b1c37553a1805a109c929539f809208aa9cec2e7041d4e6e39984090de202129ccc58905da02049cbc72304294d9e0269366a4d3162c93453958a7a42628f6c04723d94e4e2cf805126114e4615a824685fb01342ce82fd045926c64d183fd13614e3e02583eaa71b10cc1f7538b88660faa9c4c57f26694e1e2cf805107e14e161d390c8a7071d0416653818b521074017857f0f554dfe2bf85a50c824c6c99a537d80564dee02a8084a6f312dc21990208f571eac04244b3896612bc28947018e0208529bbc1a10111496e2d2925aa6eb162c92953738b16084c13d9190a6e30144985509d809e42729b7c27f05994db62c49334a617093498553458b224d12236c46908d9475e2d891d6a6d712249b4c7790ddd4d9e12b859326cb0bdc116535f85d24d7a9b1c58f0bc54d862c583e2a6bf162410a535d85ce2c4a94bc58b252d4d6e2d7802b22a94d6616a83268e031c040a2535780964a2a9aac59126a710fc2f45351810a4d3e8b48236a69b16f49a5c4390bd14d262df85e8a68f01dc9855345886a0fba9a1c5cb048d4c4617a9310a68301b405846f58c9610542e946d18da21bd406a533f8ef2122289ac1ad22694cf61d3908ea677117c593533987c643942e9533780d204640d680aca66b00d413f8212a66700ec998c2e704294cbe222804304b2470a996c59d04594cae16a83ad064d4ca627b84c4a64f0e4c86253258b2610f4991c5bd0bd14c860b78138a63f01ac0d580b0a63b0964021806d26154c6e88287a50ba54c662c884c8a62f00f42c5925305ce4c563b286e104294c4e9658720a61b10949865311852208a2957c5b9255d4c3e021829ca61b162c10990e924a54c2e2df85932613091c11682b504554c1e2cf822ca60b267c497816712a54c0e1b1829ea60301bc21e80ae8e4f14fc0af47018e021c9a97fc045088602ba97ec32f06514bee01e857f0ba61e94882821325f309ec8df5269807a49a410a515b8b56456a97bc5b700ce0aac39a52f580760f82979c5cb020e091a95cc5a9082a0fe489b87a32571154e097855323394bc615b90d6a5274a4c92e52dd86820f0a147c28f0bee4b721e2c3a70789488e01b845f24454bbe2a187450f29488e24487770eea43cc89b9222a5db018418f82ad24254bae16a82fea5d31724123427784ee15d2973c2bf06d209d401381390a0314042848476a5cb04e401352e38a0e144423951dfa3be0c7a970c3f308e94b7e2b18614a5bb02fc13c52dba4ba117c96852d9a59a4a1296bc5b90b1a193c2f252d588ba44aa969d12b25a3) (ReplayFast.packedGroup 6 0x33a4111836f039a0d740e785cf185a2fe460b8597221e0a64603937f185217cc61a86510c2d36960158089010a06840cb80591a4633041898d1a985b33a411181cd039e1a7c34c8693185a443c64c925118da369469f93ab00b20c546b24c9998e2350c9d5937f00b601547068de308de325a616cdc324a2371a2e7c2230d321a4c2e78c2d24a230c22e7c22319d21a7c7048c9921e61e942e78ced8c964a1266bc0590109173e67482230d3e382464c90f30f4a491c349869907ba17342d485cf044633b4a588cd708de047c4d74cd7899a19442278e170f5a335a704c6930d321bb437890f30f52491c6768e090ca2385c9288e129c13530492e8c6c99db38349288e0899bb016c1fd4cd7a956337264cc0310eb247446768089010a063464c8059039235948c98ca299330724044818d032e3264189815905f6335a64cc313193153160e681c9009a055aa60c59524a2491470654bb8be645b2a58cde324a2377aa56c1cd0392055aa55c197011152a60e681cb096e062a8cfc1cd039e15c48cf54a788120fbaa52c05b294706840435205839a073c90245638ac618728e4c58d1c07193c2f14223844633a26c1c45f12e935ce0db92308447088c6834c2580ae063c040422386ba0dbc14f82231ae6300c6c1804519e60a0c6124d8397f201140218d8329562dba6fdd2d107c535ce6b98c409baf016c3238579083a16a43d54dbb885e11bc6e94d73850601fc1ae836f053e118409289749abf0f8c3ae80848f631ec43b183e29a6f441439f4c6598ca01440228c0698cb305c0218d26984b118c607cb01013625d246accc90626364a467c19b031e348c1898cc09197490c04248b78a5a523a459c05923ad21462df82468ff71d8c1f3422386ba0dbc14f81cd06ca073c11187fb040a083488794bd181e009c1eb88b310a20a0ca538c6918aa316462494a5057618f41558c6111aa09642f08bf90822232a428c3d706de07241b28c651c0636ec6eb88b70576357c15588cf01a2214245bc5af006e092c1268c251bf6104402d80850c82490c94248b39a0e0d741b7829f039e07343fd88b7040a009c607820d04460d94a5382bb298247223fdc22306ba0dbc14f81cd06ca073c6b98d83116e1fec15d8207004e0f54a5583d518ca117c6dd47fb9b0622dc0e681cf11524724a608e031a6e0aac01a8d5f040e009c3fd88b31bf5472645481cd039e319463482ab1892081c01383d52955360e6c194a318c9360e13f82831a6d323e64782ad0552358a647c5110a0e13fc2868c7f0556323a6b9c35d06de0a7c6c18d731899088e1ae836f053e088c6c18c4d181e35ce68f82852981303e6268d8306ba0dbc14f81cd039e081488794bd004e35cc1eb84630b0600dc6bb880d239223e41f180a70eca303c37994b0a393103c2088d7f04b2303a111c35d06de0a7c0e68365039e52b4a548223057252ec102910f297a009c1eb94c5189230e462a8c5900be4724207841118c209645fc54c58506532445454bb86ca0d741b7829f295a088c15c94a9039a073ca628283297622a401383d5299322dc23194c79a9e0aa464154c5989230e462282a9050222a2a5dd4a905060d741b7829f2952088ca5688910ac214442838473116e52eca5554c387ae11caa5ec1cd039e52f2111d4a906ba0dbc14f94ad04460a0ca60c461116d088e0e681cf03961924a608c45050222dca5583d5004e15cc2b085690ade224446183ef0c5e088c0538116a98311bc62c81cd039e072c102910f004e3154a55840b113a244447c862f0bc2045c053844aa97f45a404254bd845608142af8026a9730e741db48b7839a073c45a88b7004d52a61ae836f053e52b40e681cf18ca357ca548027040a158469b827f112252e46dd94bb1bae16dc63282051a6e09fc44880350ac20fbc20487f922aa029c61254bb87de10dc21a8260a9730d741b7829f040a34dc632827f08be22d2a5bc0a704c152a61ae836f053e52b463283d51b7652dca548d36a96f357c1eb8dd70b6e0f546dd80370abe08aca5b8dfb04b230942089154a96f357c1eb8dd700ce16dc1ea8dbb081e15f4a5b876d07f152de2db87a90de952ce87991d0a95b07340e78207004e0f541eb855f295a31946dd8dd7006e52cc69b822b049609346128dfb085252d62d49154a9670f546dd94a984fe117c45b48b387aa36ec2c5827f006e0f5c6eb889304a6309420894a88ff71fec1eb8dd707aa36ec20787031166224c39480a70de23094a58c05b010952b6a5694a6a95f4c6c38154ad87aa0a0445b94ab88c2117462a54a980b64eb2a53c55f07ae0f54a53828308c222daa53c1cd0392315462c8c450b0608ac124824b049a31445fc8c61006210a402d86470b52174c3d486f1010e06340cd8157187552966348c650af20d741b7829f189a07341b281cf18920aec15588a905023114102910f004e31541eb8c5900ce103c3e448a9839a073c45488a7004d528e1408c44a727172c03d9392a94303440ec549f86860992111c5e104c2081401382230ae9527610482070571526e28d93e6830b05fc0c28026a93314ac0e2851b0e89525e13a82bea92b0ebc29e818702bd19ee2b285590cf505ce1d7817303e507d629e817503e9524e29e817502bd524628485030989523e0f787178e2e150aa46c7dd212a0e94a2e81ef0c42))) (q (q (ReplayFast.packedGroup 6 0xd741b582ff2042141c28684c502f6281c4f8827f1a5e348c34b8d4293e3072452e8b5113e2050465881a1194d281e1ae836b05fe311461d8c5103360b9c50354b1a6864d4e083896298cb141c286825106264afc2624c138b96301c1289352973f33a411181ff06ba0dbc0e781cd221e0a6436a84352042126c1eb8207004e013c0148b9f187610b462e91b7187e015c094818f184a302e375870502d12e7e283851108ee10d481081cf039a0f5c1038027009e443c1ae836b085a2e7c9a1825105fe301c6978cb11b3609fc0cd82e713da05ec0df4c0786ca0dac88b91b7064d2e7e0838435039e0734887858d0b962e7c13f8d4717fb19542f14b9f8476256a36ac1cf039a0f5c1038027009e443c1ee8bf918523194321827f23fa2ff41ae836b04a2304c17f82e716b60a8632a8c3483ff33a40e681cf296207fc5fc8c0b173e1b5461482ab0b62190ca6f910f180e00d413f82cd0e7e1cf488287b30542084aa6fc36506d6305c20f8c1d29bb445ca60d1b706591b565cf8409296216f41eb86d4973f07fc5fc94b1044616341eb81cd039e2e7c2f9864f298208148878027182e186422f821b1661530611194b1173e193c2f9858d06de0d746b6c2990c312e7e0ff8c0b17f252c4674836f039a0d741b281cf057630a41558643173e443c21a8299180e09fc5a34b9f97f2305c22f8b09172617845cf41ff99d252c4111858d07ae0dbc0e6835d039e07fc624805929be5304a6b80850dd61d5c8eb8d6d18d15306a6f81ff1892016467481cd039e443ca6e94c118d25386042916923ad537e0ff8c4919d252c40e681cf084610b462a8c5d221e53748f391b7298231a461d8c3f031e480264cc2e10c3d07fe0ff83d7296216f464c54dda96253741114c99881214441b7850706ca073c0e586d50576326423b536f9a4e190c9b7520180b248048eb46d5844616341b781cd06ba073c2f9864f0c32179c14c821b040a009a0ffcce92962088c2c683d706de07341ae81cf03fe1b546b6c5f30c9e186414c8205004e086c96b46d580560f5c0e681cf0daa0814013804d1ada016404286ed0dd643cc3ab91d71b7e32dc22f92f49adb1b540e781cd07ae0814013804d0056358c6a78ca30c86117c9b58089184a067466191b71aad1b5601586d51a9e346c458d3bd21d24a5a36ac02b00b2021437686eb220a1d5c8eb8d3b277a36fa0ffcce9296216f41eb822306de07341ae81cf221e10d414c94dd03fe016436a41ff839e0734887858d03fe1b566b18d1b0c8609fc5b686551ad907fe01580850dde1de437587570dda44140e781cd221e07240ff91d71a7609fc10788b1115e2974013804f196e178c09f86370daa032c24454dd8c9e47daa58c5cf19d20dbc0e6835d039e31846108d5b29ba37fca588db7221e0a64699826104fe30b44ad54b1a9ba37fc02c802b08be108c04286ed0dd643cc3ab83e30aa21e3ca5854dd80b200ac0e681cf0c860aac8eb87310e661d0437882cd010a09fc2118d33221e36daa6dc11b12b953660e681c9009a0bdc0da8154a9af00ac0188c54a99716fca6554d58b5e4552a67c6ed220a4ef46e554cb84a2179237cc6f901a95306017802b188952c62378c8aa42b02e490a5381857218d287ec24d0bc9173e11185cf0812443466ac42f0842305a64cc125022d173e6748c030b9e088c66a8c5d0c96326266acce91806335487e864b299d43f666a82230b324e0492281cf039a33548878ce92702173c2e6864b21fa36cc227845f17c143f66748c0319aa192c0e781cd040a0f5c013804d221e08349c0822325b632ac6df94c10b4a174c2bd8dc321fa04944b550fd8b32087c10d90fca95752a46644cd599d2300c2e794ab29aa338466a94caa70333a460185cf044618dc9c0802b2962533ca5a94d58b9a144428384ff0a1a4a649d5937f00b2015402b8ddb1aa6321c66694d3a5e20c4c13354d19b5e4bb469354cf805617340e681cf221e112ca6794b51b5d533e10281cd0392073c92e845f25261d9447c8b27150616a43798027043e02240268bb3028232baa58cc03044633a42e793810b9a07340e794b1299634bc8878db3089e117c5ee54cd8de60222a65d3ab26fe01546f7846f191152c61118ce90b9e300c9c08cd519c2088c6748c030b9e4e04a58863719aa0f5c0e681cf040a443c013804d25b636fc65585a52982174c2bd94cb1b8515ae2b5861ca997088c0e781cd221e49446e386951b26532617c861ea98300ac3d287a921e61bc40448c25031a52a4a6054b199aa07340e7865129621bb48798d47221e49746e554c1839a073c660910f24ba3322a58c02b01124df4042818d00ae52a4a584cd5a7124eac9bf872900aa015c3788089031a52a466a94b188de31da9c0c63718ba32669c094b1188a15fc01794c10dda1bc487987a92992174c62a85a50b4e10cc6348c99096a4a0aa64cc45005e15fc92954c1811202140c68057298152c69c083d7039a073c1028599221e009c62a8029009a30eca588089184a0634a60d4a9187d52c637686f121e61ea48e89247250a31b463485a70b5617cc6388c490cca45b29c0c1cd039e31649c085a900b6443c62a803111964a12a55c02b29694e066228c5925db016c9c05193810a016c67c4e178a22141c2384e1380ce1f22704c0b925d930b6237811e8b9f) (ReplayFast.packedGroup 6 0x303a57cd4c3004d22760ff8763040e317467481cd0392227457c824f04962fe46228c6118d23154628803d0afe108492387a5220a085489382e1187601040ae4bf999d207fc3b1889d15f2092c1ae836f0532144428384710496081c62e8511039a072428381cf03960f5c013809b0142250c23b8117054631946c1842117f1304e9c48b9fa7061c9257cc1ff0ec6081c28881cd0a0e073c57c804318252be667481ff0ec622745cf820718ba0dbc1ae8365053230840208e1726860a8c15f8af918ca041c6c14c659b6e349c6df936f1a6e4e2257ccc6118aa108457c4c218a22073428381cf1827009c5fec3d708e12e7e13d8b9f008652f25cfc20718ba23345cf842118c22fe613f8d32973f081c62e88cd039a073c2e78bf907ae009c014804115f209fc22f8d331f964b4a57ccc6118d230ec32585a52521227628881ff0ec6088c283858d04a616fc44e8470919b2ff462a400588be0012449c6550bc91d8e0ff8ce906de0d741b28b9f053223343b182bb1125227621e85e89127224c6108c4091272be445447639126088c67481ff173e0d741b78299113a304c3b14bf98a22141c27f850d18b209fc94c48cd912622741ae836f173e0a640ff8ce904462fe460988cd19d12fe63b188cd99ca0aac68547638a22141c27f850d08de316494c8dd304fe4e2432587290ec649746d78de718ba1944461489386ba0dbc5cf829903fe33a41118bf9119a323c9138a5d04fe30749c487290ec6224c92e94c69127165c0228c5d0ff2224c05383ee983b322c1548d5a94bb346c1548c7c919b2fe41b2836f05720d745cf829903922974453884d01a2233252ecce917f20d941b782b9113a0d745cf829903fe088c0e681cf18ba307452e802718ca2be413f8d27084234ca57cc96d01362be2632c5110a0e30a262ec1cd039e0f540228026983b2fe41b2836f057222741ae8b9f053207fc0e681c9039e297460e80269853489c23b4c1d986a250c04d8b0697f30dbc44e835d173e0a640ff8ce9044614440e68507039e31646248c3907ae11dc60e8027008a31545fc922722b6318260ec36506de0ae46748c4918720aa409087fc97f33154913842118c1227644e83f306ba0dbc5cf829903fe33a41118bf91c2e304c60e8c29082a102c6db4c29839230a461a894301364cec67949439336250c0688972986b028404e893912ca03444ad4c29839a073c6148026983b07340e78045004e3074614cc2919c209fc4498c31814e1fe2614c8af184309fc6704c1d881248f2609c22306ba0dbc5cf8299244d2fe65fc8c4897ff4b349d34bf9839a073c5fc8c550b2e01141f78027081215bc97b861918d2194463a4bf98b6e102c97b8c69244e318432592d8913b0d741b78b9f053233a411183d50abe15b430c8637113a3154624840b0b6e4bdc634922725b2318244ecbf90ada0d741b78b9f0532088c2af861903fe0d94a0a889c97fb09fc693489d8ada157c30c83d507e6144428381cf0396045c23886511b96117c205889c97f314441f99176973f073c0e6820503fe010c0138a5d1882073c0e682050086009c8878cf308be102c406889d91f2029c44e4a5d87ae33e2449c1cd039e224444980268b9f0fcc70b43e185d22bea0ffc22319d2173c0ff83e10b1a385c06ac5f30c9e1852002c40b006e12249118777000a1bdc06a4a07820e047a4d8c58d0c9e44b24d3cdbf19064bc46a748b18b7e17921f0c1cd039e31846108dd30056105c02d89a7116209fc699910f1b6e0f84376808487c343cc1f048b198c230846e989a700b6105c01581cd0392073c4588d33040a443c2258db715062d9c47c8027009a08946598bb30282020c3ae83e09163016c20b802b1161269e02d8417005607340e7845f1b6e443c69988b1a3fe4eb20ffc5cf03fe340a150c423116107fe0ff822306de0d742c682a10be6193c96b824d1ad91b5612892d68543088c2c681cf039a0f5c0ff8207004e00a4674836f0a0e0d9428686d5054209441899343269a0c5415f84c50fbe4bcc5038409134e36fc6d98dc71992190c25089b10caa372a4d3c5070a1a131452e8c5d1bea117c4d34a5d881229746388e0d19b6117c3218057032e12249b4808294bb10244d3845f18d230fc32184a11362195463a49a78d06269a503c5070a1a13145fc8c1717fe3074618845f0942269a150c2230b1a07fc2e582a108122ff436a82a1186a108c6e548cf885a108c6d942a18daa073c0e683d703fe081c0138ce90446233c21c82a1140e195463a8dab1bf2068404486ed299e43cc6e58d4708be013497a8cba940f07fc2e582230b1a0dbc1ae8a068543088c2c681ff0b960dbc1ae82a1140f179412689f18532186a467c6d519d2088c4678bf91852305c321845f05422f82467c5070a2211dc0ff88cf049a52c2467cce90daa0dbc1ae8299119e46dc62089f1140e09fc5b3845f1b2606846d94a079a46068469749f181121bb48828cf3277a3382467c5070a2211dc4f88c4104fe233a4f8c0f103960d941b58ab3064e19fc4dfc53327d9233e69d8d231982349c321819508be4dac04446d5844616340e781cd07ae07fc103802719d20dbc1ae81c906d6443c21a804f0532408436a8b9f1826319417f8a5d0f5a06fc50389f104fe34bc6d28d3b193e1bbc32188cf0ef226fc068848894bb)) (q (ReplayFast.packedGroup 6 0x2c0ff8047009632ac3968c0b833a30fc6d9472d801607fc025804719560f942048029119e1f7c24d91b71992015c612812918150f9603f8d070e5a0f9420490b119aa340a61fc18d031e52aa61cc2050092009a1f2c3e51a0523562cb804b07e11e6602c87c887cb0f943968c3f0f32012c0238049187233a43258c4108de23542be928f248e4a1469d8cb70b4e4ecc70683151b4123566938cab0afe36fc2d285d30f4a1ea488286f1224e309446a4c418c96012c024804707ae341c6248d271956320c2bf8055010a1bb437891050f5208542e982ed0b4e16946e18dc7188236fa624c64b00920f5c03f8d070392313409180eb04f6314437686f1220a1ea43819247250a169c8e88c4898a3021402a8c78989b1d9487986f30f4a0214942805500ae169c63b8321192d312669d8d431a7e31062f986650b2a45b261cc72d0f32011c0058c3f07ca30e4042808900b2015c0c68ca3198652a40ce8d5698731cb43cc804b002230fc1f28c410de21ea437690f307ae341c6a48d4f1872192c2f985c323a24a146b285a70b2a35a4332857498831bac3ab93a88f330f941eb8d33187e1cb40e481cf01da09ec3cc87030e521bc40428c3580b233923cccd07039e0724076829504f60f5c6998d1f1a36192c02c89a7010a34ec37587570f3230d261fc3e507ae1cb403f8d07005200c4017802d1a66442c61f4c3588de30d261fcd27195616647e58295045e0bdc13243e58e5a341c70b83e5005200c401781c9039e03b414a910b1a4d0f961f28c3f0dda464a61fcd070a22072428384ff0a1a073c88280ed04f60a5438194b525310f9668385f307ca0124005827b01be30fc882870319c130fe61f8769249e33e261fc1cf0396016c02c80551aa6321c15b811687cb0124023804b07ca1bb4042805b00b2015c6d78caf1a56354c666857d27660c4c6cb43e59a0e44141f28cab29a2349c31b857f042a186417685951b850f9687983e4987709ec0764c358392073c63e8789852a03b2396c1ff0e5a30d40398c4119021e246248d5326b6358a3c4c1ff186a01cc620872d1902318403880530b5631c4a6b802b005a313462c8c3f0f1231a461d8e1322d615ec62891f918d931c62d581ff00a602143758757250e31c415591551aed31c62d591551bb531860ff80531afe31846ad8dff00565382620c1ff186a01cc3968ca71882374c6308d5b005647c2620cc35194e07fc029800b18821ccc3788085011200ac016818d295a30ea620cc351882329c68385f318e216a48aa94d70b2e1852638c72d186a07fc03880731aa61edc666478998c230fc6248c71083a1e22620ccbb0056310265dc1ff0e5a30d40398d070ca2379c65d841723e2356a65dc5a9083a4552659c57d07c5322e2f986510c69320620b842f1ba530d6971872d83fe01fc683836f06ca01ec03a82b90e5a45bc130811f190230844ae8c3512b60b1c4b54c399ab6358c9238d4e8e5b01fc0ff807b2266099403a807900a6002c640872d081201fc6838c39247a335261ccc6119a2356c60e802b085a32ec6f586eb29b23094659472d80ea01ec029872d18c2322c6ad8c1d1ad91cb603a807900f6014c8a18c7f18ee30e4015872d0109450e03d91430dd61d5c9248ce4a2874df46204c8183fe01d403d80791a9232046bf8c4d198a10bc9be872d8e5a1baa899c1ff00fe44cc8a18d7ea26707fc03a807b00fe44cc60e9143885e01d4200811f12c544ce1b281ff00ea0dbc03d82b900fe536a896c5490d893f2e0248fca91271634449510f82f606f285ac1a701553f2e2cc8295045537e608c81fe9beb002c01f81fe9b7716349a646e1839a073c3704db78a22141c89981fe9b571d7492647018b120bb43804d6d9ada4df26d2c2572699360e1548195276a35b68b482329a6f0dbc1ae81c9039e039c0758049053534ce0e681cf040e01ec0134cdb8b1600f4667d16104253306027815c99771d5c1194cb18a6607ba653c4171b75323e95183e298eb15e42e94c658a420e2c3594c5da12e0eda62ac07b2685135626a8167199d311620a9272986b194468b4c218a22141c23b4c0fa4861f025fcc41726b5269e155915923ad233685a81448f43106c3d0489d832e127c8a94763807a162c44e93bc8dc3157c2b080268447017c8a141ff83fe1d8c1038c5d19d20dbc0e6835d03920dac0e78c410446094c127824b05321b841eb80270082026c050809f05fe250c4d38421119a32ac49d8927028225ba4d3cdb71a6609fc6c146e18dc236dc6998dd308be00dc13f858b0426102c44ed0e907c51b86288850709fe143432589a7113a497494987650b521b849c49298913b36bc69385a9271215fc98d422383fe1d8c1038c5d04462fe444e89a7882a10846d7489d97f2088c3b1889d0b8a091c1518c410c4207fc1038c5d0462303c6d789a70b52018490a4c0f839e07343b18207181e009c44e92f11882117c090880c981f33a4111864b0ec607fc1038c5d18820dbc1ae804305324b6c6074bf999d2088c3b181ff040e317444e85c5048e31041b781cd06ba073c1eb802700860a645fc8c0f24ba1d94370938919c1303e02181c9119a30d457f4bf98c96108431788cd1609088e111876303fe081c62e889d25ae4bc46748c4106de07341ae81cf1b6e117c97183d7004e010c14c8d3304fe) (q (ReplayFast.packedGroup 6 0x1e49bc4cc987564572662c63d0b5e0ab42f786249987409c34686950d26409263cc53f18f108be2cc822e9977166c44a4cb787ae34ca659c259277132be221929a995701ec8104ca780a2469264fc3a5212a1f7464f4ca38756524a64fc533190207b433f81610989325e28f94a09913146c1c184dd0a8643c4a4d4c87848201a41304c838a661f3c3ed90950fba1ba40f7945d055a4442640c3a50d7931fe1c585210e1e1f440eb93ff214131f611d91a098f30ec408a81fa8977171c25d840698ef14ac2a14c71872e5062636c0e128b108fe11f862d21b931a6294851b0a8531660c387be989b0d8c1ab829a919b02e401988cc987f14c40b381ec987714fc61cc105213130d62a1911b0d7930a61d68f1298430da41ac82190535307615d82bf017a4fe257cc39327c20c0252ec52103b108be0248295045d278e2ca94ba936300c42be89b1010e4a3437649b18b5200c42be84d7254e494a4cfc3af02bd260e02381dd23d647b24aec059250d23462cc82930455233e8829268912b013c1f84511839a073c61c45078b2a47ba26ac2ed042910068798cb287cb499411b409587ca025460140978696097204ac095012e0dae0348df8812f341c1b58097080201bc9714401881237d428881cd0a0e13fc0e781ff2162152420083d71a66009c23b8cf306ca0dbc15c8421083e37ac6bd8c891aae193c15488d10906234a200ccf319fe103467c4097812a37d41b58511039a141c0e7809708022be46748c7906ca081ca4e88c905523392200cdf50a22073428381cf014e2be41b28207293a22546728c79055233a204bc36f0a0e0d9428681cb00de0244036806b011e023415c84c3160e278c26a40959bea02548be81fe812b10041b585070a1a01bc0368097012a01a403584c306ca0dbc15c81cb12ba24944a4896902ce13564d88cc488030dac283850d119e07fc037806b0986100426a8d7f1aee33146bd8983093e267a26ac36b119e07fc1b2806d06de01a415c84d5080201bc283850d00d6130c0e58c1d130626c44b18093260926c666182a918ed260e20a842b1b9d135603785070a1a01ac26181cb12fe25744c1894d012613544944401919e07fc68389b100de1002467cdf522f91e262c58a5c8dab162c01e88ce86d71b543c4806f08760f5c6fa8d33240a101c25b926f06d60d941964c0b815a02bc0db825e8f131b546fa8db70f1245f239ac0670e69297601e8c3e8f1314442838788919f474417693148f13046423946d587ca300a2e7c03d0b16084a200c5110a0e01a423d43e59a0e0f942e784091362385c1f28d070a22141c36a81ff00ea100423b46d58b9e102468390b107ae1b5469983e506ca0dac3c4807529ba233a3c4c5cf0812341c1f285bd0b1a380c61045cf8f12173c67c4789981633a436a83e51a0e0f5c69992030f12297461a8cf307ae34cc0e781cd004e08146148031010a1bac3ab91d708de3132614cc3b1a9d29761eb86d51a66297402c805518fd29761b283d70daa34cc1b782b919d2073c0e68789004e08148cf8c0b07ca341c9018c2914ba320c6a78d27055200bc464808507fa1bac3ab926723ca16d46e34a5d8daa0f5c6998205187600c404286eb0eae33a40e481cf01da09ec66d8a5d046530ee0e481cf1876346a3c4cc0b07ca341c90183d70daa34cc67481c9039e014c2008789185110062de858d0c9e10042f14c29985231360e481cf1a7636fc61dcc3b19b530a60e481cf0c8630ec4d38d1b19b6353a605cd0707ca144428381ff181601d4626916f1851302e67485cf03fe014c68383e518b200ac04286eb0eae4b8c0398d5323ae302c6ed4c4d8daa07fc00d83e51a6601e403a8c4d06d60d941914c4d9a0e095c96b8c208b9f31342e74c61849a3f2a626cd0707ca03562c680d4981717cc32785b90a22141c6058634987f0f8c87482129817044c23946d58daa33a2396cc410336471439446d58daa385c1f2872d0b7e1b5468385110a0e302c15b84728e5b1cb436a800b03fe01240258d0707ca0dbc0e483651a9e346c6a9805b0822385c2dc8c0b0572041c66d827b01d51cb602c86d50052341c1f2872d1c2e16e460582a3187e1cd46f185b526a11cd62db8734987f341c36a83e50e5a385c2dc80110b1a004c2f98575001607fc02580290cca016404291f10dda36bca598dde8e5b002c0ff804b0846105c6d746d5801607fc1f286d50e5a445c8db836b06ca08c4196472d80b216f40248047009600a4008800b0026341c2c688cf0e5a30fc64f808519b61bac13d875723ae489c65b4c3f8096233c02c80490052341c04286ed0dd643cc3ab91d7187e4e846978def19b609ec9134c3f8092341c2a8858b046e34ec1518c0b8be6301e32786348e5b233c02c8d071956349c6d98c0b249a48049cc86eb1b7e370c3ab85f30aea19946e385b50f1e11bc64146d59a0e0f9400581ff00921cb46728c07009600a461f86d5189a067404486ed21e644146308d9326ea348a630c00b03fe012c023804906ba0dac17f80291a0e318469391d11a7e351c32a93c498c3341c620939d26be09ec6e18dcb18a319548ea4c4d9b6634bc6cd8c498b164eca620c58b26651b560058d0706de0d9412886d518aa0afc9798966987f002c0ff80471939301e005858d187e301a396c4230e5930fe128934c8e5b) (ReplayFast.packedGroup 6 0xe7c9e25519892e19b23f4c7e90d7d42b629090acaa2f1aa416f8374aa2b007400780e6aa2700740735511a12a1f74881550f8d8a5012a86c37929ad50c61d39430aa170ff4226550986fa536aa83c3851b9d1fa61c587e8a15b0cc485e8d3e9bbf086c04f82668fd31f843f490ad1bbd5416102820704bd540e01f80e6aa03156431a54ff85b60c9aa7ec3ab29f70e3c1e354278a42509aa6bc39f29ad53e63a894f78fba504aa7ac5e10cbd53ce07889bea9e31f84a0954ef875250c2a76c49f03d953ae2de8574a9d30d6419354e78fba351aa72c14114550b0e11d82c2a9c70eb411d833f29be1c743f38c8128ba19fc310927ea9bf0cfc1d28533196207b4078816129be30a2a70c2bb0686537e1b48c7ca9bb18bca4554a9875a52a2a6dc39f29b3433c3a994d786660eda856c38b2159534616d8c7ca99f0cfc05a54c786b60f0aa56c2990b3252b2a61c243057152f6310877ea96b0a6ca59c0490b2608b2a58d095196152b6021822ca95747ac3e790c0a95342543ee91eb06d2440a3dec26f0f7a1f8438c9102a94b1c543ed90e0a94743048699412a943163c2f285650ced516e2c9829ca84f509c86050ad8e1e1f4485682eb2141515686787528f7b0e2c290870f0fa21ef2881c3a522051ef652e87bd0d654c1e0289306a87f163c33b54278fb20ef469f5419801e005c05552f38a420e2c9798a5ca65b012499654158092011c17f5375a6ea1d42a06c5e104cd501e020825ca40b087c90254018a660e940f64cb1874a32c29ccc395273108ae115804305fd4ffe2048d22a733053c9cc9458a7f328ac26f8be4a7db1b247b853eb871a41ca5f8c61b1f5513ce3068bf0895713cc25553e78b26163c18253e187fa49a629d9268a797188407882bca78b47fc35f53bf84ea516a9d9c209040e0aea372d16f27651936372864ca77b51741d2853327d508ae17f938d045518ce2cc86168c6318c43198574a7771884a2e53b9830605f401353b3857a525c12180269beb1aa46fa47858f0a129a9d7c4950a25488e1ca815324451c6e1bd83b883471c6c38581a2a73f11dc23a845528014e768699296a7334e349cf82fea3d714cc1d290950fba47aa9c6c2ff0b3a0c0a9c1c67f09954df60208156a6f31f9c38e8c3ea6eb1f74640536f8b32437a90ac15124294dae1cf83b8a6d342ac1dc5361866e38b29add0ab21414d3622e8d22a68f14fc84f52f38e2a4bca85ed0bd076d4d0e0b887bea67707e456e533382ee50fa179c36905e60a6a993c393044a49ea98dc5c50c6947be33f816123dd4c5634189bea6230e2c85645f9a87a17e42ba530d8d8a02d28f6c3a50a6647b4a2e528d874a4a328d2c38b23494c1616a8322a5e71f6c35a42af9e6e3ab41578f58a54f0e4c95352e38bae15d296cc3fd0a7611c2969c03f015937fe29d8dfea54f089c2c78300a533003408b52978746504a360c67f0d814a3613782b921ba03c4310928d19612be61138af8a52701b4974528da1265172943c52f1a8d440613791009b43184c6d051018762440293dc0e3053149ce28e84610d6549a690b84c283a704ec0e9526786fe1ac2932c6c91a314406317910083a703240e9525f8d9a3dc292dc53b1955492e10c829c9bff37fc261522d87fa1122911c21f05fd485610f8304a40b054417f520380d201c40dd51ff9bbe1fa28fcc3fd08e947be64091eda12607b28f5cc81277e07b28f2c753077138361058e0ca3ab091486e5103a8ba440c65851c5a1aa29728d2c7d10e1e148452e86b3019217ec99351a38d963d7a8cfc17124f5464e3378d3a822304448d1517d8a421aca8bbc7d10d6545be089924aa15f073416b90aea2c314841c5916103ad043e27281c08213043c084516b844a05441825161a1aa42828adc22522fd456633a8300a2a701dc12351438cea0c0a899c14b02a6009a88dc675060936de2f08db6a223425c1dc50e98b3a19d2813c39b073a2b12812c18502bd408621d84729e270da41ad8300821304240134e178292009a5b9c60716e5384e28e8521151917e622a85f89c1b0b5c0134e038e1a42540f74dff8a1211c2074c1e501d2079a13bd0c704ee0dd2074c04701d137e610c82609beb0b641ba47af8f5e1c926f7c375218e09cc2ba4bfd87b22ff26f5c2270539379e3028faa8187030c13c4de3844a0a7268bcd1705690bc617883749bbf1ba41db4ddb8a6207ba6e9c39d03dd373e30294549b9709d46144dc784de422a6e1c6270c5615d26dfc39503c936de0548db38432099a6d7c53b08ed36861c982271b3709bc14d46298c5218b42ba4d9798da50326c9c40b24bd360e20592229363103c4d84d7b80b2360a63ac5ab18e935de02c94a29adb106ca524d69807a4c326b1c41524b51bd62d486f49ab709349a34d5788424a4a6a9c42122b5353e02c922c9a9301648b54d478746509a26ac58909a90a8601782a08583024c1604d4381fe5202612c02d184934fe1c193e69a770e4ca034d3380724e72697c07b25e534ae01a92969a4f017c8f2474387a61d0a248c3d309211cde101873685a7080c16946db84061b6a136c20104d9114e1e88452992f0e1c64b4c818a66320252ec38b14b9348e01e9360991717046454d1f80ce4eba68dc0792951340e01d91d099ff01ac9dd4ce5872e4f2a66ac04f271933460249310999b))))) (q (q (q (ReplayFast.packedGroup 6 0x36a48e5868d1b4d382e34d8e0b0d2a37da705d1cb0d2a38426eece0b1b323774923869b0d3e36c46f091cb1ba1382eb108da30d36382cb118dc123961a7c6f856238afa1bd2b10c5a90c82491c2e9857b2c424bdc6a85621a5ee35346b3869f23963562647c57d0af63712247c45d0b06323c247561f8502084ab0ec05f05520f9274bc2811d2d586e0368043049602ba4cfc313133d5866303860d1351585e1c881e087cb16ac1f25603873e1464b0155418a720eac0af42178b16085a996c2812a81486e17c932ca38f00c42d491c72509417e035804124354116b0b9045083e417ab0bc4130816413ab0ac75723d1584e03480acac2300ac042560f805e02128bac5b722e91ec612c8fca8f23118c01b87b10f215836241847f16692dee5bd960b8c1a2fb2b04d53728c1085e10b83e6ac0f01b4123502587564092b02c2cb0e35580e1bf8c772b321e543ce87d10dd258069338691076d57fe1c792dcabfb0dfc165860728361c6aafdc5d70cb157e61d29412abef14a42678542abeb0e0c0eb55f380e62142ae5d5cb08e954661d195989363016c4d84c4580c231126b6c02f1ad953461a194d0a42b0d2490a4e138a32384a26ac03909a9532e2c794caa9370e0ca4d53bf821a4efa1b7c2df2a310d761b780950bf60d7414f52e7a93a4b9a9b9c03d26e530769d98c1ca8ff14eca3f548d8a66523297ec16125f9154e03885528f9b0f343e655efa39a57ba85ec37d2179545e0e69516abe31e5463b55ef889613baaf6c9b509a2294aaf5c10502452be62c78af899070e6c641511d8a5644742a155cf896e573aaf2d5e501d957a672984211cd1579e1c486b0abcb00740ab55e386ae0c9a52dd12114b545de1bf9176abc3005400580eca4fb081c93e50bda17a076238bc1490e2d577e28c8542abbb14b42a187930fba5172aedc6b30fb21d3c63b4c3f873a30fa848cc7f14ba0da4848513b873a44ea61ac52d074a30d2aecd57d0bd1575e2a084eeabab14142878476aba7194c23a55d18a76130aae7c079080d57362e58574ab9736bc20345f98aea09cc2fc55c98ab2101aae3c52b286d57161b083570601570e0998156ab730814adc515b87260a6c8ad829eab834e1c22555bf8a0a143c23855bd89b213744974809901a11f4404520fa26607928b5c2ab241d0bce1c9822522d60bcc17f55bb86fa0762adcc209053556de38787532b6b0e7c1db536b86fe4daaad9c5990c3956c62fd809490ff0e7c43f4717892a1c5aad7c37b073e0b141dc55ad992e1c543ed9120ab57136454155a982f64c124b2c96512c5569e890894aab4b441c1f486d70b360c12ad1d10d0cb1474e2ca91d30c3956862c785930601483e2d8920eab2f565c1f5559fa1de1ac2acec4cf15dd0bce1c982f2ab37145c48655998a5630d2acbc39502a6012c0f055958a3625122b5c55d0ad5564e2a086c89bf711742c18dfaab230e54706830306020814899558f874a22daac6c37f2971562e1d09570ab1356244a5557d840a55f2ac4c937192e2552ac3d29d024556165588c9714714c862b0856f0c391c5e16b93208ac715642b141eb8a5a1c5c0f5558387260c0a6f7c3931bdd560626c8a84aaff029c091557d840e09729f1c39327c555ee099846c9c2f010470b80b0aaf30b5c183557780820c1aabacf531f2a3cfc97b8f8295332a6454f42f589ba0bd2972c1b103564b92ab9c06f008602baab8c52d0e2e07b217ac4cf14510bc617a82f0aadf05440a4811092cb11f44b2556d8b4a174aab5cc21069234eaab4c4cf17a9559e20385650931559616b81490271558e0ba84e5098555862c992beaabf01c40399304aabb14649334f45855a0aa47a2555b89b22672aacc5650ab219d28acc20504164562aabc4dd13a54da61bf936924cd45662b9856122b155561bf90be9f771f448904e9b9d360a147dd555389ba284aaa8cc5d03dd21ce442912110e5523e26c8bcc95370b144ee4a9995360b1454c538d8a5a0e74a474665860619948a146a589ba1a928a1d38d2285440e3ee909504de0eb4881554f820a07d2a9bc0170016057239cc7392891549605181228fcb0ebc61d44ab89564382326c64d0fc95396299954ea99f5394a67540b853e0134a0554e58722539aa67d4e5299e2c6aa72d4e5065e02d2a73c3a7078d5396a9b94e48e73539c39c5199a27e16e48cc517d87161c3c3e88a5d22fa0324a92554f870a55366a390d31b9d30e629f83ab1871552e11d9432aa93434c35955478c3e550c80655458b3a19daaa1c67317891cb6018872caa83021c3918212a53301a494c80aca4f7086c93d553f81c605340f0553d88de111aa9dc349043e027c12e41f182c207c2a68c16d29a144f6855913ca04b14f48125455873e0de4a2a54e582b23b6ca9c94e5138954e60a08a92aa6f0d047b855358c0e4de203ec40500f954ce1bf86b2aa6311745f0534382224d0c01351458b8e4512a97c6732a5b187c7d9552b8a3a43829bcc6730d5d1ad61c286b4a3df03c423a50df874a4de4a094b7f875a08ec1d2853318fa47bc1924b73a1be17cca8044f389e618145b944f389e62dfaa6cc38329b14b8e2ee92e2aa530a642f995278b321852a2ad455077154962fd829c8f7b0ea41c787bcaa470b7419255218476547e1d6928ca4f313dc93c551d8476546e1d690dca78b) (ReplayFast.packedGroup 6 0x4c1a646c23319ea322e2058cfa9363102411991071362107c2058dd0936336c42098db4846710244d88cd9191a3374045804300de02c46aa8c8b036e49bc1194d5599b213246464c37a39630da66ec221099236e266cccd9044226c46a68db899b326c42048431220e1aa46da8ccb23ba3722665c6950d1a36546aa8dc4991b26c46a68c18986f48ec0db8302936310846828221840a164ca75408b8442022c124824d040a1cac2ce8d051a1e1a6c6774221844233ea465c03125a91cae35586a907ae5732369cd991b3d17266ca8db90d363712110c5c90442022c1268c230492305435486d30d3619d461746d38116093411085c91846092460a859d2c4917262e4808b049a34122e4c08b0da637742e4872b0d361a54b138e108e57022c3698ddd0b9209246d38da88da710742d4805b011609243698d950e563234942472b8062232a369c6d30116092439589b1195a37cc665819519b21a5470884b9897230da665c41d00b6471c31b8ca51c2932b635490e88e571b4c6e28cdd031a066c0ca8cad0e56332a66ec41d0b52016c1fc94cd0edd1b4e04582490da61a6c6ca46d38116092420e85a900b61b4c66e4c378d5230da66ec5a9250a1a6c646c6371b5930de2e4868a8c7b18f46ac8d551ace30043468d6a98031aa48ee463d87ae1aac28783730a0a13f410286931ad645142ce86991acd022e0458ce68af7103c681408b8af61e8c3ab82210116323431e8d55185e1a3461983170f6e30022bdc22101163234608863d0b561aac28783730a0a13f41028c3718320f542cf864b1aaa30bc2bd868d0ba630cc8a29150986f08840458c8d0c7a16ac66e8c2f0d32307c354868d186630dc8a3840f183647762e384b50d15451e9428637067e1b1a66ecd550115323631e8cdd191a107402c91469bc31db49274c8f8d563ea463982950c65323666e87570f461ccc378863d0b56022c35491dd191e32346ee859f07aa1aac28783730a0a13f410292430af637846f991450d263842647cd55191d47d62be842923e9477666e87570f461ccc378863d0b56022c6aa91dd1bba490c02c85790af63784703842f2c2210cc8588c6ea48710bc2e9864b2c4547760458d5519ba1d5c3d187330de218f4647cc8f085e16ac2e991dd0c9635d28eec059006202126aac6a91919353e2e9924319ad33769d4863c991b0be4aa248338b86375231ec08b04ae34122ddc63d134d022eb178d0506ce0db42dd82050b2653acb188cef19da088435586a91bba15d44198db10062108c6aa8d7902c21aa4045867f0d1612e40c3817b1ba206846a7881d190214cca28408b9aaa01646f294bf011520ce1b3836d064a323420886a906be0d9c345849b097205ec66e8d59034220cc2f08c951add33769359174991b1aa46a885b72c663724345849b097232348f491dd19b958ce6a885b701161ccc3b6805b0d06105c1fd5631ac5e08841028c230b2658cc6ee9631183158ce1b3836d0b7716ec1925631a9d6306c60691e10816306aa75c6ab0d520f5ca75562f84421734132562d8d56143c1b9850509fa37246d8962b87ae4512b13c59f0d5219d2b12c69b185d588621991069b4f1a34aac8da69b5b32946d64e0b8d5618d4151873488c7118c1f14d4d8812441a676c36d06ce0c8a652c35f06ce32561e186c6991b323460f8dd1082236d2646cc8d1832106c6d84c8d881a109c60d422186ce0db4125825504420c8a645c42b084236d2264c59f099108ce6e486951b290886110840904aa092c1b3836d046608e63d68324846708841198409220e08d620a84211b6108ce12c8d048443096411082350466375211ac22104b2382c12592cb1ab908ce11082591c161d5c1258d5d1b0208d464682a900be08ca11ac259049608846c08e0b0eae35742378e010b620aac11a422184aa092c1b3836d0646092c12a8e0b2c4a322c3d290f30472168c2d582212c4d08e67058757192a08e464a824b1c1644dc65283f91aa9329612582551a9a382cb128c8b0f4a43cc67696208443092c1eb80430d561aa41028ddd0aea35442ce82211ace340c65281a7232933b61eb86ab0a1e0dcc28284fd040a171c8a28ddd0b3216746a88d6119da359a64ac25904960954705962519161e9487987570d56143c1b9850509fa0814000962b2c5a0f5c2e3926f0f5a45146ee859d192a35448e88d66992b492411a82ab2c5e32148e88c94ac5f54f4686562d849633ec0338ce6ac570db41b3824b04aa0c92b12c7572c4a352ab14cd710d2a3632b12cd710d2a363434f8d7d24de47a46bc4e0b84aa09647058d811ae21a6c6c5859d0d2a43d46c656238c7e35e42e18d869c171e8c12a824b04b2322c6824ddd8d561aa410283d50b3e15d2676c58108ba0f7a645c6ab0a1e0dcc28284fd040a322c1eb87c10b3e451470547c18f8235346ca85ab19d91f061eb86ab0a1e1aa41b9850509fa08143e091450aea170c6ee86951b91377692386951c1d1f062cc859d0f8216ac34d8d668f831f046ccc69b1c0d322e6ee96252c4e322c1518d991aaa588c6a84d998e6a33b46d84c8bac4e322c6cc96231b29589e2d485ab1aa9322e35587c12c4e170431a8637250a36f46458dccac4f1a546e496231bc9589635586a9040a0f542cf85750b82382ab10c6951ad5382e705869f0d2636a2705ce0b1b3a)) (q (ReplayFast.packedGroup 6 0x2432450c3d707aa111c48f85e11141247e1ea83d7088e11242b3855f0bca029c0e8856d0abe004c010861501ce24346d683d5123e37462308f78923f0f5474248438902247c40a84d1014a210a6e4c4cf09ba20f405288109b730e2c6dac70f0fa236c69398a5c9b5b117c22e8cce9b5343546324d5d8cde04ec8b04d278192333e8e28c648c1f1614996430f885e15f401883e30eba333a185c30f0615155669385550c1d35560a08a509a9f01b491c4ccf80aa10bc0424cad80ae32b2665c05b005e333a65bc57f0ba532b60178195010d321602c96110eba118a63ac39127a931ce1c486070a321aca3b1c45f0ec531be32c829d16d9118e2c18462893f162413f8b9f2669127624e8f0509423e3224ec49f093a3c3a635c5852c3d315e2bf86f4974b17cca808614966f2d042e88b2c961300f4929491180a2088465b939291970e2c85f8c648ecb0aac5d246d38a821b1231ec43f220d1726b0a86ea8b7731cc34a8c52846701642dd4221a70e022e1028ddd0c7a1cac2bb86d304422444119808b1b723604018845d07c61924968408b840a377431e872b0b3a022c62a82a30da60884488807f0466172422e87651b162c9c346844f180236323b2c8cb0eca1bcc3af8741006219141678089091e1f0626e96028b9308146ee863d0e56167411085c90c7a0c546aa463d8da63774110891104662c2432285790c7a35d46a8961d00b232143e4846f1b8118f63698233122237741108b090c8a232c87987a518ea352c31e87c0961336e46ae80310b0611743cccdd107c51b4e6ee8221122208cc3cc8dbd1bfa00c42be86d31ac236144b5c5ab0c96353a369c799040a1aa43558ddd07ae25ac70285c30aea167470382211bfa1a347d483150da525ae3cc8ddd044237f4045837106ce188431f8b091ac2315432c82bf020e25aa584c7991b7a37741108dfd0afa244411980590f9236123cccb091bba08841eb89110466022c35482051f9616646d48dad287a1cac2e18b3708be318c6358c4f189615f43cc4b37840a37742cc822118de332c6dc4b099bba022c1b88367040a2cdc6de8cad0b3218843958d75057635441558b08966f377411083d7122208cc354820500622cdc6fe85991b5236b4a1e872b1b02168c2e18d5d1c020aac6e44b37922200c403f8ddd04422cdc22782330afa44ac3ad90f30eae1e9462b8da91bee18dcab64c579222315c9d48d6098af3774102872b0b3a36d259bc23301162c9a488cc6f040a2cdc2c982211b62315c7088dd908ba56fc35586a90b7215d448886531bd1384663782211b5219546f44c5798de2cdc1108d790c6e19246d48dd8966f31bc59b8cfa9737143c282914c966f022c59b8b9b18ae309c60c8fcb1b5237dc5fd86370b4a355a6fbc3d701161aac35482051f9616646d485750c6e168c2e18d5718d532b61eb86ab0d5208146de8dc10b32170c2ba4c5798ae0f5c3548205195a37dc34c86931c0e38446d48dad0b8e50f26fbc3d70d56143c1b9850509fa08146f68df30b321a348a28df698af010c045836706da359a5cdcb3707ae022c35583710d520d9c1028dfd1b723f2c2cc8c630e5615d46c0845f1aba170c70082bb05562e6a59bcc571a0a2cdc67a4d6780de10ec93780b1238606dc1934b37966e117432285fb21ca022c62a862f17d92cde22e86450bf60f5c119808b0d561aa41028b370b8615d42ce90e91ace471c34c8d58a38f10ec5ee5197836e02c2874c5ab08ba19142bc85d3267e1e9a62bcc5707ae1aac3548205184630ac2e185750b3a30ce617868d0d3230cc6008c1e98af315c60c845d0c7618842fd808b166f196459b4c578c7618842fd82330116081402190e9232e196462b845d166d315e2bc806f0c7618841eb837106be0d9c27e8c57238e0afc6428c552c3a35428e3c119017a45fc0558027028e079262bc5fb06e20d7c14f8c5708c20a0c5ba51978c7618842fd8d750cb2451e22e8beca1d318ec2fd8db908ba1884872c65917d942d603590b492bb0aac4ae4ddd98de33ea6e8c75d19ad372602c93509b6b381c3468c011f51332e665962c9b5b1aacad94da98d56549a6d3c50f232d31be6378cf49b3301849274d559996372265ac6532b7d31be637808b1b4d323e96a90e51aa931be119808b18de323c59488a1196a36646fe4cb581161aac35482051f96166463185750baa1852647c08b191d31be0458c6f191f117c5984c6f996a32b42d4813b0466022c1af836d18de340c346875b252244dc33986370c962c5c647903706060c546a54d558b5219149424c6f8116381c7e58c6e88c700dc2314cb5996a0fcc3558da908ba35542c98d990c2a193cadf4d998b2608cc04586ab0d5208146c288a10aea16fc2dc8d6125ee38126aac45f08ba022c17e8d551b5a022c17e8fcb1b3e36646fe4dad98a631bc34d8c629aab022c1f9823319ba0bdc2cc93c118ce2ca4223844b036a355407081589b53022c5984cb581162cc4045845d08be32d47e58c3c9b4f11745984d6b80b600b40cd80869aab010c17b81b12832056a66ec04d26c933663478d8a93630aac5834233881226c48838233191b105c2058c18846726c420491070466306c2118db0936326c403485050466143c239447b8a0a143c23d4c379baa102c6dc49b18812022c02180b106be0db464689b1186e) (ReplayFast.packedGroup 6 0xaba2b3c3a70acd20262958d468f5f0ea486e40138f5e57fc009480381e2157c1eb8474855f3d1415747ed81c20a623d7c08b12361464045891b0f5e200c3ec874f0fda14ac00d48038f5e423487088028f5f004c2af83d70f5e03842a790ea8f5f022c48d851910721ebc045891b0abe0f5c1d291ef116d1fd619a86a68acf0ce49ac453f8a76132a1eace871e520a147c34025820e0af2010c3a729d24b7200dc4dd0a85004e045891b00262024acd856700360f642af95cb01e20f5c238853b020e37748a793ef1106240426788b68027157c1eb83d908e24b6423a853f004a041c0098875111e4e74439401387ae157c23a80f100261334010402587ae157c23a80f107b211c429f8013099a1fd4010c08b12361464ac7401387aa0f5c224808b1236157c1ec959b08e24b6423a853f01e2004c3fa8dc92b1d004e2af83d907ae11d496c83d508921024045891b004a006c0098021020e029c93e880d2ae915b61b8856c907b434c890481d866e42f22afc55f1023022c48d47af9bba1eba3ffc10318b1157e3ff8ddd121a157c408862f0a5618841eb851708fa220c9f7945d223a1f9c266871d0e9e07bc0f680f102c249a4afb890090231ffc2af86210c5e204444288750a2e0e8c88e84cd10de137440e48118ffe14ac31083d707b251741d287e70e3a07bc07884730a762034acd911c901b1334437883c8fff14ac2af862107ae006c1ec8021101a145c31787ff07461afc3f3874f18ee045c239853b2bee204263bc6210a56157c406862f0ffe0e8c35f87e70e9e145c63b880907ae006c00983d507b6133422384490bc202ac6478dc8878b0e341e2507d871e4f74a7d422d845a0a6a81dc2810f1115c60818570a05f5524a2e487f88be11747464843873a581240ac815108641fc348902e90871a3434d903a902b40e4841869520f9157e045855e8adb088414d455f9236566c2b3856d0c6a210c2af84cd0c420f5c1ec8815020e11cc29386c510fe0ea487b95dd0f5d4606052812290ff246cacd85430f261f7488e945d10fd241e36293d4870f0e1c14181d891f308841b8835f0535210e1eb83d90a7e0454239455f8c4215b42b386350abe07e4045891b07ae0f641ea852b11f21f9c3a7890d0a2e150c40a8449020e210c29d847291f3022c48d83db0a561ae4a2e867f23621dfc447455f8116246c2af8907090223e240ad1811029470e1c883c2a3031204406509786fe373a61fcc3f212e52e21e5c3cb076d453e274855e908f13ac7cd483989ba20e23d7c7af108d45369f28794a28b19cc81c483d89ba133c41e512b84424c22868c2590bd142ee0bd84c6a15756dc0eb504b82b60782822d0ab29713f5630e8fa69c170e7c70543c586720f127c4c4111c6939467168f6108223d8a705c37929f2535a700c6831b5b43446404347868e02d267cc39125b933ce1bf90ba991f14f4ab14c21814a070a5fecc211a75247e1d1911c91ff0e7cacc48a18cfe131a437c3d707aa247a430c2590459217624e8f068fe70eac9ca47bb8752453a2afc55f08260f543dd83d71ee5157e3f983d707aa157c450886104a621bc5fe8fd511fe411431b88610ca6195442e92372091322e13f92f297fb102c45048ff91fe44ac7c848ff9142103c1ea8f7491cf571484748a187ae3e0a2afc3d70abe3e0a437c40b1fc5157e20485670abe17a41ea886090cf09fc7534861882a102c823485d8816412a3f9ce510fe5085e01e82168fe70f5c1ea87f31ca6102c72f47f387ae0f5420b8423207915c61d8909881171ebc2b6855f07ae0f5464588e711fe217404585470a461854430844910de18147bc845f1d1a1fcc08c926c81171ebc64588e711fe21742af8025002615c41ea91291c02139c1b6835f011619d4363886703ca056c19c830090bb228442e852317fa0f5c67d8e0122512ff6450856d0ace0f5c1ec83db0a6e144cadf84730c6a0adc7058ce691ff346464583d907b6219c2918cf291cf1ebc473852310cd239e8d78c8f0f5e322c36188ff19f2239a47fc7af1916323c70083d707aa111c3298bfc91cf380445083d707b20f6c42e88e70a4646041cf85131106149c29a945d120223fc3f386830e3a3e64a768f8c99f318845fec53717f9323e45083d707b20f54282808b19ea346467d8ce308e200f432986511a0a323c6844cf38a6e144a645c1c910cd22861eb88a1191633cc2058cf899170f5c6454cf3a28a22841ec83db0f7615142a385128f770f5c3dd48a187ae0f5467a8f811ee633cc2098e011ee91ebe45084090ace157c8e187af0bd11eee20f840b1f051ebe45091c3228a0f5c1ea914d0c6e194c32a87bb084636b42058f871c623d447c4858304b24aa401e82810f5e587a3ddd1c307ae0f547b98f4f1ef63de420b85af0bde38bc1298f3b00ce0aac3dd91d6a3870f5c1ea91c31ee610547bb51c3881610847c2514da25622828a2c3d707aa3e042058f8ea25710242b3855f0bc5394621683d707aa39423d7c7af240d43a619994b89ca3107c2098e509b5336a498850e585aa0e4ca1550b7867a56a2708c20104060d526fbc38d05aa0ce463f491f814a112247fc5670ae21a2a450c8ff123e37dc45083d5123633d47c08cf31c03151c2a290b69bbb0f5c1ec853f1bb937de45084cd0a4224346dc95f09bbb0414239491f9b5a))) (q (q (ReplayFast.packedGroup 6 0x48ea597c6550c2d1d76695875d2c2127c602c960e920b093c8cb4233846633aa3fdcfbb0ea508d611a8c368e6b148485e461da71244249d3450b8442338c6868d0526fe310a119c50b253e142c39a82331a32088430e87fb120a27c47e48d351a723024696805b1bae00a495c49f1844227c48a88aff04c22cbc3d287a3220a44dc3818001005e493c60d4b2f8c96315c65b8681062a37924f8cdfd184637542c289b1882e332a482c7350d56165c30b86512b7d1fee39a82210d561fec2cb90b10c2e18dc3288905181234b46238bf91a79241613f8c6317f64bb462d47fb84421cac3fd8d391bfa376447bc64b25d91fee39587910096088414086491a6a34b402d92b88e5708846048281184d1876119850b271e187439a87910e5637f4631864908c22dd44ba8c2d0cb11cae30e87910e6a08843fd8c2717f6118447b8b01116a166c39582608ff7192c21787fa91ef192c3c882210ff610bc6194791844223dc3c88d3891ef0a0413f8c668ff731bc61689728c3b1cd435585970c391cd6110837106be0a64858856c8b8319445b9450b846634142e08d1904420dc41af864b19ea108439a87fb0ca224144f888f706e214141b3836d0a1600fc5d289b11b4e0ae4655824f062a0c4c6b384c49363004c01f836d0a16046405e92e5015923de0378b9a8ff7343441985a50842192c3fd47358b8233d439a88338442338a39acd19046620cc210864b0d561cd44d188f726360adc09148f7840e143c282847108ee1cac07881050b2a2ba4687868d137d1cd6210857d0ca2343439a9246906708841308ce7084215f4325822106e20d9c597865105762c1c1558d3d185600f44b545c199ea08cc11089b1169a16845ca80131066191c11086ab0d5211742108be1161623dc32c8d410aea17043468d449067004c110837106be0a6c35586a91a6a0a0422e864916ce2dd445a840b0cb220cc2ba4b95802608841b8835f05361aac35485a30aea2e5469a828108ba22d25cac42108ba23da5a6c233136208841b8835f05362e545a685a70b56108422e8b670502351418a8d1c972b19bc110837106be0a6c119832f0a0a0d9c69a828108ba19245b38b750816107c32c86a71baa188423787c321321f74a2e8ab4969b1084323858316161174110933900764fd46504b0b8c8e160c01e8281295d26c61108d391bfa192c01e858b084226c458592850f4a441464c82149617169c2d58fa9062a35824d8c0131bfa088435586a90b4226c42d185ab0aea081c6b049b1844234e43fdc58b250a1cd63d2849fa1e62c22119c0131a32088435583710d520d7c11982070b7e094418a85750bd6224c8de85770b22194c14d849f2be61cd43fd8d090442338c4adc28115fd1fee11087fb1a5236f4140850f0a0a51144ad47fb8846107c3fd8ded1ae6309a3fdc45d180a08848df8b6f05021e461418c468e6b08846908d871b0a35d46c58d8d03fa00f42f7845d079a16b433087fb0aad127e68c823304a217ac32995d484673464355837106ce1cd411985bd08de194c9c042338b7a300411991fd112646f424f8d7d1b0a35d422e841f17b9127e1b88367057616f42f4857704420d7c14d85eb0c6e143c8fe88c900de572c8df849f0f2238147528dc108ba2c023c8c9b11ac23544625841f0f2126c61558b0a893f08846f88d311ab237cc62f82ab093d23261b88367057608841af829b183223244d8841f0846307a4d8caff169a0a044d88d60969b088468e82ab17292326110837106be0a6c6158df11d4a10b457f4233980208841b8835f0a0a0d9c27e825b1bba0aec14d8cb5046630ac6f88e051d4a10b432488af191a2db2119c221119234c46ac8c1f046637b2464c2210c8623246068c09184e0aac1408b4d114e3232464c221085a23246b08d3919b30aac2d88059269e583a464c643119253ac2c885dd2a623062464c221115e232414082ab1a3932d612d8d7d1a96361c60885b1085a32d43d68d8d0d520ceca1f8cd8996b0884690802f00b235f46638197258e021a646c5dd29d53006600836d06ce530260cc2211aa236f460c8d291b8208ce14082328e6b34647538cb504b633ec355850f0a0a11c495785b90b2218d464682a30e6a339a753ccb50bd53a961108d3d050238126eec655225937262ac868a9aab0d9c1b69476991f187c9fb8d0e98ef0cc461f4c1380260a7c14d80bd21fd2c5e1378c29075a0dd463e809500e217ec288829a9237004c1d6826f05aa0ad485781cf06ba5054013955f2985245e1c580d1288d24361b4835b05fd240613f8c1291db004c06e91ce91173c04716818f1d95220e41c89e10666277a41cc335066e2c42408cd55162d200e009859929751446009851103fd157e00791b48a7f2f4c5df8e0b17dd0f6e1ed846108ba3a921edcea708be41221ebc14f2855004e00988031115004e33f801310220f5c1ed817b0a7d022e19e932a8027004c04588390abe453c441455f8abe200e40189be8abf1a0c0458013229e24021ecc4cf2b31004e476871d0fce022c48d852b0026157c1ec92d92872245a476c88b0abe0f5c8f78cb0911720e4445488f8a5650e2442c4a51f0521d608181728027004c4764839a68e204640888390026580c476487386f20cc41db467da71a19f4156911c90df0df4ada480d89fa14142a542af81e2) (ReplayFast.packedGroup 6 0x342633988989083181c4204d0199f63cbc13f8f5699f70a141418f2490070eb413782bf03920e5c1ba82db05ba200c06d80e3004d33d604f821b04b933be67790230d1e40ca677c6910d2e41c24bcd61912ea18144bc4ced84be22422b6c2d512361aa4110856d0c520c02671c0150016039a62ecc5d03d9332e16a833d060533267b78f650d263d9a65fc2ad28b932e60b384d12ae11efe08287be83e70ec408181f2996b18346374c478762311a654d26908ea32960b0862123d932862c790f4993313bc7cd4c959f761e52647c4d10a8531c61c885231c4e31c40f24c6989a231a2646c39f066e31eea0987138e2621ba638d541185e3322637c37f28360ee2633c3fd2ba1200e137880298c709bc87d880385724314401829898bf1e4c62dc7dd2bf1314e1be90aa989f041ca924c4b873e0de48564c478a724574009815e83470e740d181ec98870cdc61fc37f187d30f6211875c986f0a341498374986710542429157249d1e6601884230f3130be05e8047002530b62139376985716e494a4c1f80be475a584c58b161130760c78b52983749248b493b4983317cc2e1836c810301540158080982b1f843f3870f0e3a07bc466d311119a2972606c4170111004e009909a9813004c8124c058026483a600c0132b212fe60098dee8bf3004c2fc4b9b802638325cac0132add2dd60098e1696e7004c8994b2780264ee2589c0132685278e009919e8dcb004c3724631802618c24adc013273d21860098dc28f23004c8b7411180260442084c013021109de00982768c73004c60e46298026278a2e5c01318e116ee009943c8b4f004c3144185802606122bac0132745154e00994248a17004c6cb44b980264b9a23dc0130aa50f86009917a86db004c2ba40278026009a1b3c42326990c7e12b956084730134985423580862182119cdab274107de11983e112b607dc18f836706da08d411c8cec846b08841b691510b9a08d41b3825f24c60c8a1f2c5190a5656642a1834f2b3d0c7e0fb83e10b9a08cc110825f063e08cc0fb850506ce0db484c83e515421f9c1d285330e3a07b40b0832287cb08cc0fb831f0a0a0d9c84c8d5519022a8218fc23307c207dc4ad84cd0b9a088418f826308f62cb428c852b0a861e4c3ee8ce7180a338c02c857f1aaa5664a8c86b9069e0f9431c837088f708cc1f081f70b9a088418f826301e2256c28283671aaa26fc6898aa127e248cc0af43718a32576a18fc23307c207dc4ad85cd04420dc4354835f06da01a412f923b05fe2c4c5b986770b2a0a6c57f91bf0f2107de5ba8b9b16ea2e5411983e112b6172c2e6837306ce0db4036831f035a2fe425c850b03ee11ea18fcb75172a346411983e112b6172c18f84b9044233ec6718d0d197e15fc0328d6289730d9c282806d172a08cc4ad85cb0a1e0dcc23984b9023207da25cc01304420dc41af8d190d562e5498d865105361aa48b68b7504661e445b385a718850c7e00985cb04421aac1b8850f0d520d7c28284b9063e45b498d8651053611cc606879116ce16ec2d3c22106be0db422f8461164e367c69c83011c0e0ba45a8431f8972172cb14831f0b4e30243208c010f4a20cc8828c0d06be13f49bf8c53224e30f402081e701dd303601f93369813383c34a8da2863f169cb148d0d0c82300418f8cfa9803088465b8c00863f1e8c89b831f18f5142e2858cea9803349434a8d4496eb08cc1f08b7512b52fe603681ad01462d6a5cac23307c2256c2e58b9522a22e545cdc3e10b9a08cc110826716512e5668c823312b60f8465286370b9608841af836706da01b45ba83c30d922e5490f82ff191d2e562a082a3044233ac67d8ce312023114621811918f52dd62e5841519f5172e1b68cab096a0d9c2e595cf064d169e2d385a51c1d2d6e974832696a700bc02b8086964f166c2ca8dbc92cb434c640495b87c208cc680869f19dd23261d986c68e5733bc1748d0e891f123c5a9860516b5123e306860717810f8668282331a32088435583710d520d7c5ba8bf9287e123c65286550536232439583e112b62dcc8f38965164e108c6ca82e91b892c9e57f86730502381a4b2c2211a5234e4211845d164d256e110837106be0a6c5898afb0846105c4ad82811a5247f4696495b9b7a47f46ec472b972a1cac60848c9802655f4971472b9626108c20b8d7523fa35e21f0c221182a302439583e1185d123e68c823306be0d9c5cd848f0bba3252247c6a917f250fc5cd85910b1a15642f58653091e35f45ca8c11085a2ed2247d5bf0a1e18dc4648c5500f6572c083895b044230246988d291a7210b44b28031091d256e4ad8c0d180230bc2118dc4981b36746ca842718293006174895e92b708841b8835f0536256c6cf8dbd2762381a5cdc01304421aac3548b9a97f3004c11086ab0d520d7c1b695a117372e6ca7585750b7e2fe412e85ea97f3175c7534b9b8ad257625bacd19046634141b3835f0786143c2828b7517361b1c8db865308e12dd668c823306ce0d7c1e18bf916e92fee2c6861497f33464119836706be0f0c363850f0ca61414238823306ce0db4937832697370d9c1af83c316e92e561108d711a420ba46c54b758a0a13f42a486c896e708845b98d251a820bac6504b7399720ba41768ca8965f1634597479184421e446908c4f050a36125a6c06d04a6)) (q (ReplayFast.packedGroup 6 0x55410581d10509082e2b785690ac2081c10485730416218c0e483972b7218541d682bb04ee229e3288d18913345f43a9489186924562278c4f1104745dc3a947f98a3a54ca3f6c3970fd905560aa88908d6b2264a5c41559046158410382090d6a3dc4a828f3902aa10249578f6b0556229c1d682ba8d6b08243fc86b510e30eb4aa546b5867622ac04b88ad0d6a208c453839b076e1d4484a87dd1c1622fca4a887111b332fc6584823865e23644118d310ff1236619b8097115903960728faf06ae1b1c45d809681cb236436380e491b315bc2b4918281cb0d5c2b785611a7a3d7c04b83ad01c922ee2b785611a791be601a86f904250abe15788ba91af162c3cc48d38a3e42f2463c4e70a99230e6aa809687770b241dd945e91830ea46aa48bb9d563adc1558eac915f1384894486b909a188c435488786fa147c0eb464d8c9a517243bc8c311ad0a1643b82851186008e2b08011004615cc102815722350a164318877073e0cbc1be83b7104e1d4c337870f262204ec14288af121256b445d487790ee2304431833d065e34941be882707320e74a49888691832304461c863073e230c463833311b9231e290837d040a0edc41388cb217a1d4c141917d1a41230e1cf85211a4a4da2460c877040e45641ab95a8916b08241058d0b1a1a0dd2454c39311510a16692828522c122be1058205245522a6105820506030c0417fcd5d05fd21de431839f0ae615a43458207041622a4197833306520c940b08357075e456443b88e12826424ca0048a9922622961cf8c7a91331d4484a87dd103d216e08290a490971464424c37f066641148704841a1de57da41fc4e10a9920d66808e8d19f634b4740482d84fe35a2413d35b076d207e65893cb28b91fde29684dd2bbd1fd6103820907622cba35ac37906f622aa142c8351a8a23720aad57d186222ba072c0e5114e231c16588d281cb039445682c91185039616282c711e1025e1d385610ae6025c846867701ca34941028d411b160a049908e0681cb42342b08573012e19dc2b78d211b16385407286c30c2e230c3248e0681cb42342b08573012e19dc69088911c2a07dc36285e1067e541204bc5610ae61ad404b87f50fee209c1c683910782039433b81551a4a0a1412d881e850b17ec32f88411dfa34a40a08d3510d5039604b87f5104e0e441c683c10fee1ad41a58d250ac215cc33b85fb0ad20044102801f050a039405285e90cbe181c45248278fee1ad4104820b06ea0814670828119d11fde84687f5012e15841038011041200642b9820b0fee0dd40ff8d590cee046415c88a91a4236246b282a919251fde2b08573072219dc690815511220d2c6b041558022008c0d881548feb1ad41e187f50fee230c30288b4902f18ec35f47f7871a22ac1c8884b0fee081c1028cec8fef081c104820b016a46ec32988c121820aec3e7852b114e1f741d187f68feb0f0c04b86b50ac215cc1028377071a0e4405a87f51092226429086771a12430464582848feb181c2b99505287e1fd42b485610022081400f88e50bc60a1405380e48feb15cca82943f0b9a081c0088209040a007c2f091bb0ca60aec413885310d2216c33984d90a320a14af380e50faa028c37187f5102d209e1028521104e238c46c84d90a5633ec2a190f114b9209e0088205003e209c69880e51a960a12413c011004605544138d51107e0cd40a08ee8904f08146b8852b040e082c416882721420e8c3e787dd0fef51dc35e42858fee0a141418fbc8fef3a641408e9c812f1ad43fb8d63016a0e441c680971a12347240fc0230022055410288491132207c6b8c1411ae134762b08573040a19dc448900d05023f3204bc5610022008c2b98205012e45e433b8d1d1a423d7c1408f349a3b08148068fcd1a3a3bf26b8cec905023b126b1c7f7078d34761408d1c8fef1ad4104820b0fee0dd43fb83c3040a07242b08011004615cc6708ce905022244847809722f2348433b8d619a3a3b5a3fbc3c12afa0e441c68377109222643fb8521024a4304645c0c90fb20ef40ec4b2f82060ae235ac0950d6a431a3f5c42126711ad61c8838d0ac215cc10286b50fd6212444c88910cee19cc64548c59dce3bec1748edc8fd70e441c685610022008c2b988c5078245e43f586771ae123162b78207002208242b98205003e541405a8d61287e2cbc07281191eae3da47978f431f4e0ae475a82e9055223123f5c391071a004401183c104b645e43f588011156029c46c8ccf0ade158410280c91a02185c090865d08de482413f8f55082a3d42645cf5b19163cc23f5c5610ae619dc10291a88d6b0e441c683b30ac2081c00880230ae6081435a825d04c2025c1e091790cee35c466791f31002358c3f54d71840a46a44294d638ade158410382051c5205047648ec71da6016430b864f0c6e45ac76a46b587220e341bb87f7109222642908d630e2a1f6c33986b49ac714848f981d8812f081c10280969ac315bc05a8b2f0ae608147468f691e5e3404a1f88ab05d23e9a6acc0110032007c0e480e503fd3556104820b071e56e4ad8837491cb19cc4724d518ce6238a6a5c673100135160a088629a7b1854adc4d358c0e212a698c0a32af9068e2988167034534b61408e829a53181c4724d258ce62372690c673115520b6339882c9a3b22ac41181411095) (q (ReplayFast.packedGroup 6 0xd47c682371c7a16c47bf93191f46192c30c8eb908de3eb415582310232240474942318b623dfc11b8e3d006a3e3430c8eb908de3eb498c8fa3008a10dc037820d0462302c3ad842b1f31186611b8e3d006a3e342d88f7f26323e8c32584370552492448087311d261d0485882cd05023ea22d8c6191d7200d47c687210c323ae411b8e3d006a3e342d886430e5e1d8c749803f02324bec7d1843d0eb91cbe32186191d7200d47c682371c7a1024210841f1f463e642de95cf1e1e018c4d3827b04fe46fc749472588de3e32390c46f1f59186611b8e3d0df23a4c01f805f055200d47c6806f1aa63e8c2de843d0c321cbc2e787210e4a1bec3a080f7059a02dc31b86491f5205542c6936318320dbc013472f806a3e3411b8e3d087a16f414091c91f51186601a8f8d046e38f421e806f0b7a017c0788fad2b96190c22a89a704f60a047d4858d0c3219547da46f98b1609fc05c845f0df108de11b8f7f08461cbc7d182371efe162c02c8cd90f32336c7d6845d04f6489c7d4472f846e3dfc2c5802f085225aa11bc059006a3e3411b8fa30e5e475c9248fad0f5711bc75c472f805e1cbc3ab91050f564e2463584091d2642c47d44237805e016401a8f8d086a1ecc3f58eb905524dec37686eb220a1d5c63582371f52154485893351d251fae01a8f8d08de33647d647b38f6610b47cc47b3806a3e3421a85910b7a00bc66a95cf1db23c3c612818f0dda48048828fad23ee31ac3278fa8806b00d43d984171c791ece01a87b30fd3102c7bf47b3806a102494d87b2806b1fa401a8e3c8fd300bc8f847b39f4615fc3d987e91c7a00bc4b547e9806a1ece20a8fa28f5700bc3758084806b00d45ff8fa284234b3437a4035a4823ae403480351d2600fc96581190e424dcc7bf844321624bfc7d4825b0b0a31ac1408f6f0072084476c82e9213a3ec201ad2f71f5a1d8c7bf8443262600d42dc8c6b26da3ea47d8864f26c51d763ae91e11f191d7e263849d16551d76118806f260202b412d8f6f0652069c98b8ed88eb701bc1068231263210dc7d180af015a15fc3e4825f0356018c787472d8c82169421787ab00ae1cae1898f0e8d73092c14a8f5d1e9246fc60f8eb88c7f169431f8421250a1e94879857d0fd6348c00080311e6638f41258f5d0f923d221efc69b1edd0f6622e863f0b4a10842be83df0bde1d6c3af91370f661de41fa8625090a0e8c28c83d88c531a7c7b7456d8eba1cb47498c2f1db1149e21f84451efe38f422e85830062016c6af4127866a19cc9e687ee800f00c40938007119e1bb4043427780864d020fdc1cd0aa60d720b9c3ad293a09bc15c82430c52200c87d856d114e188461481fb06ba0dd41c7827727a231640b9872b0d7227844ef852713d11cae5258a55073e1464af6911c8d73148435c8b1116362c641cf84d122391ae62908c4b1a7e2c8c59090f118d1149e1cf852b0fd109de1d6949d04de0ae412188a70c5207ec1ae837506ee200c87d856d1852149c13b8a3129b62a7213bc3ad293a09bc15c8243114e18a40fd835d06ea0ddc40190fb0ada1884614839d04ee225c44d8a490a661afc8f691eb0a421f9c386875103ae1c7443781291962064402e8c1484ef0ccc13b94b88a4f0eb4a4e826f0572090c453862903f60d741ba838f100643ec2b68c29153e2c44a558a4a83f70eb487d862f075a527413782b90486229c3148553039a0dd41c7829106ee037c06c80c9100643ec2b68621185222a439593d1164e0c9c0fd867f0a4e1ae45278a570902295235cd17d0fc21ae2395caab14621cac55148a991522cf43028b30915322a44558ccf14ad22ae6678a4f1492373c3ed86e921d122a65928b1d14961cae3028cce8c530d7c1d686a918c6032447c90fb04de0ae431485fb04421fb4a4e856d18521cac6678a48914f0eb41ac82db05ba154c631456d872615b2372c3ad0dc921ee1108c3690ef0de463b48338a3e245a395c72b106508e6110823887cf00ec1f3486984424e4a431c22126e1217e1108d5a90af08849854853808242d2426c445169921161278d4e902710546cc480b84424c7211ac593046920161108d388dcb4ecc37248018a76256a3fec23125f90bce0a882f28feb0e5460245f990c217e23f7c3812a6919b601a93ac8797163457c42f184420bc2171c34924090a9616e866c84ef52a43a8420b8796150a0aac15504160a941c795b90412081414c82e301c21ff41d3856f0ac209dc30a456989ba0dc2171d08d041208141c78299019256e42fd8561040e15cc667884d10a60e143f788bb10be147435987cf212a19cc33b82a710d230e442283a10a5a07bc1548f46854f1b0c7d942a582aa082410282a52b720a74845839710ee03244318521294a2972152c20b02aa23a41528357073208241028299019217ec153880b06fe147435987db0dd20edc197833322b22002153c209040a1fb46678862854b15a415387fd04ee0e5c15242a78ad21ff41648812854b0e6c431837d038a17ec103820518ca232c3e787d9065e0ef4454931110ee0b8c173874b054a0a9c7dc86511f6d15a610282090fda0a1213bc5fb012a431c1038ce71a320aac32888b484170554105856904ee20122b4c155040e1ebc46088f9071e229c45d4277840a08243f687f510ae21ec103820522fa1f8438c881e8417) (ReplayFast.packedGroup 6 0x4d4a003c0611c7a3dbc103802d1efe344420482311f1a10e403d8f9904720684799860f1eba1d8c7498c2d185e011c3758f0f03821c1402b800702d1183e0168f7f27623ec471e8eb900aa30b466d86ed04f643cc1b38fa90b9331447da423180c21024107ce3d00b600b47bf803124420212030c20700da010442882a3041e417c0978853081210f401380fb1f1a02dc75c80610461083e036885105460eb4688880b1e660104103802d1efe3c3c995832705b6009c05b820f081210f47c6806504623ae405e8f5d08871d8c7494231a4260fda107c041040e01b416d802706d221441d68d111a264ab42ba9422805b08c471e820f1f4600b48fd8f48805b3d74016820f1f4608c471e84430b92417c78780351e664d9c3fe8f6e8b93083c7d182311c7a0ba612c8236841f00b41078cbb1f61083e10782311c7a1104040423184623e8c1748f330b921d747c645c9805a08c47d182e91e664d9c7b78d11009e183c787885f1e92479c7cc81a108361724044460f805a08c47d191e71f320ba479993671ede068403f81610382183c7c684c7093a1e847a4824d13cd183e01682311f46479c1748f3326ce3e647b78435213a167e34e8fb085d300e401682311f46479c7cc804f268a3e3465d8fb105d23dbc2c883ef08120c4c787849d032e016c9108b5285d316240178d6d05d24e5a118c231270e3cca118c2311f1a23dc7ae42378b623cca118c20f08663e64016869f0d323dbc9fa8fb0841f1b5c01640818d323e6201cc5b11e9100b67ae80391e66167c016914901023e8c0168f9900723ccc10783c901a5083e1078fa281a71a647d8402d80723ccc0698eb901023b6471e802d046208dc7c68d4d1c7a3d2402c8fa3010a1bac3ab895d0e4108de71e82311e9202047d18ed9005a10748f8423181023e8c11b82311f5908de11b8fa901023e8c01c8f3301a63ae476c92f104923dbc392841d0b52303c6b5423780723ccc0698eb901023e8c11b8fad25e209247b785c58d3615fe7da84318f3e3ec211bc0811f4608c676c802d00723ccc688842f29aa3e3443482491ede1a7cb108f988073034c75c80811f463b6401c823108623ea411b87a5220a4e2446a8e92846f3e8c2bf8e3d1f4610bc2378236886338f401a8f491f4600e4106864718d61ca488286f10f4a10bc65b8c1d0b4a3c3ca698fac84633e8c11891050f4a10c42bfcc571f1910c6022843707d508c69c4870325f23a4a069c0811f46034c799857f046210c471e84371f1a204c8ec86f4886308c420480d31e6602047d18055275610c43ad8e92846f3eb42d28641196d08c60698f33006a3d240408fa31db200e430782a3055a3eb42e28fa90c8e31ac88287a5046210c471e423181023e8c8b28f6f046e3e3493b8230846f16a465b8419046d10c60408fa301a63ccc76c803918d61ca43788647006a3d249bd8c2525da10c47878f8d199a3e622e2c0d31e6600d47a480811f463b6401c860f055a3eb42e282a30b2e42c474993890e521bc41f7800b008a091c71e8267184a1caa307c60f1f5242c4749864b1201183e32384c998d60a045cf40d381023e8c76c80d3000200cc0168e931c7a13242cf80511a22092c03689111f9644ac7c68fa90b8a3eb466291070f7210246f040d38b3e01440408fa31a22034c71e860f049601b4488912b1f1a17140308fad220e10249278e090ed63a4c3da8fcb198a3ea2307c0d31c7a02047d184c99e924924399876d0992204c7c640d38b3e01440408fa31db2034c0cd818f1ede3c3c1898f4924921ccc37894a719ad034e6888c1b1e92441c0698f8d10d210cc124820f8c523e62069d10708124ed4375913700aa493a040ced90c1e3ae47ae863d1f1a02047a480350eba3cca040d3191c7a00b402a93450eba012c7998e9304fe02e404080f7054631541288f6f0c3234cc39193b4810302e401686fd0dfe1bdc88286ef01a6083c0a080808c7b183c75c80611eba164476c87990b721fac31e872f1e9200d48688f328e5f1644397463d9db2183c75c80610fd61e642dc8e3d024600b420b91f11e921cc44318f6f0c3235ac31e892f0dda15440dc91050f65218e12893548f6734443d947318c1e048c71e8ed90e623e623f5c3f31a221024221843f1c7a3e6401691f1033a3d2404186ed0dd6441489b83f907ee154424e87b380ee0c4c4318f6f26623cca3ccc60f25c11cbe12993488c7b105c8aa460f9db2183c038806900ea01cc7878e3d1f1a3d242d88f33005a227431e460f8c1e3ccc397863d8c7a3e62397c60f1e661d743978f8c8ebb10d4883472f8c1e3ccc3978e3d1a22218c7a48ed9033a00b402c841b23c51cbe22191068c1f16443078f99087e0fa2307ced90b623d24397860f0e6238f41298045015d1cc6266807f085a06744b1892f04a2070a307c4cd1db21cbc7ae80390812110c21a8e3d1f1a067402d8c0d29aa183c3768fad1f52441497882b70c9e09448438f6f125224d41638d328e5f3d7401c872f1f321cc42048443086a38f40928f8d033a016c307875b91aa3ea2398c72f1f323d743988e3d04a6041caf94731807201fc216819d024a022485886ed1f524414635472f9eba10fc8fd8e3d024a012c85893451f523e342c28281136118660d0819b1f32479c76c45b1806a3d7211bcf99239608c634d8fb0806b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c47f848c810700b43b18f7e80f73e6403d80391e92093c7b780070d3e3e8a03dcf5d1f3201e401c8f491956126c92d806d040e00b47bf80071f4615f46888d1318aa0eb405880af02f6022c0838f0f098a3ae402e84950f9a009c76c8575277d01e60038fa3005a3dfc01f80431d2620b4799407785b6518a01ccf5d00723e340038fa3005a3dfc2be8210807316c47998f5d000e3e8c2d5802d1efe01ec75c846f00723eb403b864100f101ee0168f7f000e354c7d140398b623ccc01c8fa91eba001c7d185ab005a3dfc2378fad0c82491c3d187570d7201e66ab8e92807316c47998043040a001c7d185ab005a3dfc2be80390ba61e943d190f30eae118c7498f5d24921edc75c8f0f023230bc89a8ed90eb23e6203bc0071f4600b47bf957302323d746a98eb88073001c7d186471eb9001e0038f49046e00e403c80771c7a00b47bf859300864c947c6807b1f3211140418ed9010e06dc1e480b10bd23ec403485b91a063ae48ef8fac810f01dc71e807b1f324cbc0038328810701dc71e807b1f324cbc0039367065101ee0418ed926ce01ea041c0771c7a01e49928f8d0072001c7a4802d1efe40dc3b490f325ea117422f8fa90f623a4a03dcf6f00f20bf42cf4039807201e603b8e3d000e0ba47a44039881200e4799859300f24c8c7c64079805a1fa203bc0071e9200b47bf80771ede01e420884271f1a3e647ae80351e66164c6d2407980ee3dbc0168f7f000e3d2403c80871db202ac799825700f601641198583010502ae02c858b0465021e03b8f6f000e3d249b3823681074b5c7d4407b9f5a01e403b8f6f000e3d2402c80391e664d9c76c924d0dd61d5c0414079800e3d2411b80791e1e01dc7b780071e9201640168f7f00624d9c12b8ed9031e3d7404386ed0dd643cc3ab8d0311663ec47d6921b25ae3a4c6428fa880f301dc7b78f99000e3d248db8f8d00f200e4799859304ae3d744598fad0b724b5c2f485271f5101e67cc91b71f1a001c9068f4880ef001c7a48059005a3dfc018807b00f21ccc378876d1aee021c7cc81951e1e46dc03b407b805a108c7bf4079800e3d240168f7f006202ac75c80791e1e35ec7ae4079800e3d2402c802d1efe00c4055807b1f1a021437586fb1d7200e479991b700f23e6405b8ed9046615443c78f5c816f08140038f49009a04bc01380b71eba0aa407b40ab80f63e340038f4908de3eb4041c8b31eb901ee00391e91e9101de81b8f8c807300e4003c02d1efe001c1298e3d084600b47bf800704a638f401882511ede3d741268f3300ee1bb48828c6b0b9e4d7c7d4827b0b923ec203bc0771db200b47bf800704a638f401882511ede3d741268f33040e4dec6568eb91e1e30bc2214077805a3dfc00382531c7a09447b7824d1e66108c6244061882235aa003c07700c238f40168f7f000e3b6401d8d110846020c7b78c491e6602ac03992f12be6215c7d6807b009253540928f8d124a10e40e140ab80c2020c7b78e3d000e3b640168f7f08463124799859300ee344475c812300aa258c49281c3037210e442f8f8d1162012431b8d831d25020e0308e3d06263c3c02b802d1efe108c03b80071db200ec04186ed21e6340c7d880ab1d26486c5848f32815700b47bf8d2b29923cca03bc0611c7a001c76c819b031e1cac7b740619a22202c799806100ee3d7475c8e93005a1be47bf407780c23a4c688880b1e6601b442885bf000e3b649788f5d1f5a09fc0168f7f0076190c0028f8d253a10f4918818d02f63c3c09491bd0e023ec2030c02d1efe34444058f330b1601b442883ad000e3b6401f806125e20ac408c863926024ab40558f8d081211140b68f991e1e019406340619d7200fc0368851075a001c03b80611f1a10f495884b880c33c3c02e802d1efe34444058f330b1601b40038ed907e6102c0638f99088a241403080b0818f12743e640619a22202c79980071db216fc0de8061088a46f47d84077807e00b47bf8d1110163ccc03680071db20c4c7b793b71f1a102c01693171efd01860168f7f08161b52003c2071a22344c003849b00c238f4426806d00824a747cc8851075a127409781a710a633fc18c802708f6426413a850306ea031c0ee80ee80c300b47bf803108460184787805700ee3ccc9b382fd1ede3ec40ca858701061bb487983e308ba117c7d48c611d2501de0308f0f00ae00b47bf8423006216fc04286ed21e60d9c7d488931f6901862df8207005a3dfc688812f062601dc8a98f6f04720a8c79980611f1a46dc7cc81a1041e3ae46178f5d05423a4a107c02d1efe108c0188055187a021c74986eb008e1bec91a802680c3344403b82391e660c4c7b7812f005a3dfc211803100fe081c1f9805b187a15b47498eb9008e018404284490dda06a44674007805a3dfc003885118aa01b47c68e3d0822083a003c02d1efe001c9b38f33007a0c4c78785bf046238f442281b1081210f47c6806507ee1da4879934d23a23ea47d8889305f60d3463a8158846300b47bf800726ce3ccc2c583131e1e34446898057084608c475c82b11eba0c2c3368cdb1d2609ec05e804703ba03b2118c02d1efe108c03f80f100c2048c4b4820f07fa3e32030c0f1005a3dfc211807f0c1d001e0168f7f00c238f400382310846183e09189628463001c0308e3d2be601ee0168f7f0846) (ReplayFast.packedGroup 6 0xe5c373836d03c915fe1cf857587a60f3c34194130a5e1e122b9c4f918cd05560aa88888adf0c2c1d58c3b0fe115b636194fa895b0f4c1e786830959158619b886e89eb071c1e983d109ea1c7c0f645538972127e07881ef137e1c7433f87e7277610de1fe921125b105562998155093e4624432849f038e0f4c1e885210e9a1d143868719262250041e683cf0326063c7ba8f83086e38ca2a8c5230a91129e28e860518dd055624f8155094e153436188ea894f055429b8533093e071c1e983d10a921454291874d0e8a242c3e787e1094e15441c2838b10aa21b440c94571a8e213a2a8cdcf1239129e479850310b1055624f854d094e154424f912909f613e429b83b30d8e24541fe92d923621f4c26186530c56189ca9e8155062e17b22a8c49f225214541ce837f038e0f4c1e885310e9a1d443e792670d3a0eda293c67f29e5129e253849f079e24541fe8f828a07181463244b987fa32a2254c37f073a580224fc4cd09c2139c24f883b094f14c41e983cf0d0612a4253449f89c224542668531093e12a687687e32bf1127e1e983cf02ce12a2244c26f06b20b6c14d90c50092009a23dc3ad04760aec35a8369065e2dfa231d0950fba236222dc3d107a61d12221c39701c24312011c0750fbd006600c80228863051c17c4157808e544c0ab43f78a7208e40af43f3873e0dfcb018519076e1a5c34e93db2b8d0f7ea428cb087b30b54ac143c9872e079a040c7510fba0e7c2958817010109de5da8a1d02822a12125c24b04ed07ee2ca85f501c9004600881fa86db0044617431d8022306218cc011188d0c3e00888028617004463842fd8022246a17dc01118250be600888ec8027004400942e980223022167c0110fe90ace00885f8856300445ca42a180222dd2142c01116e50936008962a84730044593423780222c4a119c01113c508c60088630842b0044400421180222182107c0110f2104460088110821300440844209802216ea103c0110b4d06160088184840b00442a941df8022172a0eec01108f50556008878c81cb00441b640278022009a069c63b0c8a3ffa04bc4d92c05021e2f094b68023227c04b80d3010e0cec00840d38ac215cc33b8d250ade15841028f5b1e620554140827b1fa9025e44f8207040a077404b80d3071e09ec06495b90bf605546758f5f118623041df825f0caa0394667886a83bb0a1447441998d8603de1c794e681a708241029219012d008e43f8e84803f373c3e787dd28bd006643f8dd08023158400880190ae6007c33a8c01004501e63ee90950a6601e40f640c78d161a0c00340b7a7b657e2057c161270502ae2739128810f0e544484083866633ca040c51918dd01ee84a87dd280201e6a0e8c8080ab08746cd403d833206547194039863a0c641ba4037a22e00d63488006805b017405c86d8800f001c7d1802d1efe10847ae80351c7a00b47bf8031007a1ea4378937b1d721e9487980371e92081c01c80071f4615f4225925d08de02140448e931f5a015c3968f0f1ede30bc041403d800e3e8c32580791f5200f47cc80071f4600b47bf92471f5a00d471e80310afa174c2d48f8d00aa021437686ef21e61de492e8e93091a1504af785c51ede06d476c8d031f6201ec0438f3280ab01543d54079800e3e8c0168f7f248e3eb401a8e3d0afa191c2e985a91f1a117418787aa807b001c0168035007213342274037805a3dfc01a8e3d0062001c7d1857d12d500d601e8fa91eba00dc7a480351e66001c7d185ab005a3dfc3258d571aa63a4c75c8295237d00f60038fa3006e3d242d58f5d005a3dfc2be86470ba658743d287a31d7243cc9658f8d25aa00043e48720806f3d7401c80071f4600b47bf8d1100da00dc2d185a91f1a10ec7cc8079007a3ea422e903b1e66092c895859d01a500f60038fa3007200dc2d48f8d08763e642d28fad000e3e8c34c857e806f3d740038fa30c9600b47bf80071f4600dc2be928f0ba500de0038fa3005a3dfc01b803b007a3a4c76c8f3304960bf47e58fb11f520f7c1e48fb10072001c7d18d111a2633441598fad01563e3421d80808157001c7d1802d07b23dfa041c19b1db101ee17c822e807300e471e802d1efe001c7d1807b21e647d203dcf5d0f4a1bb40168f7f007238f401880071f4615f4923937b1f5a3ae423786f51f1900e60168f7f000e3e8c2be807b1f1a3d7401c87a50de900e60168f7f010600e47a4806d015648ec76c80071f4615f487991051a063ec40578f6f0792127c79940af80da001c7d18d11224e3ccc021859d2ab244aa055c0391e9201ec7c68f5d000e3e8c2d4802d1efe092c7998b0b1f52093c7b7869b1f62021c3d28c56810f44142e7827b23a5020e0038fa300723d247cc8083049e18a2041cf5d1f3201e40038fa300f61d7c98f862880f700e47a48cab00f612dc036808718aa020c79980432c3609dc482810702e6022c114408380f600e47a4806d010e48ec76c8c55195612dc7ae80831d2600fc4828f6f26564d72043c07b099a3d7401c8f491956001c7d1802d1efe3444689824b049e3ccc7b780831d26192c0438fad08ce12cc05587770912117434d8fb508623ea2055c02d1efe00f40038fa30afa441489382151db20b840d981df02b1021e0038fa30c9600b47bf85a5248e18fc97d87a708b63ae43a08779055a)) (q (ReplayFast.packedGroup 6 0x32c44ab4111abae01ce07880730222061429e909e830b255c4df867f2175044603981098a821b247cd80e389ba24ca039c5410d9201cc06dc61f079101ce07884cd0a3204440c280e301b610242a086c9072e126c03981e5021213e427b9382830b05840c281eb2c062542084c75902121d72039c36d050a3e3c788806900e638fc7a585b722ea35243b78f710de60bdc4f88f34822304443afc61f0a821b241e4d1631f6504461cb81e10a32133407883c909f213dc088852b0a861e74374875d0cfe132c0b081eb07e625423aec52b0a861e4c9f483a511fe2542088c14b02211d6e16a832c8eb323fca8c897c830b036c0c2474788da57420c2c0e303091cce13787328e8b47342dd474188da132a399c39724f515fe13790b90e664c9c2bf473386920864049947c8e5f05e4397470981b61c22398c62124b115fe06d8026886f131c33f89bf01e249a2084c53d076242640af817f02110e6628c9493073207d40ba853d0e0615fc853814f28b213e406d8437004e133403a93832b311cbe0b780268b4703140bc8dfe86c30a6414e858d278d08de381949306c207d40ba810b046e168ca3143d7872e0f5a396c46f0cb11cae17a8bf28e4b0bd4423470981c6009a0b4c16900131c240044721875a5132372c62f2a39077e0ef8703002e18bc37241d98706076238fc34123751c1e8818b608e0b19cc5e14703872e54fa380d0b30dff469c3cd46fd8d8a43da36ec6dd0aad1bee38790908dd7198431287b50dd51be635491148def04e40134319873a20720aac523063100b60aa802c8ddf0554466400982aa0022375c1550ee1155e0aa85568dbb055436e430d87520e3c137830d21991b9e2908d3e8db3187c7cb46d59792526c54b46d18722241a35fd0e114e51af621d84748d730ce4a5487928d3f14642fa42178ce6085a041c67301051a6e4b2912082a70e5471385231b7e054c1fbc3af07ee02f48ae44898412122234cc3a7067e470a180c39304320b541804677873e0b248448d468ceb0cdc105466d858a515231fc05d01e61c3c3e8863e8c831d443c987cf076e577c34e955c8c7f05541c58521262207646e7812900661b4231ec339071a0b5463f84f48c730b5419d8b7e8c6309bc1d682b5251a37d447c8245041118a684a87dd0c4f08ec40f4143a12a50040a18cb0870f148438687cf070e319230cc6c318e9172ea88940e810302049b545c586724faa0a1c1550ce60174a1390c122c21f640948143077a05a452e92a10e0d13d638c87e11902500433f81610acd128638687cf1b610f4e051811e87a313342dd41558b8a12842e5852b02aa146c1e983d12932071497784cd0e321f8427a8ca31112183ea2e8cb12802320431086268b8b18640aa85cb0a360f4c1e894990f2a57dc41d860f074a0e8c40d85c518f220a2307c61902aa172c28d83d307a2071429592ef09b220c4a4c87952bee183c41d46198b9614ac0aa851b07a60f440e284dd25dd183e26683cc8943186430785cb0a56055428d83d307a252640e292ef099a1c643f0887d28ba1284658940119021884477862781e2058433f85ba8c331f94403860f8b9614ac0aa851b07a60f44a4c81c525de1d4c3f0837d073e571c34b83b68bf31a3c358415582aa172a2e4c82310e516eea488dae86a3012c8c3415586a2055427ac4cf122912861e983d1038e1d1c1d284a0886f02f40dd9203007e009a1e7c14f0e2e516417c8179011a06ea0aac3cf0a5614640aa83d307a210dc47586c907e63454a38443787a60f446518889038e0e9427a874d0e8a05843e787e121c21af446f867f0acd0f3e1a884dd106d0f363f083538d7a1afc33f8621086d0d461a988650b96245428c852b079a0f4c1e783d10b7617e4977854306a21e543e886b119e233f467b84332b2e441c66f86d70b92326c17688788223054c08845f9ac0623aa2fad14d0a85172e0aa89188b9314f41e683cf0fe60eacb0b80bd02be0ba40258f75096e3dca2e2c18702f6206a2ddc3d307a2071c29692ee8b574484162913c8aff12540bf814b25650d4e1a981550a321474487457582da05dc17c456f8a32210487044ad8d0612b222dc4ed0a990d4e2e283530ae905562d5891508b6055447e8889074a15fa22dc45b0ade16ea256c3350d45116e22d88eb02aa1724256852f038a0f4c1e885210b8a1d1426987e10b9512b62e481c52a82058429084ac8b9757e444044ad87a60f442978783095917262d589148b8b0f4c1e783d10a5e1a0c3c545ab8b7616ac61c880e8b5717242dd85c50b56138c41b8141211a237a2e4c5c51216147c0e283d307a22224299874d0e1a4c422e2c90b0b7614d40aa88650a46152c36188fd08fe24722d5c5ab0b77116c47545ab921605542d5847f11f916ae2a686c31239116e22d890a894313d42508c808aff134c2ba445b88b616ac2bf949512290c661cb86e701b6079407183188b57116c0aa88fd101e137c26988372a9e245222dc45b111216ac8c488648b5714cc0e383d307a2147c1be874d0e1a1f3c93995ba88b7116c2d584cd09c64fc42bf888c8b630fac1f4800b2b9116ae0aa84ed08b65254444445b8a66071c1e983d108b61d4428e874c88b7147429981c707a60f443a6845b0f9e1f842d3c4a91901168e0a382368b3f1384a0f415582aa1f94407459d8a46) (ReplayFast.packedGroup 6 0x1e5484a87dd0fa22064a008c8128ce058433f85671709061e174818707ca15a449443e585d2061c1d183538a560e24890860d0f9e0dc43ee84cd06a656f2174c3e5012e061c61c85170d820e9417443e5812e061c61c83a305d10f3624f83e485d314ac28b8389224218343e787d106e21f741e884cd06a620520c3c47d0a2e0ba4039896d12e6249c1d1853b07fa01cc26e87bb2a320f94310867f129607d48fc92d90a9e072c0c3879a85d3025c1748c390a2e0f34360c52b0f66150c40c8794879b30e423e8517074a0f446dc86c1103a0f32360c3a514d21b044dc42e985d2025a40ecce501c213ec411449f8a56127a174c2e908fa145c1d183cd9872207429585430f2a1f44a3383cd07ca423455743cda11a2d42174c47d0a2e0e8c1e68ce501c213ecb0b8121024a010441180f905d1208e2958823093e19d2411c12101e2447445b862125b22b8a1e6c823187213341d1852b09ba209c40a83cd1365209e41389c2879b36e41e648278a2e36e41e848238a5611f428b85430f2a36e461c85170a56150c3ca87d128ce208c8468a36904714ac2a18793212a0e8c88e86212a3219fcac58cb102c203c48fc856714dd207626e89f4903703c40b093e090331f44a4a908d0925205e3098dea902b1364571480fa24227e2405d19b255d127e266955709720e9424f40af8fba425429d948d2802320428480ae8f6713744e5467589ba136450e44db890224d204bc7b309b619d43e080971435201e01d9224863b476c18e4803872650ba1ebc34907ad20061d988828ffb01cc4d547f584de30a21f3c58707cd0d7612c932485e3433413783a906ba0e3c17847f386fa209a3f8c39d18b90bf61c982fc8fd710bc4b547e99436120c51347d387360e7456346758fa6136c28b839f06fe14ac33a47d388fa28743d9c4db073e14ac1bf96030c8213343ee83528f430dfc33ac4dd0ce9136e3e987b30fd22e2c56b8a111796136c1d085190a8222dcab880f102c21eeca8c86210cfe1e823f4c7b30fa611f456a87e917110f4629687e10e321e54640945d280232c42a1867f0c42058407883d08fd311f4507854109ba1fdc3c986c908c613bc7fd47b38fd21ecc4c947e98fa611f43d989908fa71464a4a852b2aa6150c3c984cb15b11f364b88569871218342b444cb874a132a3e4c38b1b6a1e5217bc53b05ed16ee2a084dd0f7622dcab895190c4203c40b0867f0b751b0626e83e489970ff429d90950fba07bc0f680f102c247e490b86210d82132a1f2c8b7223a03c41f247bb89ba4472305d0a10cc2297463280cd019617fc30586dc8b7716ec8fc84ee8f6f04a401647b5947234fc56447b3820a31623d8c3930df51eae1548fd28b570dfc2d547a58242049408080b08f47081409047a189de16ea18ed19b06390ab612a85a0821b0e148d6407380e60ab4086940485bb09bc16e410d80e61b4c156810d0ee302543b8835c8f3f02a42f084888df71f4437d4799a8ce25ea35bd467129d0ab603995ff00e6423415643e58c4247e2156c0e30a32187c29591630a860f943c987dd292a1e6435b8957116e26041568f5a8f3714243a04799a23a51741d1894c8f23330c835478f8a76315418a831309951beea0486fa8f1b188c48f4249871e50c211fc6872a4508f611f826f049208f46488d9b0e12545c104478baab220523c2c6a9041223e23c1c65d0cb611d42c683fd080617a20bac72f02e917ce2ee80e48b2b17cc2dc8c06860f165418344898696099216ec24305ba14441ba430f8f76090c187410d8c5e1224086918c8ee317ec69b4489875209bc1c7862f231a1ebc0fa811306ea0b7616e824509110bc617882988edf1634a2d476b86d204e41f04493a8ce2af2152c49305491da63e8870f14ba500a03bc18100ed0a9634382a4886f099421b825c8ebf099412e8593255d1d768708bba8e2752d414f419fa356386c716819f1c6516662ac92de898f4f2414e42b184323c4c85c4237853e166414c41f58a1e4b640fb417589ca319a039c073132904269328d1680e7564c3af80731a32345a039c109099a01ccaca94950a56150c3ca879d0fa21ba44ab839d09525662084c4c70cfe564c7cd810900e61d7caad83fd0e2608dc197817503ea0ac40de44c7ab263e6c084955b07fa131c0ba82368e27251438995c6886f164c2f142378a7613340718957046e329421b475982b214f476d446788ce12ca214c7590852103c7c444299f0a10a471847599ee63ddc20e8e2e8e63441c14e46f386ae4c0a2d1c1cd275d14f64a289330282262a1e4c3491b6d0e6622684490b220fc211bc4cd046e556a17bd21709950b7e16f9462856b01fc0d2423787fa168a0f5c1890302009a088c4e50bc202a4a8540db8ce62eba039c11100e6150436485192ab607ac0fa852b0a861e4c84a87dd12ae3204a2e94010cfe18840b080db067a022c16a832907ae315492c41ebaab615043648c98822301cc0e4811109ca07d40bd83fd1142255c8d98161086d061627c932882231504364926502220ad406d41118a323164071852b0a86255c3c987dd212a1d6433f83fd280251740b0873080e7044407885410d9201cc0c280da8223038c2a086c9193201ce1fe807302221504364955b1f35061628c955b07320612088c0f10a3213340888237030b14ac2a18793212a))) (q (q (ReplayFast.packedGroup 6 0x13442a187950e1e0d3c2408a451a7e423456941cb839612045ed41cb89ba14ac28b85430f261e5438787d103962bdc2818a4083971f7484a94011902058433f856709021b5209ec62b0cb9025e09e81f90036025c09e81cb0a56137411e88230a2e13742a187950fa20d3c8908ab0847b145c29585430f2a1f443c9912107e5072e0e581030ae207cc27b92bd21d604bc17c806b0245072e11e85170a56072c26885430f2a1f4428b834f211a448416141cb8a560ad43ca87d1047a072a09ec541003604f426e826d8d92211a09ec097003630e409e85170a5613442a187950fa21e4c3ee834f211a4a5c249413d8a56145c09e826d056b145c2a0872b0a850246080809084db1e543e881cba11a4484a338b56827b14ac2a0872b0a861e5c38580e12c2e04ec1d391c3065e0ad40924097812e145c00d813d039614ac26e8a7d07ca150c1d881030f261e543ee87d10efe188487d8a5a839730e429585170d82072c268834f0a86325451941cb84da290209ec097003604f425085170a5613742a187950e1e325c69f87930fba040c1d881cb0996136c3bf862129162bf226dd4bd21f5132e5d88b611b420e4c13790fb0df2081a250cc3902790c360f985710a0a072c186413d812e145c00d852b027a13742a187930f2a1c3c64b870f0a2e0fcc1a787b52b090fce3838ada827b04f463487950e1e145c1a786c11bee128209ec01b0a560a8c28b86c109ba150c3ca870f192e04f455c43e594fa28e41a7c3a51971025e28b801b012e0d3c1f983e4869f0d3c26e85170a5632242a187930f2a1f743878c9709964a5c5a18df71689132e61c8b60869f14ac28b84dd0a861e4c3ca87dd0e1e1f4464b834f21be4a5c556434f992e137428b8ab9169222f41d288b72ae2320407a81630d02182a04bc5170036025c1a783f38a5613742a187930fba30e453e929714cd0d3e28b85410a56137464485430f261e543cb87dd0fa21b8c1f9834f074630e43648b81171e1acc1c986fb0d061dfc2fd832f0cae1a921f9c52b09ba150c3c987dd0f2a32241d781cb0a821eeca09862118721b241f98bb089731f2463443f3a2fa0b5443d865a812f145c00d809707cb0f945208a3509ae1a0ca8c43e5874a32e453e8a6d0fee1374a8c958b0f2a19fc0b087d10ace1afa04bc52b0a2e13743e4854280e71d441c3871a8037006c04b851900e628441e6c37f073e14acb0183f30c821d4c3ee87d10bf2571a04bc7c100e6006c5e8407387ca006c4988541012e01cc1f2801b079a1b444e043cd87ca025c3ff80730a36006c4e883cd0fd10f9604b81f9012e01cc1d485410dfa14ac00d83e500e61374295801b012e12e424184db0a36132c35c854289b7006c54444cb8a56006c28d8c89079a2eca25cc4dd0a562a3c28d8c890a861ae45e043e5a11a0f920a1d0c102861f3a039c81900e50f361d283cc80e7269400dc09703f201cc00d892300e6006c40c848113b102460488122815f26dc42189bc80e701cc00d84db0a5a02bc3c9847d0902132c50f4353a9c626d2057c52d0a2e025c240854308fa133450f8107097101ce40c801b00e60e941a989268037006c3d080af0f2a1f4400d80732b4d0b0e8708aae815f1e7437487930fba425400d8073012e02bca008cb128ba32040b080f10c4219fc16185410d921f34369837f26560cbcada4769875a45c2057c76900360e4404b83a90f2642543ee80730a825004640951102c219fc13a80af239a0614074482d926e03444a5476980361da43d0c52b0a2e038c2a14769803601cc3ca870f2b1214b43b4839d0a2e1e823b4c01b0ed201cc3e64769803614b43ca879300e6145c23e908d0996250c3b44829820e4b0a11bc39704de038411b482784de1fb2411c3ad03920e5c13780e1218a08dc37c8209040e475200dc7c10035110e19b95b48037120400d8443012e1d0c56f474581f603fc01342dd84420b7200dc52d0a2e006c3c985410fba320433f945d0c424254a008161196203c43a280ae8f6b1c3c51c91a50f69207613788708e23048409184570e21206604b8743820e18bc09181210e86522ca448815807e02c23d9c10729b91b4e1a688831ee1110e221809707521ecc36990f6830f09bc0c34443812e0ea43d991c3020e18bc93c91f902460af442292bc847b09bc36d81870752470c87b8391088608f432887ae8e87041c8fc46db81c20bc22ffc6210049128669f8c97155d12461c584a088b3041c317948b0f0509b63fb87930f2a1f44890946714b20ce4a54413da84e0e2cad681c509ba145c29687f70f261e5438787d114ba075c8508c650196116409e86710bfe4bbc3a1849104da1b6c1d2874a8f67025c2a087b30d8a50149ea838d0c363eac302860d091e509c53247b3812e1b043cdc3a9020e18bca4b876d8242048c388c03f01d91b061d485bb84de51ea2b4c9e5211e28222abd3cd21c107c629d83fd25b247e42a7850901e207c43a0449f8422196a144c3890c1a325c068870d0e224bcc3a5873b05110f4604d8260830f0e4407087ed2816585a04bc187012e2692174c76d0aad025e0c3809707a227fc29582e887cb2b346448a3c87a3025c0c3851918720f944e883d10fa2519c8468a0887cb14642958c3907ca13742a187950fa2519c8468acc87cb14641d185ba85d3146426e85430f26) (ReplayFast.packedGroup 6 0x4b435888870cde04ec07a832f07b2200207ac37f025a2974064851d10920e7c07a882b072653640e2837f11961fcc46983b70bf619c40668753053e1c3c134888706aa04ac16986df028903e60a5837f0a3a0e7c0b494d901f203241778ccf11a61c3438a85fb065e1f743ed94130d6219bc5fe820c81f3052c1cf816929b2057c07c89fa82bf492c0f385fb065e232a07cc39f29b20a1c19781e7139a14e41d781250242057c04d80f8850f0e7ca6c886f11961d442fd87dd24964a5c106c9cd292a28320b4d411136603a406f83f682971474a08814b02d20324177870d0e1e1c543ee87530fb6169a0b4c51d109205a44fd833b03cf0b541c9821905fe0ac20b4c51d10920dfc64186b30bf6492c505414b90920dfc4dc89bb19060cec16a91930d6104b61cf870d0e1e118c8f240f58a3e0e7c46980cd019621bc6298751212a1f74079d297041901e6515807901ea03cc49840f581ea03cc49640f581e6249c1cf80f3107a504c4d5892501ea525449140f58c521d44a868639125503ce51080f313de4f444e783a52b5a44844de87cf0a4642543ee8cb1103e504c0788a150242048c457823b0486037405840f381e614749e889c9109227b431c89da81e74f44079851d0c1a54ccad687cf136642543ee8627136903ce1bd93d10a460e7c89087cf0fb642543ee86e9076e03d4067950d01e503d607f8d430246271c036881e81e70cbca5489cc819f0e546df814b05f2079a03cc079144224a44968353124d01e65108a2b0fca147406789fd13d6272c1bf839f0c1a1acc63795ad10921f3c54d89b913f60cec2918dbf072a01e40a58e2704820be2067c9f5071218341358353105e273c0e383a122421f3c3eb90950fba118c3a5873b280232c4a098287025a03d407980cf02d10e6e231875086d347fca1b435387360b1428e8cb485e31c4423b42ef8a3e56ea106d401196204a407a816881d3041409040bf889e16f422440af815e02fc36240d18c3e3e9a057c0bf144a28bc3028bf1017e28945178605015e034463a8a010c460f7a068c0bf015e53f44eb8a25145e27143de82ee817f02bc106861b017e27cc4988a270c0e0e2407489c11c820c2c06489d10a661ce44ff83a901a21f3c3f7856881d3289c3038c650f9e03441b489fe81a31f7451393d1098e274205fc0af145a083430d860505e203442918e4107220c2c07480c9017e0d4c493838922421f5c39d944912510d4e493892322421f3c1d4951081a3181406842f186a60c2c30284a122421f3c3ee82f1098f3d5c321945c89431a644ed4353894226dc89087cf0fba0d4c4dc945f098d0d4e9e883531365128630285032b5a333c06687cf0fb242541de931109420bbc61c89c88943208415193d109422722068c0eb1d1a2484068892687bf3eac5d28fae841b083449942f18d32271a106d411041a289c4e082f113fe0f7c265cc3913a10f7ea2f87e10fce1c3c38e83df14b90bc6a0889c127a21ef44e8420d945a083417844c7987226ca178cc3913a50836106941113860bbe29986050716140c667954d0f9e1f640668825212a0ef4a008cb10f6e4c42106c605012a50441c783a904de4f44866832f05de26cc1c58503199e1f54064874921ce0bc414c820d13990bbe13783a92a221ef43e795070b8a26ea106c20d10f619cc1774369858e3d5a183c4c706d20c1a25cc1290ddd02be057892d015e12e426540af899602bc2688a1714225044302861b09b5134626580af09a22894a0889f30c36181c26dc6c71f5513461bf839f0a3a18146e795fd18de1f3c3ed82c90dd20edc19784d10fca52a44eb941113911346500941113d5132e0578a27143228bc49a837f073e1474a0889f9101e18343e787db18de1ba416283b714060cbc9e894a913b102be51680af125a12e6498839f0a3a1814afe8c6f124e0b2449489252a421fd408a8922815f02bc50b8a11137a140cad687cf13de1f7425c89cf27a252544fe9287142912e63ee910328be27f2057c39f06fe02bc51289c10a4257f44f984b913a24f44a4a89ff144614bc33b44b986fe14cc33b89ff2a422792057c37f073e14743028dcf2bfa31bc3e787d90fb60b241de86e9076e0cbc3f284b9136602bc4dc9521136912e628e8ccf03ae033484a84b92952272440e89c68973272c41284a1a8021edc658449395120fce0a08bba87cb14641e683e5012e42345e843e58036025c1f2834f0f2a1f443ae43e58a562ef426e85f48763011caf2434f8a52323a181c33b26090b0e19d9420856b1504392426d866a261211ec2750ed103e607c823883970da41ad8302812f025c00d84dd076608f204bc01b012e072c4d584d1047b150413641cb812e072c00d89ab0a2e14ac26885430f2a1f441a7823d2b4e07e43ca87d10f261f74890929712d908f64d584d11356145c29585430f2a1f443c987dd074e470c84686830efe4a5c00386210f320c543d741cb812e072c11e84d10a56145c2a187950fa236e4890893a8397072c11e84810972251a0e5c23d09a2072c29585170a861e4c3ca87dd220236e494b893c847b006c4d541cb803626ac28b84d1069e145c29585430f2a1f4484686b6812f072c04b801b0fca145c2408adf069e2f6a0e5c1cb012e15041d386fc83971f9400d852b012e145c0e5834f047a120456f423d8a2e)) (q (ReplayFast.packedGroup 6 0x14b424887258a86433c3ca4491952a120c5288a85189e189c2488a6a85eb150417a8aa48c4b1464567852d14e2150c3ca87d121662f1a2a9c55316be18942a989948c4b1894266855301161504ab4948f0e5a029430f80db1f6618343678fa70caa542a2fac52d0be918962a9934701161464396861f01b63e5c31284e50e4a14b43af46258aa61cb428c93470c4a1d7e64a85428e5b154c5e846258a5214b456d45f182f6428a2a9c55301164d1c575884b1775114e2f8862508a61ee2040c51901011bde62d8750841714ac1cf820a8dd752c438646cd95a6202437d447ba8ba188423d460182ba073492a45c58c0a2d7225cc93f1c1625021e7c26b051307141444371868651e217ac6c5279d075e89c95e681170b84045809700fa14a417a8519093656740eb854285eb146417a41d78f261f7494b81d685eb0b84045807d03ae0e8437e40f9a12a071c0f7820101f103ee1a482d504765344999953b004e03ec6e5423d872a0d2411e822125d5022e37b808a847b0d241ca82d529a208f49999223004d022e1b882f502d2022c1e786cd04570cf411543cf811613340b482f5079e1712045c52d02d214642a18793212a0e94acc94010cfe058404542f585ea14641e6816928ae2d7a040c4b901010bd617a851902d2515c1e68a7a85eb1464ad682f5079a2f422e2c63912cd0f9e29685430f2a071c1c58e11070d0dc60b481f928ae2b621a7c6c920510bd6a2b8168847b073c11e412982520f9c3b0880682d305a4084c2e1069e15042e286c90b8a042215ac2210ed105a615a83e505c20d3c151872d0c6e006c17a851913a614ac0e385430f2a0e943e8911d2b3216b40b4838906e21ac470886010b021baa15ac01b211a0ad23aec41720b51d2602195768e773b6c0cd8e3e8bb317642ef80e48e73087ca03890c8e5b0b840fc834f80fa0d3c37d42b58a820ad2395c5e108991c6e07c81ec80fb423403e44a18132128237fc36d03811246064826b058e1bfc639407d8922154c03e8bd489232fa403ec07d0922154e28b83cc89231cac03e852d0df60e8438d84cd0aa613645ee4387871614b445b95710a8643c407c407d8df61cac03e8519074214b400d8bd1070e1334a478a7b092242540f7881b03d90e1e1d0852d038e063445b95710a8603c40b087950e1e0e1c1c58e1101f10e1e1c3847d14ed01f628c801b029e0e8438b8995214e0f3ca2c84f9099a0be445b808d02f203c40dc83490f1e01f2395c6f7012e2b62392c47d15a91c6e28c837f0cf91c5605e802682ff181c1c4817e8e2355649b1467d874219f2383c0fd08e51bee0eb8b868aeb317cafb44b98c861924817422b85aa0e540a794590aea08aa0ebd08d0a320f345c640f980ba12e40eb4097a68e1bdc07c86fb1872025a37dc0f90df5025e4fe809717151bee1f28928869f133c1a740f9a68e1f9407c8932869f1a0c28c951881f303e41d186fb0a320d3a381c7dd00e51b3626789aa856b1b3415a46fdabee1beea7b87928def14641e646a38476028c9e790cb06b60d2c1d4879f0ebe0aea255c6730d461f0c3e287810fa212aa377c09903621bda36ac6c5299d1b4e0b694fe8da30e74119c5212bf90476119811c8d8357a435fc41f085610b472a46b99f2638dc0ce8ed2832f3b3c76181971c351ade02783ee8d4b550c81c465781be378a191cb5b06450f6659183d9168114160c685048c83041c11882bc8c6316f423a439b873a0e6c439462b82ee05b410246298bc21cb422542b385660844afd4627814a0492305c68309ae504c19b93d8845706e4051822a804b18bc01245f981f6525a2d3d37510dd15c61628b0e8ad3028c851456789ae132a282c4d70e5513761998b1a89a30cdc1dd4271858209c40a4410f814a043a265c68327b24a5a1efc33d07bd05ae0b5810501be026408d44c781c20e5c0f081470e06142c08d83af046704040134171820e46020b5cc3b0f7e0d8c0b5817104660814a1144a9838e0df41cf886f0ea63844299837d0a3e0e7c43790bd0fe2314c3a880cd0252425401681ee81ff08eca6887f5068603fa250c08d004d0f7e16a939881ff03fc07d8cf5004d05260a48151004d0f661648b0e875f09c4a11438789ca4f82101c149004d080610082030e9502de3398385016d0bfe1fe854f115d0afe1d282b1907a504a153d279250649b214fc205261e049207ac7bf020a57ac03580f482ff188c81740f582fe1e8a057c101290101e60578a2b00f2066407a4287804611da07ac079145602bc143893100f228ac07a80ae850f0a1c30c879a850f03d44f989ff12621b0c9f989c11ebe0e1c23184ca84d30cfc8dd41698d0627da07ac6c3078a0e9c87b861f02d203d4ad689ec841b196c32e8dbb0a9d05a64dd80f58ce60a9a03cca2b015e01e407a8169142208343b882692202273a134c51d04de0eb42e581e71409083628e93d1139e09bc1d685cb251a28141218393002218c20b4c16902be1dc4106910113a10836a90826f075a54443a8958d1002079e1c9863082d3057c88089230c5e09bc28e83ad2a220afc3a887cf01e212a44df415f84de0eb4a3d40f59442284c07a893281f352544d540f5945601e4a0880f901ea0e7ca0889b502be0cbc40089c70726525437d94f113cd057e1cf814b9196118446940f5938627741bf851d1906) (q (ReplayFast.packedGroup 6 0x2ec22941e78b721b6a0b5c16b03ce14ac53995ad1779079e0f3816b0012150c2948a928a8700241cf8a750e06504a0f3d3f102d6382c1bd8a71038a06341cf86830a5e504c3f087e70e1e1f44708871d2142079c28b449d893a22140034541814a17aa296c0990a35079e1c58521073e14b20b5c1e7178605ac538818d06fa0e7ca0987e1038a38443f3871d0e1e14bc3418521159e14b638d89be82d705ac5aa41e783ce0e7c29694d914c514b62948a6083cf079c295d5091521079e0b58529147e079c5444529873e528a28dc205024914660048b788a2f19cc56744d989b21e44661902b0d2e41ea26cc66f0f0e330c836869d205911f67cb847d1f41120e1d083e489030024596447d8d26001a1f3c6c10d7e10bc211904687cb002430f86a487bf002459143cd80122aa21d0c00909ba2c8a1c1c0090da90de667c82dc85fb195438942dd83be0afe291810927f626aa0efc0090c3e550c3648fb2827f0024aa3410983be04fc084823d847a0f7a09fc1df072a0424137813e83bf042416e81df0722432c18582fd06f22a7457d82bf16290de608482dd03be0b9486681b52311077e17e810903be0de41c1839f03f22abc1588acc87070e744c482b112dd0de60ef810905fa2eb45a781f905620e9456441df82120b740ef82dd06e71b1ca2742fd99f2382c16e93f115b2042416e82fd0ce657e43f087d1225e17ec3f186e30d06148c89484cd0d42173493a43698cd618b434542fd8d8e54ba16ec009131a33e4705800902122f4c004851d016e4cea15ac4b108d9091611d94e084870e7c1b4410983b251bc084898a841700245e241db96f6181c3028b6e82134d1c705899503b64fcc08441e78a3a02da0edccf902e1076600489ac82e300245eb41698c0e1712084c957130214c41c289af2a9a2692071c009299d022e4cb800980120424045401b83ce0dcc17e40098036262c00d81690012038a0b4c52b0d3d057e86f8950827f07240a7833d056a4baa079c26f075a1be4103826f075a1be486e824505ba082414d40098ade076c00487fc819b04cc0ad40cba186001a040c5bf065101f63979465004d01761ac95e2805b284c5d7814114f5006e004802d00360f94514402d805a00241f2872d0ae900b600483e50fca05a44e6801b0ade2752004c00902e2002405280810a3600b4296812502460324078805d0df60e8437f405d8dd60762016c1db2bfe076c040851b02d60f3456c400983b6150401680092a1e01f400481db010221d402e826f03ee146c1d680ff251a091412180112722172c065405d8a36017204bc64b1f4900260ed95ff001201f60ed807d005a1504a87807d005a120c26c852b10ea020428d818d0a861e543e88379012e0e941f34097879a2b7a03ec383005a020428d818d09b203cc04b86fb00fa0e8c1f3407d8a56150c3ce86e90f261f74066950d111e01f436640cd95be1e3455f402d83b6057c0ed95ff0059032e1e68baa80bb0f3456a402d805a002604b808121c6146c37e86a315c600245d586fb06fa14a433e400995c6438c5e68bdd0a361bf41be852b038a0ccca8690bd18a61fc4aa8820b0ea2032c066813f00ba48fc1008008805b076c0af802d070757fc0ed40f389b2146c2958724805b00b42a086c90102136437d851b0a56247c2a186210f2a196c3e89408805b076c0b5808109b20e0c28d81c5031a14ac2a187930f2a1e7484a87dd0e1e1ba40ec95f52a1a00cc09f8ad9074a32c4a008e11017203cc0164379a18202060ed84c708fa076c052812501be03643a0817502d646040788081147a4c54545408183b657fc0ed808102d611f4052918101e2057c09280df01b21d040ba851714f6076c1bc8481146e0f245184481a71a12042fa4379873e14ac1bc83332aa228fa23ec1db010205ac0af847d14762a0c9f78517149a54940789581116d11f60ed816b08fa56ac51e8a4f2a4a03c433385192719199eaff8a7885fb0cf417e44cf8cce0dba040c1db2bfe02020bac49502e9120626786a28103020426381da81030204540848114f1020654a874f06fe02023a7c097148a120451e47418c4e024410246db875a49fa11ec14f0479061e36d81868ceb19d49fc422b98da08aa396c51900f11a8e170807c875f03641d743e5831a0f92307c53b0e81025e43a80968beb4c54539455399de3ea20edc1db268e2adc2a985f519f229822fac08b16aa22e42b78142864f0c9c83941db8aa633e4045934703b6255c296898b2b2a43842b787d913561d3c2a184cd0f9e42543ee860e850717d474d82831d2d17d67e388671ff1076e2a98cf90aa6076c26686a3014a460409283410be91bfe7018a5c8d47022c0ed93472b0214a426784d915c623ec0a146258dfe070a2fac0a50dfe3082294c4d917690e1e0bd810e864f0d6c1c342f5a2422eea0edc55319f2154c2fa834b074e0bd40bd943106b20c9c33f85290bea028c2a9834b0a320bd49a3808b159e0e040bd81b9027628fca3387d9077a47cc0ed45f5a68e154c1d382f502f60d0496e8359064e19fc55285298a3230d2248d53703710e1e08393d285eb154c67c8553268e022c28c82f5070e12442fa8aee89231464294849121c21f3c3ee929715861a8c55243878a3206345388acf11b60e941c3449198be150a17ac08b0a32154c9a3862505ea) (ReplayFast.packedGroup 6 0xce619a833889bb14c438d44c7898e15e416486c0898f0b1c1658112895b401c322900289570b1c1eb44838c92402a229d10d0e610dce31b837282eb0714302817487570e748888dda867314bc34184d709550c2e08c862485b319cc5aa42c1800e0a1634189aa84e3135c256423d8c0e297a102c6050c0e2ad20c1ca650c1a2a3a0becc9d1806063c65e410b8d864f5207fd49507561c9c61c89ab021205f40c190a5187226ac084817d030601e418580ff2c2e1c248df810a84073da471b819b1da5042e275819f067203ea07fc183187226ac08480790616042c14280fb89d6141436d86d881b309c410c82d921ca03641608202803707bc0ec823d066621d41d6832f01fe03ec16a86fd079a47ac00d807307ad03fe43a832f09ba114c17d80ff047601ec0398204847b07bc0ec8823047a077a0f7c1ef00f10b4e36f82d288a70ccc3164205866617120a7c2d50212053c1ca89ab25d619940bd910f065206e4272961a83df0cdc0b841ed87be0f5c165823082f316442cb865e82eb0e2c2818da9199e1f3c0199095040207b43db81ee82df57fc0b784c708a605e40ba83af024604940808205029205b40dc42a1a42e4a0c2804179814a028c04683af2bfe142c0b78453054205d425084e902da06f20b7c175075e05bc2508717090505be1d7817502de57fc0dc8123020205240ef416f875e05e4397816f0a5905d6aff81748e0755648de4175898e05d419e84528dff09bc08383ad0571120632486430c9641d208ac1150c0a057a0bac17502f206ac0b7851a82eb1bfc09181010a3605d40da807682eb1bfc091810102ea146c24a8011024a03840dd95d10902100c3c24481892a06d4292874682eb0d0c37f8123024a037c1d78101004e05d424046ff814a028c1d784a1011a48e403b4483814657fc3648482890308c4b0684808ddf06ac37746fd81f6095237dc4231bf5002600490268df30024a9c44dd801213721ecc00907b115c6004857080f3002403c46eb801230ca29fc0090a7d1b960048b368db70024aa144f3801213ca36ac00918891b3600489d68d8300245a546bf80122b12243c009090d1236004848c8d5700245f246a980122faa352c00915e11a8e0048a2a8d3f00245d1468580122df233ec00915e919e60048bee8cd7002457346678012290a323c00915d918b60048ad08c3b002456e45f580122f4a2e5c009179d17160048b588b3f00245df457f80122aea2bcc00916c515d600488a28adf00244f4448b80122cfa242c009163511f60048b0e87af00245814377801229fa181c00915190bee0048a7485d7002454942d780122cea12ac00914a908e60048b34846300245a0421d8012122a107c0090909057e0048b9c82ab00245d3411580122ea2089c009172103ce0048bf681cf00245ef40cb80122682050c009176d022e0048b9680e300245b5402d819611f200bc00b002e412a015c7f5022a01c4204802d2a3a1b942a18397071e09bc85c827b011600ac12d8255014e0a749228597014210240738e831e9e3c9422f878881cf192c4a38959131e26a44cc851f109102867968f551d161d8c7bb402b811608eca8e802d0dca150c1c780f30526095c3638fa51c7e3a547af8f4b1f5615e401587ea811701c411d808b0436028412e408b847600b4a8e86e50a860d648d08071072e0e3c13790b90fea039c1eb829d0d8e0964045800900f219e439d8f7081cf0eb411d8359064a46841cb838f04de42e4132825f0152029c149821d0cf2463c3638f711f4a3d7c7d98fab1db6191c175898e80e300b4372951d0a8601c43fa951d08de08ec137811310e2083ca6880ad01ce09841499107003210a44cd40718fea5474237802d0dca150c1c7823b04360a74922858d0d8e01c2079c56f0539039ea8e85b90ede178a045d4d1041d01c67d28f8f082a3cd47d28e951ebe18747a540559c7e063c76d402d8fea02f401681c9072e01c42ba805501e501c61d6802d072e09bc0e486f90e66038416b87f5017a547411d80e70d321b1c045823900e2062c16d846f04620dd402a85971bd237346b7840b23c1022e11d83ad06060024016869901c2039c4d582d700f2022c0aa815f05f654844a742fb90ee255a045c0090116382c4c642078d8e0b9436240e7847600b43fa839701c20b5ca7780e7040e098464392d30b3e0762103c02d075a0e5c13781c90df2547410e823081cf00b41cb83ad04de072437c951d07ae0154118402d8fea041c3fa80e7071e0e4c148823b0536098412e86e5005a0d0c19785cd0192081c49f867305f62a543028a8885f700248bf804b00f20a6c1bb86af0faa1b8c35384cd09be135c4d5922d0d8e1534543402da2fe011c1a186c7005a036c30f8efc853702f408c9502840f0e7c39a40e78fea02f4a8e826f075a0bec2ba829b00aa012410380e72a2e1d122bac5fb0c26025407942fbaa3a1fd411d826f020e02f4671951522fe540c17d821b0adf49142c682608a8709bca9490c485bb148c85382dc87af163492243798d521aac07242f38b2643f2138c219072642e413892ea85c701bc20342d987260d246ef82f305c6175c16c820885af0de41eb82d70afd14ae655852988d212ca251c0310afa1faa229c16b02e102ee297839f038a148403995ad212a1f74a008cb11902517434284a30e9a))))) (q (q (q (ReplayFast.packedGroup 6 0xedc3a887dd28ba14cc84a8dd30fe21d4c3e8870f2622148463290a129b229742c086710066169c07c816502c602e434085ef0db90d4e1bf824280f70cbc89095ad06a61f3c542909500f6148ca548cb1160e25fc07882412a4a033c85445bb905a2552198c3df066212122cfc6a30df2082a2a9c4a715c1123e2978683066e090a241c64b20f10fce0e88277262109161d6824485eb0bd409241439c02050a0bfc52102fe18fa1dec6c3118d0ea63398bc6870b14cc3f8437786ee17d4ad6857886b70e2c44c83b485b30dfc1c48578829f0cf40a742bd9dc61914772410b821601e215cc25b0bd509d604686ee84631c2437e871b1cbd081604d93a483e73ea431d8482834b099ca14825c830f3c140c78ecc82eb15746e441038752061c1e1835b10e2040a085c159033d040e0818187040a042c9e881a502e9075e33d9228834b46ec0d2418782ea0c5437f8341065e040c1028187021605d433f81d714c219cc86094530fb213341de854d0d861b9c4fc41d7821619cc1a0833f040a061c03c81d717da07cc52b41d7821619cc19f832f0206061c0ba867f0d861534266945303ae14745274205857a05d410290cd062a1bfa102c10b0ce6040c9e881750cfe1cc489787cf0fba320455241f3828220ca0c3c10b0752040c9e881750cfe470c34c8187065e07cc33982311902081489791890faa13343e34231870a1f843e88dcf0fde2c020f9c1030d32186408593d102ea069633f8bed070a19cc28e86b10f9e1f746408aaa8217423408193d102ea19fc0858699030e2a7458a869b15f5042e085810327a205d433f908d146e32043f3871d29be2922085d08d0216040c9e88ace821705d433f908d02060ea40f98315046232043ee89bf01e20ae41ad810b034a2f1a118d08d046209bc5aa423182ea07cc18a823083e7040c1d493d102ea19fc84690cd078646ec1ad81f304ea32043f087d105b2428213acbc70cfe09d2192c4e70c4e029417ac30b024507ce4388a9c834b1f3c859410382064234105410382060c340ba867f034a0c0c6d68646834b54ac17a83a90b760692081c30d02ea0ea408194c703e5069615e81750cfe0ea40d2835b03e61f3c3ee8c81079907ce0f98321165d06963e787dd061a05d433f908d07520f0c96e8103034a3204333430d85ea05d41d491c3062a009217ad08d07050af619f83a907860d6c438427592ca42ca118c3a92865025e04b8f5e834b01e429081d10fb20ef469f82fa8207040c0d2830d04ea1db20d2c3ad02064aec1898b2e82eb05d4846952d064a423419f914a82eb06940ba81d1075a1b14317859e82eb0c940d286c3211a0d042908175178e43843ec83bd0dce28b20bad3d1068201e484682310fb20ef40ba86e7159d05d61518533074a4c440ba83f2846343048598acf0f7a2d520d2c325067e42341d6823127a2154c36181a514ae0bd415e8a3085eb1f843e88a492a0e2a2215ed45d0c4217e408390fb0ed9069611885530d860c9419f908d030e186c0d28bc70ce62dec06841a5864a0cfc0c38731034a19cc1c282310aa61b0c192833f030e186c197908d0d5e1f543719189099a187c353864b2009069611885530d860c9419f81870c36081c846848f1f5206943e787dd067e4f448468683153a148c19f908d28ba18840838123057a21144578b18834b041c84682310aa60c9419f81870d86123c30d8fa90d061a3c9e885c5040e04ec1a080790a46048c03f81a5057a211445782f516ad1a3e266868f0aa21abc29a838916ad17165669121155d0696310832f28ba1f8c38581a48b3f17e4083918d0ed9154e192833f0682423463a8a490ce6056430f8efd102201e2114c2290eaa010c09243278abe02c2118c325046231d419f8254846308c431b86c484630c9419f8231064a0d0484680790e8603ea192c327016a0eb48398359064a0adc1c7859f0b8a1b0c1d683250476154c397c72f0e63181c3028b008e5f2fb43068b048aa70eb4192823b2386423429b812302421db401f80c108e6359c30f85528b8b41cc1c783ad06b20c9411d91c307ae0954ad682388b3f194430d42fb8b8a0becad6859e8e5b16f4a434727a232568a2f9cbc702822a522ebc5d70be5195e2a791ae8a7b187c0ac853d22c63ba21bdc37b0ff60eda1f2c6c907c906fe36b83eb008a06fa183c51d0d510a661ec8f5e844b0e4c32b8225060e0a62254c38b003e1c9a1ddc3bb095113465258a4709a228c231fc62328be47b49de863f0fc11c9e2998174817f179405f85ea8e4b3c8473b818f1ded1c6e38484151cd11c2637e842b0826398237ec42f085a1d720d0ce231e0e068478046e5869a220c44546d99e161b6471b46df9a3605f236cc18f1da5162e784818f1da11626786818f1da9161e2c48f310b0e3c9a2c4c58b0b123df2332d01508be3a82312c4b32acd0676372906e832f065c312818f033a3c1a312ce330326388a0e9c1d317e914b627d92c08a1705ac06d450589f64a92274c18527f5074e28284e90a620e741be86832826437c12189bf0fc21f9c516832f01e21c3c38e8b3d2802028c0b081b903a6046a274c0f30a5a142c27489d9191a2912296d3f115e5142e0e8850589d62a54079850300f250445e3861b0c3e19cc19981db20660d0c59e4503a8de01e2275c4e921be2bca274c7e5135d) (ReplayFast.packedGroup 6 0x51d44e983370b561d0c5614083954a020c2b082c513a6313c56140b9873e02e4a6c8ace8107020c07c8aea810714841cf808301722b3a015caf30a420e7cafe8ab706562b0c0158aa486570e7c16484a715d502e605c8aa4854f517c30e40d98af21a142bf8a6106fe036212ac3d707be0f34368825484eb138c0b54185868206120d5c363295a1bca0c2c32b253e0cac2aa85cb054e09d427a81ab036e06c41a9854d27fa100495584a108324fec0c28315004a03f41d791231532194c7aa4419865e28fc56c88a515dd0d4e153855512ad0cae2aa82a7014a255a153c2a70a6217ac0db929f06a60caa200c42108563dd21a9c2a70d8d0cae7cd8f81084a3e92153c2a70a6213d40d581b7036244a427c84fb25560cac4ca808d094215bc2b8432b89ea06dc0d881ab225213e495582a704ea0cbc0c2867f0656169c4a0432b8a6e44a427c84a101fa04840648a7b14ba327c38642a789ea06ac0db832f22520a9c0c2867f0a660d4a153c1b70a620a9c03787df080e0cacaac802c854f13d40db854d0a624a7c13a81ab231610642008653054e142a20cc4b9083210947b944b99f06103c7ba4401836e06ac4d584010cfe09d4197833d0b1212e2298c4f5036e0cbc05285c5135614c44ca837f2b1a4f143a88621212a51b46e945cb836e507c27a45c589ea06ac0db85728b4f169c4ca45898b4e25822b9c573225116062c08413081641322c0d05d083e41022b8c5370e0d15be941856e8a17142c30f905320d61034831456f81fa448a1eac28308260f52153c08d014a44a49fe9565094203f4153427589ea0b740d8852303ca0d640f181b701ae4ff413a4555a7e213d22a9c175257d14662978683048513d61a0833d03bd1026aff8518810b1024042448d8812174a243c409090d109e204848c87c710241f143fb88120fea044c40901110fe620483f887eb10241fa420f8812083a038c42700e11096212807089bf137c0384423884601c2210c42100e110b6216807089a7134c038441d883a01c220dc41b00e1106620c8070882f105c0384415882a01c2209c41300e110462088070881f103c038440d881a01c2205c40b00e110be2178070885710ac03844e98ba201c205dc6d10175000620a800089bb138c27444a98ca6202a00bc397002d127621092da829f08ac0a74453a71e114a240c0310df50bce2df82f288ff0de45fc44798a46078c02087ca889f164435b441f883e01c2226c57107ad10a688380a08803127442e42cd8502161415482cd0e7e1cf423c87570aa90fce1b6819e87cf0284237865c877716f41d5c529080d09b619b826c864f026c047802680d701ac193437b8386067c03c43738b1238e205fc0bf061d0d1e324864320610cce728807086631764133430f87ce113c038430d8a52559a180c47f00e1074e0e98bd8854309642f5417380322fb40b98f570c963e720b9c64502e509de7ab863b1eb1034e24080d31ead08c629484ec84030a8409c41739eee3d54324914682cb4abc31885e282c702343b341438016003c42d818a828305bc0ec4001841e1bac3bb8001080103fe0a08b5481f356b455b40f5866215ba073c44d046201c2065c66508ba3a7a050c44b085201c2045c699079901ee3f095f880e301ec5e680cb01ce0284038808b07e62a12073cae3011618f454240a1819602843878ae309ea2ed2065c7e51339028635582e100e2022c07c81590c3e4fdc76b407180e20d1c038861f27ee3eca038c0710d864fc406580a101ce57fc55940e781162a1431e80d11206050c5e340d1874a12a2065c08b150a23d457081430c7a2eca050c08b2b5a2a12038c08b150a039caff95ad00e1022e045807b1799022e35593f30142022c4d140a181161aaca0880cb16da03fc5748be1211a040c5dc80a11731032e9f986aa814319cc89087cf0c3e118c7ad408b81a201ec2e5908d01a2028403d85cb01ce1814a2587cf01960c3403d85cb0fba03fc335945f011503460b280d117ba4484a83898728222d42068c7cf02ca0dcc07f80f50c6e058c4a98acb282219cc30d80d082c71f7484a816506e603d40fb86371962517c07881630c365044187897e82cb2f740b29411133905961b980ff02ca1f4427a8ae282cb44845b441638c3e4fdc7d340f581ea5044302899a81eb18143038b6681b30ee43a881c504021484a2a87530e1e425462184dd075502e619d830080f7267403d80b901b203d40b1816516ce0eec1998aff0c722d420b2c16301ea02e41be839f22061d441db832f020e05ca0b1c07b01720df407a85330cee036431b8b93168e0eec197833706662c1c03c8b8301460b5410c8db3254e069207ac07b0fca0e7c07a8ac10592154a07ac0d90fca2acc13787e510e22a8206cc07b073e08cc05cc0b900f618dc46440b98d56513c542407b80f6058c05c839f066e2b8c5ee837b01ea2da205cc0d900f101ee06c8a1d00f62a1419b88fb017101ee0f4807a82c703645f1837f091e287206ccbe717ba03640b18b292a4a03c44df868317c5058e355853527f6138ca3a84f9193e2a14386875102c5036606c954f15c503665ee86ab073e4fc45728aa10562382c1a18ab301b22b2a03dc6ab133a50445b48ae300f62f720b1c561110e44ec03c813b065e443a03dc39f00f60dea07cc13b05ca09da05cc37f073e)) (q (ReplayFast.packedGroup 6 0x60c53086090479055e0b48b650c0e582a07fc0ff14c10556006852302b201e421681550926055c886938f05a61ae20c4c42f20dd055e2118f7482ab10bc2118ef322323baa077c0ef209e108c73740ef883e10b472e400d82aa0544112800d0a8e03bc056811fa53e097a056c0b3067612d425b806f243a02b49ac804306ae4baa077c2a5054500360a88079001a4464161400da92a05540a88225058a0ecc10f800d0166094c077854d0ca6507a077c0b30676448c94c9613075a1ce415d400d82aa089416283b30a9a00340a88079043e03bc0cb81570d8e195400c89a481df055411282c5076615340068151043e525427d818901de0cec08f821d0bd645042de86552b96067c892915a833f03ac41a897681df153403c819f02ae03bc026941f0caa20d400c829d12e90b4e2308e88858b4234112899485870fa436b929f2b4a166c0cb831700590a962118e3e85473e0488c929f1f4a09f62178e3e844b08940aa80f90466151c12fcf8108163e3a112c15501f2151c0a88079096a12dc112932b0652315412f8f111ee2065471f425f8466094c0c0422581f205542a381510676097c0379239016200fc090846f041a0894195425f867603e40aa82330a8e048c237820d0bd606067c084211f4903e60a88155001a153407c81810466087c12f8f531eea108c2058e331f064df41ae84030f5a3b3c795803b04fa0cec18982b91126450479f86371f263e5415584c884fb4f9c97585e906ae094c889425f82a2137c03c4233a71e4a7c09241c582320fca07cc155292a13dc27c84c50cfe071407889bf01f10716846941f0a9a448c0918653253e087a0a8c15509c60cf438b817b037e05440e080a30942153407e91232282087a0cec4a71fc6108c722415182aa138c0bd84f909ee131419e81bf09861c5c0e0910f00de0544a30819d038a087e2008338838b0cf49568ca11966571485b419d85aa13fc27e8393043234ec1f0831b1942097a0aac00d0a49047e27b84f9023d00960128f7708163e12012c421082a3dca00ac1ef27d90036291814f211a071419d867509de1b2400685eb033900362918155211a07140a7867509de0b540b886c91ff60cec27f800d06221a243438315002a0094226401581c2205c23f400d838a148c0aa908d029e13bc197839509ee13e4262818903020be4006801503d5087627b84f9063e164c99184c0839741343819046838b148c846814f02bf07bc33a84ef069d055629181d8828b46c418b8c66802b1b2416a853b0cea13bc814833b002a047e8c284c0802b3fec2018015140e047c73783d908de108c393904e802b01143a4904f237a1084837400da11a1b240a2822b0a76003400a80d708ae03f408f847307fa473433a80b1067640a20a2c22b211a07ba096c14501e504ae22683de823b42340708817060e03661bf92670d6619bc2fd82a50d92127a05dc1d9076607440a5807700e60a8c3d980d9079a02ec24540d9873e0dfc1d9857f0d0a1bdc00d83b680e70bac0a585d900ee18dc1cf82e106fa01cc2bf86c1025a320c9888a5d214204ec064866f01b21b040ec8463089a1d4419d82c3076e0c140e58357023a07bc1e985270da501ce1758073058a055405d86be80e70bac1be81c500e656b429083b926d231bc3a9870f262204ac52e407783b217641cf82e105d601dc1be823300e603cc10e8753076e0cbc0af87b329520f3203bc1d905d614842ec814b06fa09f438687510f9e4c4452e936b10de4284359813b01920cbc337807703960c14a10835709e60476a11947b089a0c9c10f811c84fb15fc29d81d9212a1f74658945d01e21884178415f86fa56b41198073043a1d4cad7815e843b0714ad685210e1e1f449888a5d21421acc095c27d0e9604ac33187370eea08720a5c2eb073e1aa40ec816f03de052a019c6bf0afe19b400486bf0afe56bc13580330ea50516279861b098e401a019c38b038a1c3c3e883552622297485080330256051433882d28bb31f940ec45d38c36174627990068acf19cc2b3459f8b3e1b6c0ac861f1dad172e7f68ff7082239322e2c0750775120e32484828b8309ac16387008b4f09ec1c091ac8ac3192424045558b5e190c212440d9c6210347174531a1921c44ae2450baab2136227ac00719921a5c34a8f90821304244d54489a9f60e3c1b1871288530d2c21484888997396c2058e668973102c732442984ce32ac214440f9efa3e2c2078fa086e314dc1b89283256d0dc695a916686d309141b8836918f910669378418823f047c0ec44a7885a107c7214425884a0fe2243c0a9030910968ab8426883332ac19443afa2ae121a1a9c6cf1f7d0ce67bb841f1f210cae3978bf0851339cc20b9062833349e48d740b9867225ea041c9570057020c579802b156e181c05c8ad901f2040c5618623058e2a9419f85170c3e402405a85c1200900ae55286a5282228fc041802b04922b6207ccaa501724cf456c40b98766020c36380830d4a00aca278a3e81071a940418ab7282228fc05c819915b1020e352808323760a22041c0f90656020c1e28ad886570cac35240f98d4a03e4195c6c3051103e607c828995b2020e0418aea81f30cbc3528103158615342668acf04d60e8c352867309962bbca208aeb0a460a2451f4083873e1a9489082b10fb62bbc3748083147e) (q (ReplayFast.packedGroup 6 0x28c19a86c90636026404681190f06435c19c80c100fa03b219cc17b00ee0914194814f0636076404680a306460d940fb853b08e612f493780f901d50c6e12281d9014605bc29d82d505b6128422b80fd08e60cd4a228c5506350cd6365830383da174a0a7c077048a05ec1d3830303b101de0ec80772bfe0d040bd938525ba06e44c1812480ef07640b781df029e01dc1bb42ff8bd60d0c00182fe83ab43540ea40eb848a076407583e486070234051810306064b72040c5e9257e020217fc1d70102178a122c343030907e64a485891271075e2f5800321b50746216841f1cb103ae05183a081a302e44d781d90d8607441e2871f0eb102e61c589a50a3e18146e787cf0fba02e481780d1292a020a068c77f135502e606886230c4226941c58dcf0faa1b8c28f81d103b202e4a4a894d211a0bfc4a784e9006e01e40bd8245129100de19a8036817326ac0ec908d01d601e40eb954103f2058405c41d7929e19cc13840eba11a26ac4d286050c6e07649f88341129a253c86686830ce603ac30d85bb0502075c75440d181a22692195c04b02490c7e14e8976855b4a7c156431b87421b2434f8fe10f563afa11bc0e1072e209c11b8cdd03c10c5e8db911700b90c0e1ac832285eb12142b3848a84f3139c03c40c38bee09e40619288859723541f342c5884638ca15bc20f25460f8a154d14100064aba140c9790c363ea210cc38d068a423c10c95c50a0e4f7a111d2ed2055087646a80a080c331043918060842f0464237865902e5016602c939b1165080632c80d301e507ce017808482ab0554210840b20c105568288415207d031e00c8b6e80e31034038841b1ee502be2da85ad0b663f5a01bc4df0ce6155a01ac3a9032d000e2c6858f0bba177c2ac81f7018e03cc5f689af0006107c22e84230816341c7c3803504b639ac73d8547024602bc1dd403581e626bc20f845d08163e1c01b8253006a41c48db926f065100de6838423083e07dc7358e7b086e151c2958122806b023c7c980371ed1000e2ef8591006a000c12d81da8007177c2c880350006094c0ed4003818e17745f685930b1a164401a80030b22163400c40039ef23cec4d7825d02323d3c7b98f271d5e16dc15482230006132201ac0c70bba177c4d780f303ee164c2c8858d0b1e0554051809b011e096c12980790dc2137c7be929d1eea46dc25a8035202a3f6c80d8fcf1f823c742a3828100c6119c4d3901682ab031c2ee85df17da26bc07985910b1a163c100842d02aa01e409180fd0046138c0f9904c82ab177406389af024606342ef85dd0b1e16342c880c717da08040798023042e05548944217818e17744d78125236e177406380f30b22177c01189af020207dc10b85290a8e3e0210bc6e1008e05f2100c9af01e607dc60b8e591cae39742308e19024602f401181f300f2137c72985470a5107ce07984e3058a0ea20edce2f082e3dca0cec4231c6d049e324863b0401031e2ef83010d52031c18b85df0602164c2c8858d03b607cc5b7812700f2028c091806908de008c271821d033a190c73c41278602173426f8127042e0b2c19b8fe71fba108c12d8e46842f2eb405782d314f2085c68085c0842f29e45c58d2724e107ce0ed85df0602164c2c8858d0b1e09ec7978fa7042e3de20edc0c7062e177c18085930b2216342c786070c922dbc5e881f300f250440ed41f3a822028cab582750339076e19b839f06b62a22063c3170bbe0c042c9858d0b1e177406381f3056e076c34c833f11ce0c0c05184e305e90c0e03c8159092623145dd42b7862e177c18085930b1a17742ad8559189a040ca08908f21f218d40ac807904ee124c32486431df107cea18838d0705031e2ef8301018e07cc34c830283e7031c18b85df060216442c685dd0ab2157434582b708b60c6c0f9810309510c6e18d8683003d0c6e3418a8a818f0c5c2ef83010b2616442c785dd018e02bc3ef831b00f2028c1a585310e0a065a18dd427211a2ef2063c5590aba031a15bd3cf01460d2c21b812319560bc415b84a8862f177c18089a485e301a4324863b1fd2108c72442019fd2102c7f9406980d2102c20b8e5680d340fc2118e62803f0804178810300d230e42918ce5003e2dc45ab8ab929ca2d22178d18928de0bc4169401f8402040c0348c390d32007a188c221194e51cc23680a0803f2a9c5998b19161a0e0400f406980d22fd49f98bd4840301a45ea41e382323af2034c069031a0ecc19b820106fe187c38281e3174207e401586b529063db20f1c52319ca01a419b81e316ed0806034818d05a60bc48c441e38b562fa20a6c46f0141035e053940c80d301e40348523289e058c3638207086243aa034c5030a4633940f18147029a1c1430f806901ae10c42508123062201d4273839883c7148c0f2835903c6035c28187050c3e0c5c08c84a1014a02348c481ad04010c5e2918ce501560c460918233032e01d4237872d080d01a60a381250c4e048403484a1036615bc119858085e3024427642e185c238bc2108e3485c310bc2118f7685a7148c06742c5a8860d24a1681488587138c2f842bb8d06504c9eb86a0854741dc2159070847b38fc7c084111f1d0876211842d2091067e03a80fd08d2052401381470c01065e0cb9041082e39620cbc4230971060e0978cc08197199423080ca82d3) (ReplayFast.packedGroup 6 0x1bb4882935f201a03847f6877d1ff6328434b900e81c3005c2e7827b0259030e00b86cf001216fc96783d90186401a06cc0090b7e005c1ec85e70b22172a045c2eb1c260362039c6030c0e084a004c00900e608d4846801701c601cc2c986cf011644fca8d829880e7038c04580e100e6022c07095ff211a167a070c01703b20e5c070836081c700240ec80a70146096c00180170bc616e4362810f0d3e047405a81ee8117005c36280e30116043e004801703b2000c12d80a70bc6075c0f3408b8116005c18140fb802e0764051854081c7022c00b812c81170f14071407385d6005c07985d904aa01cca8f83cc80e7005c07985d9079a15d40bf847c8013022c004833f05ad002607d801701e61b240d5808b01f60cbc00b80f30bb201cc2fd810f05d631943e787dd00120a9c08940098bb20024465410f8b1a07641cb80e1021e4d9c0f040738d92044400b80f31f563d7c16480728223005c0798de70be903ee04581d90222045412b80fb189a50d207dc08b01f60cbc0ec81030bb215fc16c86b50af103ee0458111002e03cc30380fb1f5504562ec83cd01160cbc2e6801701e60454a2e87e10fa203ec061864d18ca0bac63a81be82230cbc2e6801701e617640ec85fb0b1a04441e681150c9a51743f087d118ca0bac11b8615037e489c2fb9468822b17fc0ec41118b1a005c08892270256185a088c26f10e20762045c1d90116044412e8221022a051414a82930436046c3a282db162d051600b936f0c6604ae2fb8720822b01dc0458595002e1b2c0ec81150d3e04740b781ee823b40d47f082ab1fa5045603b801701e6131c8d14111811607640888fcb02490446045858d002e01dc30d85d9079a0f7c1ce85fb002e076408782eb0a42333c63780c9140e0f62087c01703b2185413987ec81f7005c36240c3802e03cc30282388177005c3678485074252848a2408b802e01dc367801701e63d7c3248faa80e301c47198f8308223dd203bc017261901ce00b8114806f1664967403380da435a00dc37f0709005e00d908d0036005c01982eb03b2040c34f83a300e60bea019c017003600dc2ec81d902060e9c87b8cf90d32022c32880790066071c3e783d723860cbc1c8869f07460e24135874b05a217ec04a82f503ea14ec0618374806f006c0ec81030d3e0e8c00b803705d601dc039c5d9284e01e41a080730176528c33e40bb81760f3c700867881773804342407380e6076203bc017006e0bea039c38700ed00de2ec801b03b2040c34f83a70392470c67c8699011601e4197848500661f3c3ee9095074608e417a851d0a66517464086210cfe08040fa85cd03e200da019c20b2a5608e200bc017211a006a00bc1410036167c1c783a703b2050413d863723863394070869903c2049400b807909f248e430f86db01f60ff40a28e911f1611040028f7c803705c41d986c90036197432f86210bf600cc0f7837f073e0edc27893c480670ecc0ec811d006607642ec82eb017605aa019c1d9003601dc27280a52a15007632f81230596049200dc10f031a00741d9837f073e1764039867d1c161464a1d862d065e006c09587e105d61ec40194073821e00741d9839f03b2044400d812b00e605aa095c1d9023b08ac0ef41118a66043c00e83b306fe1b241cf81d9076e4f143a986210fa2196c2fd88cb0d660bac28e822b0a7d043e00e83b306fe0e7c0ec81ef076e1d4484a87dd021e32c4a2e80f10c42561c23a410f86fe1764366848f0cf903660ea90a0803b0ecc1bf86c9073e076431b80d91b1e3644088815f021e07bc1da87510fba0474112812b1fee100c8fe85e9003a16347fd84670cb504ae20584171fda32bc726411d89360ff42138ff70eea44dc1fa85af0b661aea087c1d900ee05ec19e810e82230ecc364813e81b30ecc0ec86c908b2047406c816f00ee0444095411d876607643648459073e057c095816f029607bcaaa811c82bf07642f0833b01d6057a06cc3b303de01e41d981d90d92116434f837f073e072c85f80d8839717641e6839b090903662ee8307076603620dfc1d90d9607b41cb80e1046e150c81a41ab898e3d7a005c7df00164a2a0aed28b02a30114195404d84ba09940269472829f0ebc1fc41319d22117c7be41178b2e45ca07cc9772242269204fc301135d007620f8fec801b01dc271801d28d60034124861b02f60bfc075912902a2187c8b189790545007600680770586027c2718343221e024c075949505ba153489480f902a204c40ae801d29a2045c891916309523e82098c42b00ee10840bd84e3001a0d0c0df8f7481f301dc271912902a2187a006c07701f200349fd40f980ee138c075817b01f2070488782bf2c1103e603b84e302f606140dd86d701d613741878ca122c6074409840eb80ee138c0bd93fb0ad203e4119861f01d60614098914b03a104c618785cd0c3e452c0e584231cd903ae29d807709c605ec9fd814f01f215a40b185510a9a0704887809902ba007409880ea829f14140819445283d03ae119855106460d5c1b183a7283e03ac07682fd043d03ae1ab8233035608a40638655043d031e41a80c680fb0a0c1ed8b6e80ef01dc0a781d9014605bc03e86c908b20cd203ec077029e0c6c12281d9014602340bd832306c603ac03e942281d7128438b80ea80fb01dc0a781d902de)))) (q (q (ReplayFast.packedGroup 6 0xdd41df81d28167046414e9387054205ca056c00f053d027e080801101fa047404681f70026009c09a846d015a02cc2f5928b013e0bc406f409f813e200a06fd0d9006902ce22980a0815b046414e932f270e0092046c1b10caa02348868024803f069c00f84ec811b069c0469257003f17ec04a8655011a069c08e81f7003e06b40d7910d014232ac8dc8265096211b40918966811b069c0d88655221a02b403c808d003e06dc04cc419004902360d881a7015a01e400f808d221a195405080b30372026419e861e816732ac0da826512cd02660dc833d003e19540508cab293e452c0868f7c811b069c05680790362007c32a814102fe04740fb808d1956058c20385632ab2171c0e38099024a048c28d80df052e0a540cf82612af2093458f4099836e0ca2046c1a7015a01e40d8910d0caa07dc050808d081e028c0d981b722960264051830511a2332a046c0a3011a06dc2fd809524a2187c8e9955927220ca2056c0ad036205040d3811d0caa443410780250bf602540fb84b50966114422b84050a52100c3df8121024606ec06483270166071c104836f05be4fd410c8ccf066e29ea10ccf6708423d82059c123024200fc06485fb23a603b416780b316de169c5e8839f177621cc3a987d126f102ce28e80b30056043406d87f906fe0e743e78c830b921f7423d8b86821b10847d040b38a3a11943b987d7021a1aca056c18d221a06c432886550282069c10c84ed004a063417080b3291602b41578980815b10140c692d3243e12bc62a824f015a4aac11a826d0a7908660fb81a7023a06c432a85fb012a44340128529041f48bc0d341b1a21a06c42cc8089004907ee9308bfb014106c62cc81b10c3506f603a83aa83631b1c04481a702fe04742fd81f72786005408181b1038e025418e81bd024611dc171800d24de06ec0fd8079043205640fa8ed108423bbc3468eec83eb17cc1808492837b04041d541bb80de0b8c00680b10a524b220d3d10d034e087a0d8c1512479069e32a8599011105ee94e80230245045608a826e80fb0a7403e40e181c23d3c22e8f568227083c95193fe801b00341fe8112818f0a740634117889201c2089c17102f607d4ae8404fa70e099a00fc171027e044c13c801f009e09a2089c01f009e05c418781b1034e086c92881710bd9007e0b8813f037609e400f8171037609cc92884f4803f06ec1398171037a045c09f827904ea111c2c081130d3a007a13cc6550b324b3c054808884eb12fc26c4273822e05c40c2848704b6087a0ddc17102f606ea134c6550b1a166491685e2809f013c885411384d2104c089426f9eea102c7c1426b8b8e142a134d01d0816404a00fc01f207a1054823401f8816108482d4009803e002212ac2d30011094613c8008849b09d400442458ae6002211dc3bd001106660cc800884730dc400442378ae2002211ac479001108ae8c580088453459c0044225864a0022110c6570011086e26e800882a7054c004420b8aa20022100c83f001107f6296800883eb4ff400441f18a0a00220f7d41f001107b61348008815702ac00441e78ada00220f0c3f70011077e457800883b3513c00441d5901a00220e8c2e50011072e8dd8008838f504400441bfa24600220d5c535001105fe2a2800882e3138c004416f89c200220afc5370011052e2738008828b14e400441418d86002209fc54d001104b62a5800882571524004411d8a8e002208dc5230011044e20f9010814b044c052811b1f0608cc2058f748237044c0528233022b104c20f8f7282270294089800d2539044e0528233043d04462158f84821f120c25640fb885a41a207acf570c8a3d52079d15f0141038e12684ce81c33c947a78e2b11ae3cda06cc0d90846108473a40d9a0aa10bc72d40cd82a20282065cf571f3a192c7bc842101963e4c22381930d263c2c00384bf09ae2fd2065cf79007604ec7ab8f9d0afa032c36c82031c6e1fac1898f42819700242be8421007e10ec7c386d51d6a046437a8d9300ca45fc8c8859d1e15030e00c849281773b9c0658492813f0d143634097850a0a02045c0cd0a2501de894800880c3505c0044053a35e002200bd1890011005604f89a48013002400b80f30d8a025a004c0150012014c1288076802b0024029825100c20052029c0170d8a00242df8017259e0bcc029907d002e00242df92cf0ba2014c00b80f309560764081869e80a7018400b8053011603d492f408b80a6018400485bf002e07bc2f286cf1fc20f2c0f6405380a6022c00b80090d9216fc17992cf1ebe371c0f64053801216fc189801729961b240799607048e31541ec831500a603647fb900d1e36403c17985e5259e16cc33084a51e4a15dc80383fb03fa17f4174408b869a018600485bf002e07640448061020608ec045833d02de005c36781ed027d022e00b80090b7e0224030823b0bca0764081808b07960cd2045c01703b200242df808900c2040c11d80ba811317ac00185e280c303ec00485bf01124e1467c834100c2091c8a9849080c307640448cf906820e9c1e19385002e002417980fb0b7e09040618f252afe189c18580c9062e1df436d861f1fd6022c7ef8e4b00c23fd2061c69f002e03cc16384088113005c07980890282131a044c0090186094400b86cf05e603ec0c685bf06a639347f0802f0112) (ReplayFast.packedGroup 6 0x34a02dc12302b2056c09994c50236071c1884057805e052c01d807902de3b240cd8f4d04ae03d405685f2805f052c01d807901ee05bc0398f2500ae00bc05685f31d9100be2c2802f024609dc2378f5100b6021437690f3220a084c30483e301ea10fc7a740e19dfe063c764405780e6015c0918125029600ec03c8047019a044c0ca8f4d1eb603d4a65835101c1044e0a5816f03ba187c78c40d782fe11ac045407380ae00ec07b80730c9203360a5815902de0024275807880e7052c01d807901ee01cc324861f1e62120409b8eed00b610cc77840ad89d60022039c6490be6071c5bd4057824604940a5803b01ee05bc02b80730c920ea2039c03b01ee3c940398bc705da3b22039c02f024609dc2378f5100b6021437690f3220a135415e8367087e3b7a02bc159008e07740ad81330392046c1d486491e4a00bc03987290de2021402b805b1e2a331c236403b81ee05bc0a584cd0c6e00ec06681250246094405e8113086610fc0a8865f0cb205fc08e81410c3e04bcae080d7010e0cbc1208313015a009c0e6846b028a04ec0ac808b0012343c06d81a30a2d05160c3805b026e10942d48f2c826f00bc635872303e504be30f9307069a220c8a5901f04463f0a089c251019a18dc07b814b0226120409781cb11063d82097c125069a05041d381e7078e43dc4c188110c3e452c77641138c52048a066c63701ee049412880cd0282187ca7a865f296610fc24483a7078e43dc4c1914b1cb2117408984931c39033606682510c3e38ec9b080da819b048c078812502960d342f086590c4211bc30f80cd03c238ec9de8516807738ac01d814b02b207640a0863701ee04bc21f85e1069a220c2408fda825f00ec0a58159024604940ec817f008e046c0e486370cb211bc23595c101163c946bc92ed1b0100ee31b80f70076387c2408edf086610fc7708ee325da5704792403b8c6e03dc097865f087e00ec2408f4e8077390c22e858300760ada097ce2b04a2050431b814b031e066c77f8f4d09020d341898f4f270e021a07bc14b01ee056408d805301ee051409b812f0d8d05160a58159026e0494023812303b205040a386590bc20d340a2414782fe18dc0a581590236341c237865308d6022c6138dd91bfa4bb440240f784a204dc092814701ee052426d40f7829204dc09781d1024602f407b80ec829304dc0a4814103a253d432f8123091202f40764149826e052c09182030db20d3418985e1010e196423795c0828f04dc0b7814b2bd6157c36c414591063da209bc44508820514222843b014e04da0a2c61f014e04648a5900520ee416475481398c96127209bd14b0c3e401483390770daa3b02097c61f029601e40b78c391f4e0ea428b812f04060f04a18914a825f048c0928d07023a05fc0238159232a00240b38cd31e2e022c321846b1e4503ee083919880d304bc07d911900d104be07d812f1cc61054738412f885e105c830410d889e0dea07dc19d1ef216c4097810d080603ecae786d7020a446477a818f1e3d03ee88c80fa825f043472b91191ce104362178e57021a10ac735410d8b6212dc36b86d9020b01e40b885b08197186c03c81590db23b4c785819303ea124c7c984450882032c00c410188824a7a075c4cb0846105c82140df882a3e42061c75b069902ce119821f022a02cc060c5bd011101b603692c48177117416640b3843e04540bd80b301d601e2059c4df027e195405982c51ee902ce0f8813f0ca608ac03785bd06ba572c00b829b00f902c62dc8088815b0514130899f04cd01fe03f842f0e49010622e84211ff9004e0098123024211d401f938b008217ac00181648083004c23a812300de05fc23b8121018200fc0138501011a010407680ad00f205c40d980a3035a101c09c95650ed615641ac822c815b11d4091806f024200fc0c680b104921b1a020c08d002611d4091806f02fe11dc09080c1007e009c9378255040e187c0d9923b025e0dbc27682150b420ab4125832880270104009803584660092009c15d0026081c04485bf0bd603f408380350082041404680ad02d202cc064811901da0bc406f804917da0974197834502ae1f4c46940b38032049c5f640ad8026075c10380fd006a01040bf84710a1202b403c808d00d23ea408c8cb305721c4418280c301761a4477d40ad815a12840d692aa815b08cc046812501420bc42f580df0e22081c90a80ec8083004c01a80fd020205fc08e81f708d2010423681cd06d602542888027013e05c4655828707a21cba04fc6df00f10106009803501fa047404681f70a1a17140de85590082003c1f7820701da085c0924041823a07dc28681010619004e080817f023a07dc00985090a1a04cc312847080271b5c01a80fd02fe047404681f7013e01041b581190366004c236813702e5027e36b80fd020204941b68047004e03b40e6814708da13b405081d70c1d00d607e8101023a02340fb8011015a009c04f80b3021a1b5c099846d01420224178819f0292556401a419f8dae05fc09980a1026f075c898410d811a0404056809f01fa009c008817f023a07dc086823108e21424955410d811a02cc0568011023a07dc0b881b907d60434626819f014232ac23684bb026e0cb20cfc5eb21f21b1a086c10d04ae17aa086c12505220a2c08e808d03ee034c050846d026e)) (q (ReplayFast.packedGroup 6 0x25600683410127024c16040898b7a002c0444093844a02ca03ec141012d01ee24a84ec80e313b4059405989da12dc9c780a0809f38d402c81590392046c092812306da057c03b804f005e11a410e4059824a00c413382610626162a018c22f005e01c200bc0790062005c0ac88111da100c6092802f11aa0284237803102b201647bb4031824a00bc46a8f77024a00bc46a80a11a5e11bc02c88110062388202cc3dd061e049412880a11a5e00bc2fd809500ea046c0e382f900b204ec0e881e5069a220c1af856b056a222a02cc031184655ec710403180623d047cf80591ea9013e128804f02b2162a027c11b01ba3414045858a808b002c03c401f8ac615ac345400b808a002c00689ab044a0cf400f4045808a007c005833d0449007e00f800b04760034027811b02d62c7a038d387061d013e055800a803f002c313814b014a46042f0801f061e11bc46a8658808b2694038851d008a0034084800b074a013c15880b712ee0f2449f404f801608ec2978045132a0e2c00585e1029602a4187800d009e0cbc1428242808b01c40f48045134a14740068109001608ec03d87d101f21a0c49c81f910920cbc3d8895e80e34d1c4ab4045801608ec4ca401f8016052c054872a8017002c04980d3027e007c022807101ce1954883807c808b061412d80d6803f024c09f800b001a011400f818505c615942ac85c30e5a02341594045827e008c15481be803f003404985b1061d002e0068045003e037c655910700164a04131407d81660f5418f401f808a003404980d301b201f418782e30aca15642e1872d0566007c32e407d816626ac94e80ef016602344d284d307b5011604980b3008a034c00680df1356134c03e830f04d60b8a03ed29d0b7a03bc2f4808d0b2601f206fc0d9008b037c049800d008a32bc086404581ce01141f7859b02ea136206fc00d0b6103660498114810b065c945808481a7024c06940d781ae104c06f40d782223e0a069c0d3007e0034059810919c60a6c11c40d381a601c49ab80e681a7003405981090166338c20387df0ab20fb4187829b007e08e2062c3a522c61fcc4a24093812605c4001810902960634062805b22320202062c10505c21f7c01182e102be338c4d28019011a193c0fe84768127040406980030296035c937802502e24d1c937814b02fe06dc0d682a90aa60da404980c481af000c0b882c081a706dc0a5817101a649bc171929d0f15034e0a5810104bd02060408417085e3e12068ce5d085e415a004c009135503360fe80cc815b03444a2409982be11c2042c2891f16107471d406b80d6498c9c7812480d701ac05084b7010a000c276406b810a06b48e0803f01d206b403584b70049021688f80a1096e26ac3d6868301b1020671a84151c6101a6091812100de205202dc1db0816016a030c6590025010658e8b3318862a8a01dd14b2031007694180d30159000e020803b000605c40a5806100d202140a5801c80d305441f740618082000c0a5806104660072030c5590082052c0b882e3253e0092020c03b0006072c02081710296057403481b3035a028c040858f27ce164c04c824d00c2154c02e409981b63bb47e2901905ce2c42034c14b02e205ec0ae80d6800700ec0a580690bd60bfc00180a302ee05b40d281250246012438a4069829608cc01d8171029601a4042c1ad013101a60b8814b024a048c0508cab00ea099420385c7065218ac2cc872f00d100ee0b8814b036e06bc0918233068203dc17f833d014201d420385990076021207bc14b036e08cc0b8801d02f6035e02081da803b048c050801d08de034e0468658810b05c40e94041829605c404280410842102c7c280d30296102c04281710082016c0d68f05036e06cc0c680d70b1e3b347c581291ec5035e0a581b7014606b404040d3829605c40428041081611747c34041884205ec65581632506101c32c80d30aca15645f68641008211747ec876520e9033608c8228815b4a74941865c810b052c046842108460f740b880851cee05ec11e4085829602340b88085015a0b8c09e8598815b10842059064810b052c04680a302e205ec615822080e7046c096405b884638c201dc03b00b6034c091846f014200bc119405b805e00ec31b80b1011216f40ae82f08077016c01d8d07005e01cc0aa80d300de4a0c087811d03ee119a039c05b007618dc01782b903ae02c40448fa90b7a19ec0398ff108163f9a039c643068e1a44840403b8076016e017929e807700bc01d80d30c9219146c08fe5021e35fc205811d1fde015e0378467250500ee31b80b1011216f4093402f81ee00bc05384450076187c8a586450c92400201dc02f0882111421d80a7029600ec32f81410c3e0d34441914b1fbe4064815901f093a1b540f18ea28077052c01782510752187c22080f717da2dec0e381590be61174776402f805e00ec59e802f024600ec07b86490c8a09dc07d8f54805f048c092803b01ee052c017805702b2011c0e4811b019a192431d8c111c9a035c724405781ee00ec0178057029601e40b780ad0be6386a02bc6491c5500be0a5803b00f203dc017820500b6015c039843f28e6071c324808480e7052c0b7802f040a016c02b8123007601e403995c1029601e407b843308de034c042c5f30c3e0ea42b08eec80e7048c05695c108de) (q (ReplayFast.packedGroup 6 0x19473e919d1cfd0016002925d1f090066012815f0006029c096814103be00b401180790fca04c40204017805a000c0918469089500260018091004e0734012815f025a050409581df005a008c03c94450032004404c865908760ffc092803701da474c067800900a215dc2ad8031048e20e41a680170076452c7ef8e4f09463f42018c15f0256000c04c843b024a00c4012865923a6004c0968141004601e43f280870662013c19783130086022c68780db187e145a021c0250c6e008c03c8043000501460af812b0006026421d81250062009432c83ff006e474c0e6812d0282008c03c83790a26022c09a86e5009e00b4026c0250c6e008c03c80030b0e010e1b985a5091a1e9c3bc8426806f073410486130c22038a00cc15f004a51140018091004e04b40a0812b03be00b401180790fca19440178255173603cc0538057006e03b400c8040806f19440e6814102be008c47c83930a26570c09a84970cd2450c1088227189a030a016c0250006057c0488151270e461c1f885910dc2165c32c802d025611040178123024a095407e846b004e03b447c925527c500b6012815100060fc40bc84fb023a00b41fe8245046e07aa016c02502a20fc42ae85590d1605e408e8591230e00b2012c025003b000c0b783fd048a07c400e8237013a07aa012c02300f2057c021803f00e6048c09280fd006e013401283b101da050c02a40258006057c01f8073024a048c07e8025020e014c27f81d5027e008c03c805102b200bc02a8297051e00e2028c33b1b650096001826100920094018404d808600fc09f8003087210fc026804b9c7e3d7c7c085611f5500de021803f00a6048c08387e5024a00dc064851502be01cc0118079167a020c2688319163d010e363908d00a2186c124861f0086008c025807880a3000c011908d0c3e010c03c802f00a2042c19f804a80af3154019809880a3040c8468003005e07c402880a70c3e2cf48a580811f4d014600180a7087a466404c4043800602440af811b038e082c067861b005d00d601f8003086610e41f340259bf203b200ec117000605441cc40138ad61962008c12300061af40df40038166010c0128003007e023c08e81f700220c9c0e68057006a05ec00e8012806b000c01f81f70086004419381cd004602cc03d808d023a01b42898455004a08c40908057013600d407680130cb2094c1ae825b0bae313411f4035800600fc0fb804300220c9c0e68023016601ec046811d00da144c22a802500ae49bc04780cf0c3e004c1b785d70cb10046001803f03ee02cc08e802500da073c07e845700ae11da001c0250166008c00181c9023607dc118812280070044012812308de02cc0018053011a0182001c011024a02cc011811d00b2000a008c025024607dc05980110b8a047401a4011804a048c03a80b3024a008c00883b1013d00d601280b3236e000a012c0b3004a00d4058806d0a9e004c09640258466009402d805100e2016c021825900a2195411980c680b708cc02d4051807e08cc11e404380de17ac0288069007e010c038c1192ba5010e03785eb00d200fc32a802304661e9402180c680d308cc02d805183ee02cc03785eb00a201b401185bd00d24d2c03a846f0b1a03f4234865b023a168c2e2802703fe0dac023809e80df02cc037803f023a07dc02882330046009403484af06d611b2037c23305c101b601181ab00e1018e7bb845f1d1500fe09f803f0876033401f8441088a3e9474a8f8102723d7a01fc003023e008c25b8070800701fc0018079007e01fc0428f11027e097c0c0806f0612487c7b881911db500fe03f8f110166022401f846f023201b431b865d0cb616f41ae858d2696094c7af8faf1e963a5479a806304fe269a036c089010a024a01fc07f01120214090803f00da024e060818080db06040cc863700460d74036864f1f023d2c7d58ebb1ebe02ec79a408984be021694f807e80ab0154788407f84fa01fc73b9119054a397203fc07f2232108c7c0407f8846021401080d100f21b5c03f408581de4464042842b085a39da042c0ef22320624737405f8b6e017c0a740818c9203d203ec0e11c5501ae01590df17a9014601084ec809705648a588111dad00de029811b053604fc00680bd29ce0e341c789832bc203b4007804b006e01440c540379db6014c08d813f001a01e407f84930c1a1b64065803703da0832028c201096e016a026c15f03f500de06a814c8047008c010c14b006e002c88c8003004100de0a5800302e202042d882e08047002c00681ee8007003400586c70046000c05240238016013409f400d801a0142010c05b01820b82006c341006e052c03e800d001602d401080a3085212a40094021804600dc0a5800b0bd601ac90581b900fa4a4c0104023816a00dc0a5800b036606a4091802324164bc40094023806e06cc09280470246052c006800b0852057401181d70e220214199869101d501f60818051801600dc026c14b002900de01b800d014a04240564037806e0d048468cf90386060c0e04037861e0134044800d006e0d2c0494037812a002c2f5804d011204fc0068037073202fc0a8804b00a20a7403e4095801601342f5859108910226006800b03ae05d41a08449112a070a026c00d0016022421a8095068205d40e181c1064202fcaff908d0099) (ReplayFast.packedGroup 5 0xc0008005135e02e44a28003000226944d78605000a1474003800d00f2046c84691630d5a1f54371807702de26ac138898a800b00040028994800f000c0008014800b000c00089af134a425c3ed86e906fe00142218078800b000c1d9802103dd000e000800303da2654000800b1266000c002800701060cdc000853306fe52e4121801b018a1d4c33f816106760b5402e8c7f1289001e000800303da2654000800b000a001c4d5800112ae310c4994007801601e419b815f0002046c0ef81f7000a04ac1cf837f03920edc3a88753010642543ee87d1003632c4640816101e219fc17b947f080a269422b952b059e262a002c001000607b44ca8001000607b4a4a89ab00160014000839f292a26ac0a991630c160112002c001132a24cc64689448007259c000c001005a0094001803f027e048c1f3804b006a193c2a74003803a000401680030fca04740158005061e029c011807921be2ce2002c003004a050400087e5023a00ac1d2801d004601e432980110a9e03c421e806b000a32c484a875106fe0eda002c125004601e4197803d038a0682000c0030122057c0958005000e009c01280010bb617540968653087242140728655005e095422281250192048c07885e10b9a13340a081df004601e43f2804101060e944df8cb10cfe1c641b7870f0cde2c7c17782bb14a5001e01286370006057c09580010872109c3bb9105012217844148851025a195422281250ca6077c01180790052050c02480471c4a1b6403e837318d61554794400182be04ac00280250006077c016802300f20244000800f013a050c28d812501e6005c0098049008e196424c817d23a6144c0268d04800b057c00180fd08ae40840914001804a057c096812b0006002400b80a7087620a400280110ca200cc01286370006109c3ba9137005a00047598f9d1eee3d047c2845d00bd000600380011d5a204c7a8400180023ac46a98f3c80031b54000845d1d69001e7b98f4f0daa3aba002c0250c6e000c0af812b0012005c21d84270eea1d5c41480a703be00b423581190cb2007c00c955923a648a4b03827b000e02bc0028f731e9e3dec79d82ab1a3d00160128637005a000c213877721e600143bd87a90afa1232002cf77000a3a2a00fc025001211ac32c815f025a005c08c8003025610ec053850f0122009c0e6814103be00b401180790fca00c400f800700821a340314031804a196431b8003084e1dec3d4802d04f600c47b98f4f1eee3dec2aa8c5700ce01947938f3b1e06234414680388063009431b8003084e1ddc87980910fca008c0028e831d1e3a2c74385550af6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33775 : (runProg 6 (evenMask 217) (s33775,get4 s33775 0) p33775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h42 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33775 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3998 u8 8),(R Z7675 u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4974,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1798 103),Z5968,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u62 Z2743 62),Z6660,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4215,Z7843,(R (R Z162 u8 8) u20 20)⟩,⟨Z1108,Z5144,Z1108,Z1108⟩,⟨(R u40 Z2044 40),(R Z6122 u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u103 Z333 103),Z4568,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1355,(R (R Z5318 u20 20) u102 102),Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R (R Z7296 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4819 u8 8) u42 42) u106 106),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1505 29),Z5510,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),(R Z6472 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3716,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4061,Z7712,(R u65 Z30 65)⟩,⟨Z924,(R (R (R Z5022 u42 42) u102 102) u106 106),Z924,Z924⟩,⟨(R u40 Z1830 40),Z6006,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2787,Z6758,Z2787,Z2787⟩⟩,⟨⟨Z183,(R (R (R Z4288 u20 20) u42 42) u106 106),Z183,Z183⟩,⟨(R Z1147 u88 88),(R Z5198 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2199,Z6180,Z2199,Z2199⟩,⟨(R (R u60 Z3073 60) u64 64),Z6987,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4733 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1406 91),(R Z5367 u20 20),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6356 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3488,(R Z7387 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z585,(R Z4863 u8 8),Z585,Z585⟩,⟨(R u29 Z1567 29),(R (R Z5566 u42 42) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2574,Z6518,Z2574,Z2574⟩,⟨Z3773,(R (R Z7476 u16 16) u80 80),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4106,Z7738,(R u65 Z63 65)⟩,⟨(R u91 Z970 91),Z5067,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1859,(R (R Z6042 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2847,Z6809,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),Z5225,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,Z6238,Z2236,Z2236⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7164,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z471,(R Z4757 u8 8),Z471,Z471⟩,⟨(R u91 Z1445 91),(R Z5408 u20 20),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3547,(R (R Z7417 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z616 u80 80),(R Z4912 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1645,(R Z5621 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2612 113),Z6556,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3854,Z7512,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4156 u102 102),Z7782,(R u1 Z101 1)⟩,⟨(R Z1038 u88 88),(R (R Z5095 u42 42) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1940 40),Z6078,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2895 49),Z6850,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z287,Z4446,Z287,Z287⟩,⟨Z1307,(R Z5268 u102 102),Z1307,Z1307⟩,⟨Z2273,(R (R Z6294 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3328,(R Z7229 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z512,(R (R Z4788 u8 8) u20 20),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),Z6432,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,(R (R Z7434 u16 16) u80 80),Z3637,Z3637⟩⟩,⟨⟨(R Z718 u80 80),(R Z4941 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1734 u42 42),(R Z5757 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2673,Z6592,Z2673,Z2673⟩,⟨Z3882,(R (R Z7642 u64 64) u88 88),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u8 8),(R Z7682 u88 88),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4982 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5976,Z1818,Z1818⟩,⟨Z2750,Z6690,Z2750,Z2750⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z4227 u42 42) u106 106),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1120,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1120,Z1120⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z6142,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u91 Z3045 91),(R (R Z6939 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z340,(R (R (R Z4594 u42 42) u102 102) u106 106),Z340,Z340⟩,⟨Z1359,(R (R Z5331 u20 20) u102 102),Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3427,(R (R Z7301 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4829 u8 8) u102 102),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5532,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2531 49),(R Z6482 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3735,(R (R Z7457 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,Z4067,(R Z7717 u64 64),Z35⟩,⟨Z930,(R (R Z5036 u42 42) u106 106),Z930,Z930⟩,⟨Z1834,Z6014,Z1834,Z1834⟩,⟨Z2817,(R (R Z6779 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z187,Z4316,Z187,Z187⟩,⟨Z1154,(R Z5203 u20 20),Z1154,Z1154⟩,⟨Z2211,Z6192,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7028,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4737 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1410 91),(R (R (R Z5375 u20 20) u42 42) u106 106),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2383 45),Z6364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R (R Z7402 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z595,(R (R Z4872 u8 8) u102 102),Z595,Z595⟩,⟨(R u93 Z1581 93),Z5577,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z6528,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3799,(R (R Z7481 u16 16) u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4126 u20 20),Z7749,(R u65 Z67 65)⟩,⟨Z1017,(R Z5075 u20 20),Z1017,Z1017⟩,⟨(R Z1866 u104 104),Z6050,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u40 Z2856 40),(R Z6825 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z247,Z4382,Z247,Z247⟩,⟨Z1210,Z5236,Z1210,Z1210⟩,⟨Z2240,Z6254,Z2240,Z2240⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z488,(R (R Z4768 u8 8) u20 20),Z488,Z488⟩,⟨Z1453,Z5425,Z1453,Z1453⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6402 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3566,(R (R Z7421 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4922,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5639,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),Z6564,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3861,Z7552,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,Z7818,(R u65 Z115 65)⟩,⟨Z1042,Z5105,Z1042,Z1042⟩,⟨(R u103 Z2016 103),Z6086,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),Z6863,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4526 u42 42) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1322,Z5273,Z1322,Z1322⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3339,Z7245,Z3339,Z3339⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4793 u8 8) u20 20),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1493 93),(R (R Z5466 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z6442,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R (R Z7439 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z724,(R Z4947 u20 20),Z724,Z724⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5796 u42 42) u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2678 u124 124),(R Z6600 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3886,(R Z7648 u88 88),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u8 8),Z7688,(R u65 Z22 65)⟩,⟨(R Z905 u20 20),(R Z5003 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1822,(R Z5984 u88 88),Z1822,Z1822⟩,⟨Z2764,Z6704,Z2764,Z2764⟩⟩,⟨⟨Z174,(R Z4254 u20 20),Z174,Z174⟩,⟨Z1138,(R (R Z5172 u42 42) u106 106),Z1138,Z1138⟩,⟨(R Z2107 u42 42),Z6156,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3056 60),(R (R Z6943 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4608 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1393 91),(R Z5341 u20 20),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2326 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z568,(R Z4849 u8 8),Z568,Z568⟩,⟨(R u93 Z1529 93),Z5537,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3756,(R (R Z7468 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,Z7723,(R u1 Z39 1)⟩,⟨Z936,(R Z5057 u20 20),Z936,Z936⟩,⟨Z1838,Z6022,Z1838,Z1838⟩,⟨(R u103 Z2829 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z191,Z4331,Z191,Z191⟩,⟨Z1186,Z5211,Z1186,Z1186⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4742 u8 8) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,(R (R (R (R Z5383 u20 20) u42 42) u102 102) u106 106),Z1425,Z1425⟩,⟨(R u45 Z2395 45),Z6376,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R (R Z7408 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z605,(R Z4890 u8 8),Z605,Z605⟩,⟨(R u93 Z1593 93),Z5602,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z6536,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3816,(R (R Z7486 u16 16) u80 80),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,Z7754,(R u65 Z71 65)⟩,⟨Z1024,(R (R (R Z5081 u20 20) u42 42) u106 106),Z1024,Z1024⟩,⟨Z1871,Z6058,Z1871,Z1871⟩,⟨Z2868,Z6839,Z2868,Z2868⟩⟩,⟨⟨Z267,Z4402,Z267,Z267⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨Z2249,Z6270,Z2249,Z2249⟩,⟨Z3317,(R (R Z7196 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z499,(R Z4773 u8 8),Z499,Z499⟩,⟨(R u29 Z1471 29),Z5433,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),Z6412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z671,(R Z4928 u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5718 u42 42) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2645 60),Z6576,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3874,Z7585,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,Z7824,(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z5120 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6094,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6869,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z300,Z4538,Z300,Z300⟩,⟨Z1335,(R (R Z5293 u42 42) u106 106),Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,Z7262,Z3357,Z3357⟩⟩,⟨⟨Z543,(R Z4802 u8 8),Z543,Z543⟩,⟨(R u93 Z1497 93),(R Z5475 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z6452 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3668,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3668,Z3668⟩⟩,⟨⟨Z750,Z4956,Z750,Z750⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5807 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2693 49),Z6640,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨(R Z3979 u8 8),(R Z7655 u88 88),(R Z3979 u8 8),(R Z3979 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,Z7694,(R u65 Z26 65)⟩,⟨Z920,Z5008,Z920,Z920⟩,⟨Z1826,Z5992,Z1826,Z1826⟩,⟨(R Z2783 u102 102),Z6721,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z178,(R Z4262 u20 20),Z178,Z178⟩,⟨(R Z1142 u88 88),(R Z5193 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2133 u106 106),Z6170,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3066 60),Z6956,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z380,(R (R Z4655 u42 42) u106 106),Z380,Z380⟩,⟨(R u91 Z1400 91),(R Z5346 u20 20),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3462,(R Z7340 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z575,(R Z4855 u8 8),Z575,Z575⟩,⟨Z1553,Z5547,Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6500,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3762,(R (R Z7472 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4096 u42 42) u106 106),(R Z7731 u64 64),(R u1 Z43 1)⟩,⟨(R (R Z960 u20 20) u27 27),Z5062,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨Z2841,(R (R Z6789 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4341 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5216,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2225,Z6224,Z2225,Z2225⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4752 u8 8) u20 20),Z455,Z455⟩,⟨(R u91 Z1440 91),(R (R (R Z5397 u20 20) u42 42) u106 106),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2412 109),Z6384,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,(R (R Z7412 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z612 u80 80),Z4907,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5613,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6548,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3824,(R Z7500 u64 64),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4147,Z7760,(R u1 Z91 1)⟩,⟨Z1031,Z5089,Z1031,Z1031⟩,⟨Z1934,Z6066,Z1934,Z1934⟩,⟨(R (R Z2889 u88 88) u104 104),Z6845,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z276,Z4430,Z276,Z276⟩,⟨(R u93 Z1287 93),(R (R Z5261 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2259 60),Z6284,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3321,(R (R Z7200 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z508 u106 106),(R Z4780 u8 8),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2506 113),Z6424,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z695 u16 16),Z4933,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5734 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z6584,Z2664,Z2664⟩,⟨Z3878,Z7618,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4203,(R Z7836 u64 64),(R u65 Z129 65)⟩,⟨Z1091,(R Z5139 u102 102),Z1091,Z1091⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6110 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6874,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z328,(R Z4556 u102 102),Z328,Z328⟩,⟨Z1348,(R Z5313 u20 20),Z1348,Z1348⟩,⟨(R u109 Z2314 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3375,Z7283,Z3375,Z3375⟩⟩,⟨⟨Z547,(R Z4809 u8 8),Z547,Z547⟩,⟨(R u29 Z1501 29),(R (R Z5489 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z6460 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3691,(R (R Z7448 u16 16) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R Z774 u80 80),Z4962,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1788 u39 39),Z5954,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2731,(R Z6650 u64 64),Z2731,Z2731⟩,⟨(R Z3990 u8 8),(R Z7668 u88 88),(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4000 u8 8),(R (R Z7677 u64 64) u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4975,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1808 103),(R (R Z5970 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u62 Z2745 62),Z6674,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z163 u8 8),Z4216,(R Z7852 u64 64),(R Z163 u8 8)⟩,⟨Z1111,(R Z5148 u102 102),Z1111,Z1111⟩,⟨(R u40 Z2047 40),Z6130,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z334,Z4573,Z334,Z334⟩,⟨Z1356,(R Z5322 u20 20),Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3418,(R (R Z7297 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u91 Z555 91),(R Z4820 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1506 29),Z5511,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),(R Z6474 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3719,(R (R Z7454 u16 16) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,Z7713,(R u65 Z31 65)⟩,⟨Z925,(R Z5023 u102 102),Z925,Z925⟩,⟨(R u40 Z1831 40),Z6008,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2796 63),(R (R Z6764 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z184,(R Z4293 u20 20),Z184,Z184⟩,⟨Z1148,(R (R Z5199 u20 20) u102 102),Z1148,Z1148⟩,⟨Z2205,Z6182,Z2205,Z2205⟩,⟨(R (R u60 Z3075 60) u64 64),Z6989,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4734 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1407 91),(R Z5368 u20 20),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2359 109),Z6358,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,Z7388,Z3489,Z3489⟩⟩,⟨⟨(R Z588 u16 16),(R Z4864 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5567 u42 42) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2575,Z6520,Z2575,Z2575⟩,⟨Z3793,(R (R Z7477 u16 16) u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4108,Z7739,(R u65 Z64 65)⟩,⟨(R u91 Z979 91),Z5068,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1860,(R (R Z6044 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u40 Z2850 40),(R Z6819 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u65 Z232 65),Z4354,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R (R Z5228 u42 42) u106 106),Z1200,Z1200⟩,⟨Z2237,Z6242,Z2237,Z2237⟩,⟨Z3310,(R (R Z7173 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z476,(R Z4758 u8 8),Z476,Z476⟩,⟨(R u91 Z1447 91),Z5418,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6394,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3553,(R (R Z7418 u16 16) u80 80),Z3553,Z3553⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4914 u42 42) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5632 u42 42) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6558,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3858,Z7519,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4162 u42 42) u106 106),Z7784,(R u1 Z102 1)⟩,⟨Z1039,Z5096,Z1039,Z1039⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨(R u49 Z2902 49),Z6851,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z290,Z4450,Z290,Z290⟩,⟨Z1310,(R (R Z5270 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2275,(R (R Z6296 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3333,(R Z7232 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z513,(R (R Z4789 u8 8) u20 20),Z513,Z513⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R (R Z7435 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R Z719 u80 80),(R Z4942 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1735,(R (R Z5768 u42 42) u106 106),Z1735,Z1735⟩,⟨(R Z2675 u124 124),Z6594,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3883,(R Z7645 u88 88),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4014 u8 8) u102 102),(R Z7683 u88 88),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4984 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z1819 40),Z5978,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 Z2751 62),Z6692,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z4228 u42 42) u106 106),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1127,(R Z5159 u102 102),Z1127,Z1127⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),Z6146,(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6940 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4595 u42 42) u102 102) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u91 Z1388 91),(R (R (R Z5333 u20 20) u42 42) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2323 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R (R Z7302 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z560,(R (R (R Z4831 u8 8) u42 42) u106 106),Z560,Z560⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5533 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2532 49),(R Z6484 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3737,(R (R Z7458 u16 16) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4069,Z7720,(R u1 Z36 1)⟩,⟨Z932,(R (R Z5037 u42 42) u106 106),Z932,Z932⟩,⟨(R u40 Z1835 40),Z6016,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u103 Z2819 103),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z188,Z4318,Z188,Z188⟩,⟨Z1155,(R Z5204 u20 20),Z1155,Z1155⟩,⟨Z2212,Z6194,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7069 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4738 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1411 91),(R Z5376 u20 20),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6366,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,(R (R Z7404 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z599,(R (R (R Z4883 u8 8) u42 42) u106 106),Z599,Z599⟩,⟨(R u93 Z1582 93),Z5598,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R Z6530 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3800,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,Z7750,(R u65 Z68 65)⟩,⟨Z1018,(R Z5077 u20 20),Z1018,Z1018⟩,⟨(R Z1867 u104 104),Z6052,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u40 Z2859 40),(R Z6826 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z256,Z4384,Z256,Z256⟩,⟨Z1216,Z5237,Z1216,Z1216⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7191 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z491,(R Z4769 u8 8),Z491,Z491⟩,⟨Z1456,Z5426,Z1456,Z1456⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6404 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3589,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4923,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5708 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6566 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3866,Z7553,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4174,Z7820,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z5108 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2019 103),Z6088,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),Z6864,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4527 u42 42) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1323,(R (R (R Z5278 u42 42) u102 102) u106 106),Z1323,Z1323⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3351,Z7250,Z3351,Z3351⟩⟩,⟨⟨Z539,(R (R Z4795 u8 8) u20 20),Z539,Z539⟩,⟨(R u93 Z1494 93),Z5468,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z6444,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R (R Z7440 u16 16) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R Z746 u16 16),Z4952,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5797 u42 42) u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2679 u124 124),Z6630,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨(R Z3974 u8 8),(R Z7649 u88 88),(R Z3974 u8 8),(R Z3974 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u8 8),Z7690,(R u65 Z23 65)⟩,⟨(R Z906 u20 20),(R (R Z5005 u42 42) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z1823 40),Z5986,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2773,(R Z6706 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z175,(R Z4256 u20 20),Z175,Z175⟩,⟨Z1139,(R (R Z5173 u42 42) u106 106),Z1139,Z1139⟩,⟨(R u109 Z2121 109),Z6158,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3060 60),(R (R Z6944 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4650 u42 42) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1394 91),(R Z5342 u20 20),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2328 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,Z7323,Z3456,Z3456⟩⟩,⟨⟨Z569,(R (R Z4850 u8 8) u102 102),Z569,Z569⟩,⟨(R u93 Z1531 93),(R Z5542 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6494,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3758,(R (R Z7469 u16 16) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,Z7724,(R u1 Z40 1)⟩,⟨(R (R Z957 u20 20) u27 27),Z5058,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1846,Z6024,Z1846,Z1846⟩,⟨(R u103 Z2832 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z192,Z4332,Z192,Z192⟩,⟨Z1187,Z5212,Z1187,Z1187⟩,⟨Z2220,Z6210,Z2220,Z2220⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7076 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4744 u8 8) u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),(R (R Z5384 u20 20) u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6378,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,(R (R Z7409 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z606,Z4904,Z606,Z606⟩,⟨Z1606,(R Z5608 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z6542,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3818,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z88,Z4138,Z7756,Z88⟩,⟨Z1025,(R Z5082 u20 20),Z1025,Z1025⟩,⟨(R Z1894 u39 39),Z6060,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2871,Z6841,Z2871,Z2871⟩⟩,⟨⟨(R Z268 u8 8),Z4406,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1278 u27 27),Z5243,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u60 Z2250 60),Z6276,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3318,(R (R Z7197 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z502,(R Z4774 u8 8),Z502,Z502⟩,⟨(R u29 Z1475 29),(R Z5434 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2491 49),Z6414,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3615,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4930 u42 42) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2651 u20 20),Z6578,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3875,(R Z7587 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4196,Z7830,(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6096,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6871,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z314,Z4539,Z314,Z314⟩,⟨Z1342,(R (R Z5294 u42 42) u106 106),Z1342,Z1342⟩,⟨(R u45 Z2298 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7272,Z3359,Z3359⟩⟩,⟨⟨(R u91 Z544 91),(R Z4803 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1498 93),(R Z5476 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),(R Z6454 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3675,(R (R Z7444 u16 16) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R Z771 u80 80),(R Z4957 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,(R (R Z5838 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z6644,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z3980 u8 8),(R Z7656 u88 88),(R Z3980 u8 8),(R Z3980 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R Z7696 u64 64),(R u65 Z27 65)⟩,⟨Z921,(R Z5012 u102 102),Z921,Z921⟩,⟨Z1827,Z5996,Z1827,Z1827⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z6749 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z179,(R Z4263 u20 20),Z179,Z179⟩,⟨(R Z1143 u88 88),(R Z5194 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,(R (R Z6173 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R Z6975 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4656 u42 42) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1401 91),(R Z5347 u20 20),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2333 45),Z6350,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3463,(R (R Z7342 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z579,(R (R Z4859 u8 8) u102 102),Z579,Z579⟩,⟨(R u29 Z1555 29),(R (R (R Z5552 u42 42) u102 102) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z6506,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3763,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4099,(R Z7732 u64 64),(R u1 Z44 1)⟩,⟨(R u91 Z967 91),Z5063,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1853,Z6034,Z1853,Z1853⟩,⟨(R u40 Z2843 40),(R (R Z6790 u16 16) u80 80),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4342 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1196 u88 88),Z5217,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2229,(R Z6230 u64 64),Z2229,Z2229⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,(R Z4753 u8 8),Z459,Z459⟩,⟨(R u91 Z1441 91),(R (R (R Z5398 u20 20) u42 42) u106 106),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6386,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3531,(R (R Z7413 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z613 u80 80),Z4908,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z5618 u42 42) u102 102) u106 106),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3825,(R Z7505 u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4150,Z7776,(R u1 Z92 1)⟩,⟨Z1035,Z5091,Z1035,Z1035⟩,⟨(R u40 Z1935 40),Z6068,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6846,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z281,(R (R Z4441 u42 42) u106 106),Z281,Z281⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5262,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2260,Z6286,Z2260,Z2260⟩,⟨Z3323,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4784 u8 8) u20 20),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1486 93),Z5439,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3632,Z3632⟩⟩,⟨⟨Z696,(R Z4937 u20 20),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2666,Z6586,Z2666,Z2666⟩,⟨Z3879,(R Z7633 u88 88),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4210,Z7840,(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5141 u42 42) u106 106),Z1095,Z1095⟩,⟨(R u103 Z2029 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6877 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z329,(R (R Z4561 u42 42) u106 106),Z329,Z329⟩,⟨Z1349,(R Z5314 u20 20),Z1349,Z1349⟩,⟨(R u109 Z2315 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3382,Z7284,Z3382,Z3382⟩⟩,⟨⟨(R u91 Z548 91),(R Z4813 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1502 29),(R (R Z5490 u42 42) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z6466 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3694,(R (R Z7449 u16 16) u80 80),Z3694,Z3694⟩⟩,⟨⟨Z776,Z4966,Z776,Z776⟩,⟨Z1789,Z5956,Z1789,Z1789⟩,⟨Z2734,Z6654,Z2734,Z2734⟩,⟨(R Z3992 u8 8),(R (R Z7672 u64 64) u88 88),(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4006 u8 8),(R Z7679 u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1809 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 Z2748 62),Z6676,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4220 u102 102),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1114,(R (R Z5150 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u40 (R Z2051 u39 39) 40),Z6132,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R u63 Z3016 63),(R (R Z6936 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u103 Z335 103),Z4574,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1357,(R Z5323 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2320 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3422,(R (R Z7298 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z556,(R Z4827 u8 8),Z556,Z556⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5512 u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2529 49),(R Z6476 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3722,(R (R Z7455 u16 16) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4065,Z7715,(R u65 Z32 65)⟩,⟨Z926,(R Z5024 u102 102),Z926,Z926⟩,⟨Z1832,Z6010,Z1832,Z1832⟩,⟨(R Z2810 u39 39),Z6766,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z185,(R Z4298 u20 20),Z185,Z185⟩,⟨Z1149,(R (R (R Z5201 u20 20) u42 42) u106 106),Z1149,Z1149⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨(R (R u60 Z3077 60) u64 64),Z6994,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4735 u8 8) u20 20),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1408 91),(R Z5369 u20 20),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),Z6360,(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3491,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z4869 u8 8) u42 42) u102 102) u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5568 u42 42) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2576 49),Z6522,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3794,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R Z7740 u64 64),(R u65 Z65 65)⟩,⟨(R u91 Z980 91),Z5069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1864,Z6046,Z1864,Z1864⟩,⟨(R u40 Z2852 40),(R Z6822 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4370,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,Z5230,Z1203,Z1203⟩,⟨Z2238,(R Z6246 u88 88),Z2238,Z2238⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7188 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4761 u8 8) u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1450,Z5420,Z1450,Z1450⟩,⟨Z2467,Z6396,Z2467,Z2467⟩,⟨Z3560,(R (R Z7419 u16 16) u80 80),Z3560,Z3560⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4916,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1654 u88 88),(R (R Z5633 u42 42) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3859,Z7528,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4163 u42 42) u106 106),(R Z7786 u64 64),(R u1 Z103 1)⟩,⟨(R Z1040 u88 88),Z5098,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1949,Z6082,Z1949,Z1949⟩,⟨(R u113 Z2921 113),Z6853,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z294,Z4454,Z294,Z294⟩,⟨Z1316,Z5271,Z1316,Z1316⟩,⟨Z2277,(R (R Z6298 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3335,(R Z7233 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z517,(R (R (R Z4790 u8 8) u20 20) u102 102),Z517,Z517⟩,⟨(R u93 Z1491 93),Z5460,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R (R Z7437 u16 16) u80 80),Z3641,Z3641⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4943 u20 20) u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1736 u42 42),(R (R Z5769 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2676 u124 124),Z6596,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3884,(R Z7646 u88 88),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4016 u8 8) u102 102),(R (R Z7686 u64 64) u88 88),(R u65 Z20 65)⟩,⟨Z883,Z4985,Z883,Z883⟩,⟨Z1820,Z5980,Z1820,Z1820⟩,⟨(R u62 Z2754 62),Z6694,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z172,Z4231,Z172,Z172⟩,⟨Z1128,(R Z5160 u102 102),Z1128,Z1128⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z6148,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u60 Z3054 60),(R (R Z6941 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4596 u42 42) u102 102) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u91 Z1389 91),(R Z5334 u20 20),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2324 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R (R Z7303 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z565,(R Z4833 u8 8),Z565,Z565⟩,⟨(R u93 Z1527 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z6488 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3739,(R (R Z7459 u16 16) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4070,Z7721,(R u1 Z37 1)⟩,⟨Z933,(R (R Z5038 u42 42) u106 106),Z933,Z933⟩,⟨(R u40 Z1836 40),Z6018,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2820,(R (R Z6782 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z189,Z4326,Z189,Z189⟩,⟨Z1158,Z5208,Z1158,Z1158⟩,⟨Z2215,Z6196,Z2215,Z2215⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4740 u8 8),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1412 91),(R Z5377 u20 20),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2386 45),Z6368,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R (R Z7405 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z600,(R (R (R Z4884 u8 8) u42 42) u106 106),Z600,Z600⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5599 u102 102),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2586 49),(R Z6532 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3811,(R (R Z7484 u16 16) u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,Z7751,(R u65 Z69 65)⟩,⟨Z1019,(R Z5078 u20 20),Z1019,Z1019⟩,⟨(R Z1869 u104 104),(R Z6054 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2862 u64 64),(R (R Z6828 u64 64) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z265,(R Z4386 u102 102),Z265,Z265⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5238 u102 102),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2242,Z6258,Z2242,Z2242⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7193 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z496,(R Z4770 u8 8),Z496,Z496⟩,⟨(R Z1465 u124 124),Z5427,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6408,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3591,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4924,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5710 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6568 u64 64),Z2628,Z2628⟩,⟨Z3868,(R Z7565 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4175,Z7821,(R u65 Z117 65)⟩,⟨Z1065,Z5109,Z1065,Z1065⟩,⟨(R u103 Z2021 103),Z6090,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2942,Z6866,Z2942,Z2942⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4528 u42 42) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1327,(R Z5280 u102 102),Z1327,Z1327⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6306 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3352,Z7254,Z3352,Z3352⟩⟩,⟨⟨(R u91 Z541 91),(R Z4799 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1495 93),Z5469,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2516 113),(R Z6446 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,(R (R Z7441 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z747 u16 16),Z4953,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1761 u102 102),(R (R (R Z5798 u42 42) u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2680 u124 124),Z6636,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨(R Z3976 u8 8),(R (R Z7651 u64 64) u88 88),(R Z3976 u8 8),(R Z3976 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4036 u8 8),Z7692,(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z5006,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u40 Z1824 40),Z5988,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6708 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z176,(R Z4258 u20 20),Z176,Z176⟩,⟨Z1140,(R (R Z5174 u42 42) u106 106),Z1140,Z1140⟩,⟨(R u109 Z2122 109),Z6160,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3061 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4651 u42 42) u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1395 91),(R (R Z5343 u20 20) u102 102),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2329,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2329,Z2329⟩,⟨Z3458,(R Z7334 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z573,(R (R (R Z4852 u8 8) u42 42) u106 106),Z573,Z573⟩,⟨(R u93 Z1532 93),(R (R Z5544 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6496,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3759,(R (R Z7470 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4094 u42 42) u106 106),(R Z7729 u64 64),(R u1 Z41 1)⟩,⟨(R (R Z958 u20 20) u27 27),Z5059,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1847,(R Z6026 u64 64),Z1847,Z1847⟩,⟨(R Z2835 u127 127),(R (R Z6787 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z193,(R Z4334 u102 102),Z193,Z193⟩,⟨Z1192,(R Z5213 u102 102),Z1192,Z1192⟩,⟨Z2223,Z6216,Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7077 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4747 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),(R (R Z5385 u20 20) u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2409 109),Z6380,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z607,(R Z4905 u20 20),Z607,Z607⟩,⟨(R Z1628 u64 64),(R (R Z5610 u42 42) u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2590 49),Z6544,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3821,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4139,Z7757,(R u1 Z89 1)⟩,⟨Z1029,(R Z5083 u20 20),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6062,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2877,Z6842,Z2877,Z2877⟩⟩,⟨⟨(R Z270 u8 8),Z4408,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5258,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2251,Z6278,Z2251,Z2251⟩,⟨Z3319,(R (R Z7198 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z506,(R (R Z4775 u8 8) u102 102),Z506,Z506⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5436 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2495 49),Z6416,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R Z693 u16 16),Z4931,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5732 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,⟨Z3876,Z7590,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4200,Z7833,(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6098 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6872,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z317,(R Z4553 u102 102),Z317,Z317⟩,⟨Z1344,Z5298,Z1344,Z1344⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6312 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨Z545,(R (R Z4804 u8 8) u102 102),Z545,Z545⟩,⟨(R u93 Z1499 93),(R Z5477 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),(R Z6456 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3689,(R (R Z7446 u16 16) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4959 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1786 u39 39),(R (R Z5839 u42 42) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2713 113),Z6646,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R Z3984 u8 8),(R Z7657 u88 88),(R Z3984 u8 8),(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,Z7698,(R u65 Z28 65)⟩,⟨Z922,(R (R Z5014 u42 42) u106 106),Z922,Z922⟩,⟨Z1828,Z6002,Z1828,Z1828⟩,⟨(R (R Z2785 u102 102) u126 126),Z6750,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z180,(R (R Z4280 u20 20) u102 102),Z180,Z180⟩,⟨(R Z1144 u88 88),(R Z5195 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2197,(R (R Z6174 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3068 60),(R Z6979 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4659 u42 42) u106 106),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1403 91),(R (R Z5364 u20 20) u102 102),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6352,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3465,Z7343,Z3465,Z3465⟩⟩,⟨⟨Z580,(R (R (R Z4861 u8 8) u42 42) u106 106),Z580,Z580⟩,⟨(R u29 Z1556 29),(R Z5554 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z6508,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3764,(R (R Z7474 u16 16) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,Z7734,(R u1 Z45 1)⟩,⟨Z968,(R Z5064 u102 102),Z968,Z968⟩,⟨Z1854,Z6036,Z1854,Z1854⟩,⟨Z2844,(R (R Z6791 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z221 65),Z4345,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5222,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2232,(R (R Z6234 u16 16) u80 80),Z2232,Z2232⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7125,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z460,(R Z4754 u8 8),Z460,Z460⟩,⟨(R u91 Z1442 91),(R (R (R Z5399 u20 20) u42 42) u106 106),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2421 109),Z6388,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3545,(R (R Z7414 u16 16) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z614 u80 80),Z4910,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5619 u102 102),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z6552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3829,(R Z7509 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4152,Z7779,(R u1 Z99 1)⟩,⟨(R Z1036 u88 88),Z5092,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1936 40),Z6074,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6847 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z284,(R (R Z4442 u42 42) u106 106),Z284,Z284⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5263,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u60 Z2261 60),(R Z6290 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4785 u8 8) u20 20),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1487 93),(R Z5455 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3633,Z3633⟩⟩,⟨⟨Z714,(R Z4938 u20 20),Z714,Z714⟩,⟨Z1712,(R (R (R Z5754 u42 42) u102 102) u106 106),Z1712,Z1712⟩,⟨Z2667,Z6588,Z2667,Z2667⟩,⟨Z3880,(R Z7638 u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z139,Z4211,(R Z7841 u64 64),Z139⟩,⟨Z1105,Z5142,Z1105,Z1105⟩,⟨(R u40 Z2041 40),Z6114,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z6902 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4563 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1353,(R Z5316 u20 20),Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3384,(R Z7291 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z550 91),(R Z4815 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1503 29),Z5494,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R Z6468 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3701,(R (R Z7450 u16 16) u80 80),Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4968,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1796 103),Z5962,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u62 Z2736 62),Z6656,(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨(R Z3994 u8 8),(R Z7673 u88 88),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4007 u8 8),(R (R Z7681 u64 64) u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4981,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨(R u62 Z2749 62),Z6680,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4226 u42 42) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1119,Z5152,Z1119,Z1119⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6134,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u91 Z3041 91),(R (R Z6937 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u103 Z336 103),Z4576,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,(R Z5330 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3424,(R (R Z7300 u16 16) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u91 Z557 91),(R Z4828 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1508 29),(R (R Z5514 u42 42) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),(R Z6480 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3733,(R (R Z7456 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4066,Z7716,(R u65 Z34 65)⟩,⟨Z927,(R Z5025 u102 102),Z927,Z927⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨(R u103 Z2816 103),Z6770,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z186,Z4314,Z186,Z186⟩,⟨Z1152,(R Z5202 u20 20),Z1152,Z1152⟩,⟨Z2210,Z6190,Z2210,Z2210⟩,⟨(R (R u60 Z3078 60) u64 64),Z7017,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z406,(R Z4736 u8 8),Z406,Z406⟩,⟨(R u91 Z1409 91),(R (R Z5373 u20 20) u102 102),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨Z3493,(R (R Z7401 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z593,(R (R Z4870 u8 8) u102 102),Z593,Z593⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5572,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2577 49),Z6524,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3795,(R (R Z7480 u16 16) u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4124,Z7748,(R u65 Z66 65)⟩,⟨Z985,(R Z5074 u20 20),Z985,Z985⟩,⟨(R Z1865 u104 104),Z6048,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2853,(R Z6824 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z244,Z4378,Z244,Z244⟩,⟨Z1205,Z5231,Z1205,Z1205⟩,⟨Z2239,(R Z6248 u88 88),Z2239,Z2239⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7189 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z486,(R Z4764 u8 8),Z486,Z486⟩,⟨Z1451,Z5421,Z1451,Z1451⟩,⟨Z2473,(R Z6398 u64 64),Z2473,Z2473⟩,⟨Z3561,(R (R Z7420 u16 16) u80 80),Z3561,Z3561⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4921 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5634 u42 42) u106 106),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z6562,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3860,Z7547,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4164 u42 42) u106 106),Z7788,(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),Z5104,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2015 103),Z6084,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2927 113),Z6854,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4516,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1321,Z5272,Z1321,Z1321⟩,⟨Z2286,(R (R Z6300 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3337,Z7243,Z3337,Z3337⟩⟩,⟨⟨Z519,(R (R (R (R Z4792 u8 8) u20 20) u42 42) u106 106),Z519,Z519⟩,⟨(R u93 Z1492 93),(R Z5464 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R (R Z7438 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z721 u80 80),(R Z4946 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1737 u42 42),(R (R Z5770 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2677,(R Z6598 u64 64),Z2677,Z2677⟩,⟨Z3885,(R Z7647 u88 88),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4023 u8 8) u42 42) u106 106),(R (R Z7687 u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z5002,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1821,(R Z5982 u88 88),Z1821,Z1821⟩,⟨Z2757,Z6696,Z2757,Z2757⟩⟩,⟨⟨Z173,Z4232,Z173,Z173⟩,⟨Z1131,(R Z5161 u102 102),Z1131,Z1131⟩,⟨(R u40 (R Z2056 u8 8) 40),Z6154,(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R u60 Z3055 60),(R (R Z6942 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z343,(R Z4603 u102 102),Z343,Z343⟩,⟨(R u91 Z1391 91),(R Z5335 u20 20),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2325 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R (R Z7305 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z567,(R Z4834 u8 8),Z567,Z567⟩,⟨(R u93 Z1528 93),Z5536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3741,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4077,(R Z7722 u64 64),(R u1 Z38 1)⟩,⟨Z934,Z5047,Z934,Z934⟩,⟨(R u40 Z1837 40),Z6020,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u103 Z2823 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z190,Z4330,Z190,Z190⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨Z2217,Z6198,Z2217,Z2217⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4741 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5378 u20 20),Z1413,Z1413⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6374,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3500,(R (R Z7406 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z601,(R (R (R Z4885 u8 8) u42 42) u106 106),Z601,Z601⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5601 u42 42) u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2587 49),Z6534,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3813,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4135,(R Z7753 u64 64),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5079 u20 20) u102 102),Z1023,Z1023⟩,⟨(R Z1870 u104 104),(R Z6056 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2867,Z6836,Z2867,Z2867⟩⟩,⟨⟨Z266,(R Z4388 u102 102),Z266,Z266⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5240 u42 42) u106 106),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u60 Z2248 60),Z6266,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7195 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z497,(R Z4771 u8 8),Z497,Z497⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6410,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3613,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4926,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2633 60),Z6574,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3873,Z7578,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4176,(R Z7822 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),Z6092,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2946,(R Z6868 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z299 u102 102),Z4531,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1329,(R (R Z5292 u42 42) u106 106),Z1329,Z1329⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6308 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3353,Z7255,Z3353,Z3353⟩⟩,⟨⟨Z542,(R Z4800 u8 8),Z542,Z542⟩,⟨(R u93 Z1496 93),(R (R (R Z5474 u42 42) u102 102) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2517 113),(R Z6448 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R (R Z7442 u16 16) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R Z748 u16 16),Z4955,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1762 u106 106),(R Z5802 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2682 49),Z6638,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R Z3978 u8 8),(R Z7654 u88 88),(R Z3978 u8 8),(R Z3978 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,Z7693,(R u65 Z25 65)⟩,⟨Z908,Z5007,Z908,Z908⟩,⟨(R u40 Z1825 40),Z5990,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2782 u126 126),(R Z6710 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z177,(R Z4261 u20 20),Z177,Z177⟩,⟨Z1141,Z5179,Z1141,Z1141⟩,⟨(R u109 Z2128 109),Z6162,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3062 60),Z6952,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z347,(R (R Z4652 u42 42) u106 106),Z347,Z347⟩,⟨(R u91 Z1396 91),(R (R (R Z5345 u20 20) u42 42) u106 106),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2331 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3460,(R Z7338 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z574,(R Z4854 u8 8),Z574,Z574⟩,⟨(R u93 Z1534 93),Z5546,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),Z6498,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3760,(R (R Z7471 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4095 u42 42) u106 106),Z7730,(R u1 Z42 1)⟩,⟨(R Z959 u20 20),Z5060,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1848,(R Z6028 u64 64),Z1848,Z1848⟩,⟨Z2840,(R (R Z6788 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z194,(R Z4336 u102 102),Z194,Z194⟩,⟨Z1193,(R (R Z5215 u42 42) u106 106),Z1193,Z1193⟩,⟨Z2224,Z6218,Z2224,Z2224⟩,⟨(R u63 Z3229 63),(R (R Z7078 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4751 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1432 60),(R (R Z5386 u20 20) u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6382,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3521,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z611,Z4906,Z611,Z611⟩,⟨(R (R Z1629 u16 16) u64 64),Z5612,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6546,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3823,Z7497,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R Z7758 u64 64),(R u1 Z90 1)⟩,⟨Z1030,(R Z5084 u20 20),Z1030,Z1030⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6064,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2888 u88 88),Z6843,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z275,Z4426,Z275,Z275⟩,⟨(R u93 Z1286 93),(R Z5259 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2252 60),Z6282,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3320,(R (R Z7199 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4777 u8 8) u42 42) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2505 49),Z6422,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z694 u16 16),Z4932,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5733 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2661,Z6582,Z2661,Z2661⟩,⟨Z3877,Z7601,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,Z7834,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z5138,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6106,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6873 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4554 u102 102),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1347,Z5299,Z1347,Z1347⟩,⟨(R u109 Z2313 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3373,(R Z7282 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4806 u8 8) u42 42) u106 106),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,(R (R Z5488 u42 42) u106 106),Z1500,Z1500⟩,⟨Z2522,(R Z6458 u88 88),Z2522,Z2522⟩,⟨Z3690,(R (R Z7447 u16 16) u80 80),Z3690,Z3690⟩⟩,⟨⟨(R Z773 u80 80),Z4960,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1787 u39 39),(R (R Z5843 u42 42) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2714 113),Z6648,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R (R Z3986 u8 8) u20 20),(R (R Z7659 u64 64) u88 88),(R (R Z3986 u8 8) u20 20),(R (R Z3986 u8 8) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4058 u20 20),Z7702,(R u65 Z29 65)⟩,⟨Z923,Z5017,Z923,Z923⟩,⟨(R u40 Z1829 40),Z6004,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6752 u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z181,(R (R (R Z4286 u20 20) u42 42) u106 106),Z181,Z181⟩,⟨(R Z1145 u88 88),(R Z5197 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨(R u60 Z3072 60),Z6982,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4680,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1404 91),(R (R (R Z5366 u20 20) u42 42) u106 106),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2338 45),(R Z6354 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,Z7383,Z3467,Z3467⟩⟩,⟨⟨Z581,(R Z4862 u8 8),Z581,Z581⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5555 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2558 113),Z6516,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3769,(R (R Z7475 u16 16) u80 80),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,Z7736,(R u65 Z62 65)⟩,⟨Z969,(R (R Z5066 u42 42) u106 106),Z969,Z969⟩,⟨Z1858,Z6038,Z1858,Z1858⟩,⟨(R u40 Z2846 40),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z226 65),Z4346,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z5224,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,(R (R Z6236 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7127 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z465,(R Z4755 u8 8),Z465,Z465⟩,⟨(R u91 Z1444 91),(R Z5403 u20 20),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6390,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3546,(R (R Z7416 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z615,Z4911,Z615,Z615⟩,⟨Z1639,(R Z5620 u102 102),Z1639,Z1639⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3830,(R (R Z7511 u64 64) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4154 u102 102),(R Z7781 u64 64),(R u1 Z100 1)⟩,⟨(R Z1037 u88 88),(R Z5093 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1937 40),Z6076,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6849,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z285,(R (R Z4443 u42 42) u106 106),Z285,Z285⟩,⟨(R u93 Z1299 93),Z5264,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2262 60),(R (R Z6293 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3326,(R Z7228 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4786 u8 8) u20 20),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1488 93),(R (R Z5457 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z715,(R Z4939 u20 20),Z715,Z715⟩,⟨(R Z1733 u42 42),(R Z5756 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2670,Z6590,Z2670,Z2670⟩,⟨Z3881,(R Z7640 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,Z4212,(R Z7842 u64 64),Z141⟩,⟨Z1107,Z5143,Z1107,Z1107⟩,⟨(R u40 Z2042 40),Z6118,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2999,(R (R Z6917 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z332,(R (R Z4564 u42 42) u106 106),Z332,Z332⟩,⟨Z1354,(R Z5317 u20 20),Z1354,Z1354⟩,⟨(R u109 Z2317 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z551,(R Z4816 u8 8),Z551,Z551⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5499,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2526 49),(R Z6470 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3706,(R (R Z7451 u16 16) u80 80),Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4970 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1797 103),Z5966,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u62 Z2742 62),Z6658,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨(R Z3996 u8 8),(R Z7674 u88 88),(R Z3996 u8 8),(R Z3996 u8 8)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33775 ok33775)
