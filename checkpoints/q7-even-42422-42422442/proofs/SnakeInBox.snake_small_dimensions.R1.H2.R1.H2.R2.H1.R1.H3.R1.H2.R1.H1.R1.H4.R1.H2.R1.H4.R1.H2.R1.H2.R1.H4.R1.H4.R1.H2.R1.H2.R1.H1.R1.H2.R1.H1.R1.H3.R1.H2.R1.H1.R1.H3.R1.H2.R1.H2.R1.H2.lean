import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s26617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134999476013858856) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 1008898681950617640) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832771277) (lf 1130504671606538262) (lf 14832771277) (lf 14832771277)) (node (lf 202317522370664) (lf 8560118002699601379364) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 756683911430455428) (lf 117658683621454) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 963864884029276204) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164759) (lf 140754334302278) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 8781695132953935151192) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 114908697043081) (lf 918813493921497104) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 7896071253637961613364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 8560117987306438590472) (lf 794719) (lf 794719)) (lf 3309863)) (node (node (lf 156136825323532) (lf 7527082316872943042590) (lf 156136825323532) (lf 156136825323532)) (node (lf 4228243487) (lf 9298167925027583557696) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 1153040261929697302) (lf 7986798631) (lf 7986798631)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 864786796906020910) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1008898681950814248) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644899552838074382) (lf 14496784472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461525) (lf 8707908129171172032550) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3020005381) (lf 711647911196475408) (lf 3020005381) (lf 3020005381)) (node (lf 3020234769) (lf 864786790262161454) (lf 3020234769) (lf 3020234769)) (node (lf 5973385289) (lf 140751985139800) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 1153052362329145452) (lf 3219847) (lf 3219847))) (node (node (lf 3556941843) (lf 1008885487811231760) (lf 3556941843) (lf 3556941843)) (node (lf 12953526441) (lf 9298113875234985246772) (lf 12953526441) (lf 12953526441)) (node (lf 193520556818520) (lf 8707908112678497615880) (lf 193520556818520) (lf 193520556818520)) (lf 3506491)) (node (node (lf 352291) (lf 7896071241543333707806) (lf 352291) (lf 352291)) (node (lf 140750441906360) (lf 1135030259721961550) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047028777) (lf 130853024677926) (lf 7047028777) (lf 7047028777)) (lf 3441023))) (node (node (node (lf 4764803079) (lf 105564055535670) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 810742495758942252) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 1130504672680280102) (lf 1744981) (lf 1744981)) (node (lf 16577872102) (lf 972891882009591878) (lf 16577872102) (lf 16577872102))) (node (node (lf 1171471) (lf 9297915697060171284496) (lf 1171471) (lf 1171471)) (node (lf 1089970077883973778) (lf 95662746697774) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056413) (lf 140754334695542) (lf 2056413) (lf 2056413)) (lf 3195149)) (node (node (lf 47832446984211) (lf 6346436652957855711262) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466539) (lf 963882476215304246) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 140751448145932) (lf 843843) (lf 843843)) (lf 3457357)) (node (node (lf 6641602578041397330052) (lf 7896161313535881281566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 698139315498287116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 134153707094086) (lf 8389501005) (lf 8389501005)) (lf 918813493921341456))) (node (node (node (lf 13356032135) (lf 954868679756480547) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 7527136367765052981292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 1130533261190987832) (lf 48934106587207) (lf 48934106587207)) (node (lf 1693418338057388088) (lf 8781713137456840015942) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 96217938911371) (lf 783705505234534416) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 9298113871936450363438) (lf 134702591025301) (lf 134702591025301)) (node (lf 794717) (lf 134149546344456) (lf 794717) (lf 794717)) (lf 3490077)) (node (node (lf 14563860617) (lf 7822194193255813709854) (lf 14563860617) (lf 14563860617)) (node (lf 8389107757) (lf 1008911876090298432) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 127553281785876) (lf 15906709733) (lf 15906709733)) (lf 3539291)) (node (node (lf 1035920284480454790) (lf 783718697763455016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214667) (lf 747682759824424974) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 135255500439656) (lf 1957999) (lf 1957999)) (lf 918821190502998046)))) (node (node (node (node (lf 1204357) (lf 810742501865848876) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 864783492666884136) (lf 7046897705) (lf 7046897705)) (node (lf 15906611405) (lf 1044920335768289302) (lf 15906611405) (lf 15906611405)) (node (lf 16443662515) (lf 8781695104366632828964) (lf 16443662515) (lf 16443662515))) (node (node (lf 9814001136676590682123) (lf 1135023665269669972) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 8781505959233624260750) (lf 8265096202707324796972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 138004280246376) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 9076870059731589120088) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 114358941237384) (lf 1008885487811084304) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772813353) (lf 954862082686779444) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054815) (lf 9076689871766028861448) (lf 6376054815) (lf 6376054815)) (lf 3457327)) (node (node (lf 1302559) (lf 8264952079822667284510) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 138546787237960) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 954858789453594670) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 9298167911833444024360) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 123159329734800) (lf 15838961772) (lf 123159329734800) (lf 123159329734800)) (node (lf 1135041812513980628) (lf 1153055656166457382) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 95117487743115) (lf 9297870661063897497616) (lf 95117487743115) (lf 95117487743115)) (node (lf 368657) (lf 954858784151748654) (lf 368657) (lf 368657)) (node (lf 15101272279) (lf 1099005862830047336) (lf 15101272279) (lf 15101272279)) (lf 3326211)) (node (node (lf 5704687637) (lf 7896125277042280857616) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 918839882200645686) (lf 516147) (lf 516147)) (node (lf 141302345490641) (lf 1153049057083326472) (lf 141302345490641) (lf 141302345490641)) (lf 3408193)) (node (node (lf 1400995) (lf 86866653675550) (lf 1400995) (lf 1400995)) (node (lf 15369674957) (lf 738675560167014408) (lf 15369674957) (lf 15369674957)) (node (lf 15638249640) (lf 13960151096) (lf 15638249640) (lf 15638249640)) (lf 734173610343907344))) (node (node (node (lf 2617434119) (lf 112161125400630) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964941) (lf 7896017206044386557996) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486623764) (lf 1044926383417786406) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986913385) (lf 1107999870830952518) (lf 7986913385) (lf 7986913385))) (node (node (lf 25840603750411) (lf 7084324422609508073488) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 1135002771931070510) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056415) (lf 6124958618387998687240) (lf 2056415) (lf 2056415)) (lf 3211535)) (node (node (lf 10671546515) (lf 7084306415907579953182) (lf 10671546515) (lf 10671546515)) (node (lf 2056363) (lf 123151745400886) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 9298167906335885885470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14362927238) (lf 828747552983023628) (lf 14362927238) (lf 14362927238)) (node (lf 139104127639757) (lf 15570960488) (lf 139104127639757) (lf 139104127639757)) (lf 963849490866135056))) (node (node (node (lf 9740061023700435124228) (lf 1008911876090257472) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 140754334187576) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056427) (lf 1071975472529522776) (lf 2056427) (lf 2056427))) (node (node (lf 783705509597364358) (lf 9297942718657935556624) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 864790088797044788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369933) (lf 6789140484234552836104) (lf 8389369933) (lf 8389369933)) (lf 3440927)) (node (node (lf 14564139157) (lf 6641611579735509680158) (lf 14564139157) (lf 14564139157)) (node (lf 16980123837) (lf 7896125303430559924288) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 8560262109091584475156) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 31338833174565) (lf 7895990182247599030312) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 972862741193359374) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 17181802604) (lf 7449731119) (lf 7449731119)) (lf 1008893184392585246)))) (node (node (node (node (lf 1335431) (lf 864785697394393132) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 9298023796645367906344) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556295) (lf 1107970730551590934) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 1153056755543883812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 6198817656675055681552) (lf 11476787339) (lf 11476787339)) (node (lf 385069) (lf 9298167914032467279916) (lf 385069) (lf 385069)) (node (lf 9076798001593970114710) (lf 134154378502260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042624) (lf 1153056759033544792) (lf 17249042624) (lf 17249042624))) (node (node (lf 10134659219) (lf 864770298527350800) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 7896125296833490157620) (lf 3825655849) (lf 3825655849)) (node (lf 15101321431) (lf 1062963870396416008) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 10551960982613777367054) (lf 86866653528094) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 1135030259721961544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015)) (lf 3416479))) (node (node (node (lf 1155205) (lf 98966985687092) (lf 1155205) (lf 1155205)) (node (lf 3020251147) (lf 783720897994670124) (lf 3020251147) (lf 3020251147)) (node (lf 5704933395) (lf 16510050422) (lf 5704933395) (lf 5704933395)) (node (lf 1135041811574325428) (lf 8560262128882793775160) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 112709673787525) (lf 756683905859649552) (lf 112709673787525) (lf 112709673787525)) (node (lf 532497) (lf 864786790799114286) (lf 532497) (lf 532497)) (node (lf 761939) (lf 140753058881640) (lf 761939) (lf 761939)) (lf 3514795)) (node (node (lf 12147925125) (lf 963849490866487312) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 1008911876090232886) (lf 1548467) (lf 1548467)) (node (lf 141302345441489) (lf 90169349013516) (lf 141302345441489) (lf 141302345441489)) (lf 3162439)) (node (node (lf 88253503491431971867082756) (lf 918821190637289502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14228750468) (lf 114359612276744) (lf 14228750468) (lf 14228750468)) (node (lf 15906726091) (lf 130854232637496) (lf 15906726091) (lf 15906726091)) (lf 783715955024183312))) (node (node (node (lf 10134560903) (lf 123151745204259) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 94562832269356) (lf 7315234829) (lf 7315234829)) (node (lf 14295916693) (lf 1130537658029604902) (lf 14295916693) (lf 14295916693)) (node (lf 7986815033) (lf 8781623065464292442182) (lf 7986815033) (lf 7986815033))) (node (node (lf 43433863667727) (lf 7822194185559232315408) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 8265060175009817395246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728667) (lf 91268592222216) (lf 1728667) (lf 1728667)) (lf 3195157)) (node (node (lf 14429642887) (lf 8264898036627138740254) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 1135023662652096566) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 134149948997646) (lf 1892515) (lf 1892515)) (lf 3424597)) (node (node (lf 88859811084653856798556166) (lf 7084324435803647606824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 1044920335097200652) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 127557845188696) (lf 139104127590573) (lf 139104127590573)) (lf 1134986279256612880))) (node (node (node (lf 9740205152083120300036) (lf 138546787188803) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449468943) (lf 954857684640268332) (lf 7449468943) (lf 7449468943)) (node (lf 103367511432038939215151126) (lf 1130522267014070342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1711436585126035516) (lf 1108013065641574504) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 954862082686631988) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305037) (lf 1153011673687425032) (lf 15101305037) (lf 15101305037)) (lf 3178789)) (node (node (lf 118759605059732) (lf 783713201815928862) (lf 118759605059732) (lf 118759605059732)) (node (lf 1564735) (lf 963875879145553984) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 118757322850326) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 2751782921) (lf 810740296735686696) (lf 2751782921) (lf 2751782921)) (node (lf 12249124504285601153036) (lf 1098963530759962638) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131407344877742) (lf 17181868148) (lf 131407344877742) (lf 131407344877742)) (lf 783718705078321192)))) (node (node (node (node (lf 729663413244969092) (lf 1008900885470511148) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 128104447402121) (lf 1008898681950765096) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322848423038629232654) (lf 12349300792) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852433461) (lf 1044949473900167206) (lf 7852433461) (lf 7852433461))) (node (node (lf 3020005387) (lf 711647909585862672) (lf 3020005387) (lf 3020005387)) (node (lf 4362461201) (lf 810743595673223214) (lf 4362461201) (lf 4362461201)) (node (lf 5973401685) (lf 17181925584) (lf 5973401685) (lf 5973401685)) (node (lf 141304157438144) (lf 1153052362060709992) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14161207443) (lf 9298023783451228373008) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 1008905279020580916) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 8560262102494514708488) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 999903581552459918) (lf 864777994706092062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 8265105227498765598796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 13960003622) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539325))) (node (node (node (lf 1105927) (lf 1008905279020367907) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 8264925065921484406828) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 891802896575283236) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 9076843020541638803512) (lf 974903) (lf 974903))) (node (node (lf 918813498284261508) (lf 756683907470262288) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 7896071250339426730030) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1558297154291384394) (lf 1130538762373087342) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3211529)) (node (node (lf 954862087049461892) (lf 9298113855443775946768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 117653516124214) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942032) (lf 129751768203276) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424585)) (node (node (lf 95119098552453) (lf 954849988058923038) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 1130537656016338952) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 13960265798) (lf 1941613) (lf 1941613)) (lf 864770297587589136))) (node (node (node (lf 11208351879) (lf 105564055601216) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 963864884029079596) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832803989) (lf 138002669436984) (lf 14832803989) (lf 14832803989)) (node (lf 7852466233) (lf 8707908146763358076998) (lf 7852466233) (lf 7852466233))) (node (node (lf 96216999387275) (lf 6641611572038928285712) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740197) (lf 1008901980485697582) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810525) (lf 118756383326216) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 10134659209) (lf 7084324430306089467934) (lf 10134659209) (lf 10134659209)) (node (lf 4094074925) (lf 918839882200711232) (lf 4094074925) (lf 4094074925)) (node (lf 1089999768121016482) (lf 1071971070053826574) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490135)) (node (node (lf 127004935774343) (lf 7895981175048344272936) (lf 127004935774343) (lf 127004935774343)) (node (lf 12101532535098123534344) (lf 1130538755796418572) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1135037413930598572) (lf 135254426697816) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 810737553727979550))) (node (node (node (lf 9731907717) (lf 954875276826345539) (lf 9731907717) (lf 9731907717)) (node (lf 91277957943849737030778894) (lf 918828887218683948) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 1130534361642156102) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 1108016364176457838) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1140957193) (lf 8264952072126085890064) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 864790089333997620) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353229) (lf 7969741112153366380552) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 1302683) (lf 9297942726354516951070) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 8265096213702441074752) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 8560181045397803286550) (lf 7047274535) (lf 7047274535)) (lf 3408241)) (node (node (lf 57727112241161) (lf 864783491727278120) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 1130537656821645332) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976937) (lf 8560036937906308562980) (lf 7449976937) (lf 7449976937)) (lf 864783498371137576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783720896249823267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1134999473396039720) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906513101) (lf 891797948437413910) (lf 15906513101) (lf 15906513101)) (node (lf 7986896979) (lf 9076626836764408348708) (lf 7986896979) (lf 7986896979))) (node (node (lf 1006739467) (lf 117653516173379) (lf 1006739467) (lf 1006739467)) (node (lf 1071952929991475342) (lf 1008900880974069804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804653068487) (lf 118761215713368) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014640652382) (lf 9003056061838852423768) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 79724123619464) (lf 79170072133648) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 1153022668803866632) (lf 6510338079) (lf 6510338079)) (lf 3162411)) (node (node (lf 156136825651220) (lf 810734799580200990) (lf 156136825651220) (lf 156136825651220)) (node (lf 516143) (lf 954875276826345544) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 8707908120375079010326) (lf 6912794663) (lf 6912794663)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 918829992434565166) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 9298113868637915480104) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 123709085556881) (lf 16846094424) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461493) (lf 9003056034351061729318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5167489029) (lf 7822131135164449013776) (lf 5167489029) (lf 5167489029)) (node (lf 368681) (lf 95662343897134) (lf 368681) (lf 368681)) (node (lf 6510288969) (lf 140754334449752) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 1153056760509939822) (lf 3227907) (lf 3227907))) (node (node (lf 5704425491) (lf 1134986279256653840) (lf 5704425491) (lf 5704425491)) (node (lf 105565532881064) (lf 8265105214304626065460) (lf 105565532881064) (lf 105565532881064)) (node (lf 193520556802136) (lf 8781695088973470040072) (lf 193520556802136) (lf 193520556802136)) (lf 3522875)) (node (node (lf 417827) (lf 8265006123018195828766) (lf 417827) (lf 417827)) (node (lf 581699) (lf 9298167936022699835476) (lf 581699) (lf 581699)) (node (lf 15638249700) (lf 134151559610406) (lf 15638249700) (lf 15638249700)) (lf 3473791))) (node (node (node (lf 1543626759) (lf 105557613084726) (lf 1543626759) (lf 1543626759)) (node (lf 3020251173) (lf 7527082324569524437036) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610133) (lf 891803996086911014) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577872086) (lf 1044949476047650886) (lf 16577872086) (lf 16577872086))) (node (node (lf 25840603766799) (lf 6420241635954756255760) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 954858784151896110) (lf 1482805) (lf 1482805)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (lf 3244301)) (node (node (lf 30238650327047) (lf 6420223629252828135454) (lf 30238650327047) (lf 30238650327047)) (node (lf 1466523) (lf 1008918473160097846) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 8707836057283482812428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490125)) (node (node (lf 8412526040113757855906) (lf 8265096195010743402526) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 10403020812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389500973) (lf 135253218738246) (lf 8389500973) (lf 8389500973)) (lf 79170072240144))) (node (node (node (lf 7305658333200028598407) (lf 963875879145439267) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 864785691690139692) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693417238545760312) (lf 9076870049835984470086) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 96217938911367) (lf 7822203192758487072784) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 8265105211006091182126) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 135249057988616) (lf 6241820749) (lf 6241820749)) (lf 3522845)) (node (node (lf 14564139159) (lf 7895981169550786134046) (lf 14564139159) (lf 14564139159)) (node (lf 1024061) (lf 1135012667535720512) (lf 1024061) (lf 1024061)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 7084333443002902364200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772262603) (lf 828747553117241358) (lf 15772262603) (lf 15772262603)) (node (lf 909419) (lf 17181769832) (lf 909419) (lf 909419)) (lf 86866653634590)))) (node (node (node (node (lf 1335429) (lf 94561624227875) (lf 1335429) (lf 1335429)) (node (lf 7046766601) (lf 7822284270745919422504) (lf 7046766601) (lf 7046766601)) (node (lf 14832738445) (lf 1071941933532561430) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 9003056033251550101540) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1135023662652096579) (lf 9597722763) (lf 9597722763)) (node (lf 3154485289) (lf 9298113870836938735660) (lf 3154485289) (lf 3154485289)) (node (lf 9076798002144061571222) (lf 138004548681836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 1153052360986968152) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 114358941221000) (lf 1134986279256506384) (lf 114358941221000) (lf 114358941221000)) (node (lf 3825655861) (lf 1008905279020531764) (lf 3825655861) (lf 3825655861)) (node (lf 778319) (lf 1153030365385375752) (lf 778319) (lf 778319)) (lf 3195187)) (node (node (lf 1288063580368977934) (lf 9297969747952281223198) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 963886874261880904) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 13959987236) (lf 15638257831) (lf 15638257831)) (lf 3219847))) (node (node (node (lf 1122437) (lf 1008901980485435427) (lf 1122437) (lf 1122437)) (node (lf 1044936279962452104) (lf 6641611587432091074604) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15034097808) (lf 15973179502) (lf 15034097808) (lf 15034097808)) (node (lf 1135041812513980596) (lf 1153056755678101542) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 112709673787531) (lf 6346436645261274316816) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362412049) (lf 963865983540707374) (lf 4362412049) (lf 4362412049)) (node (lf 15101272277) (lf 1130537662458789992) (lf 15101272277) (lf 15101272277)) (lf 3416479)) (node (node (lf 10182981059645083369476) (lf 8265060158517142978576) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 105558351282230) (lf 417835) (lf 417835)) (node (lf 123709890961617) (lf 9076870015751124008968) (lf 123709890961617) (lf 123709890961617)) (lf 3506497)) (node (node (lf 1466531) (lf 954849988058873886) (lf 1466531) (lf 1466531)) (node (lf 14295867525) (lf 747682759421771784) (lf 14295867525) (lf 14295867525)) (node (lf 15638233256) (lf 118759604551736) (lf 15638233256) (lf 15638233256)) (lf 711647910458277904))) (node (node (node (lf 4764917767) (lf 116559171977270) (lf 4764917767) (lf 4764917767)) (node (lf 4094009381) (lf 8264952087519248678956) (lf 4094009381) (lf 4094009381)) (node (lf 12544308438262711230484) (lf 1071947981182058534) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7986913369) (lf 140751448621126) (lf 7986913369) (lf 7986913369))) (node (node (lf 43432789794827) (lf 774698305577123856) (lf 43432789794827) (lf 43432789794827)) (node (lf 64325255864357) (lf 918829986730311726) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826971) (lf 6124994647185017716744) (lf 1826971) (lf 1826971)) (lf 3244303)) (node (node (lf 14429642899) (lf 756691603649003550) (lf 14429642899) (lf 14429642899)) (node (lf 2056347) (lf 138546787237942) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 13959806990) (lf 1876131) (lf 1876131)) (lf 3539279)) (node (node (lf 1368103) (lf 6420241649148895789096) (lf 1368103) (lf 1368103)) (node (lf 15436669062) (lf 891797947766325260) (lf 15436669062) (lf 15436669062)) (node (lf 139104127639725) (lf 15973613678) (lf 139104127639725) (lf 139104127639725)) (lf 1008885487810928656))) (node (node (node (lf 79791760605864921497911300) (lf 1135012670153392192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 9298023798844391161900) (lf 3154468903) (lf 3154468903)) (node (lf 65426781003799) (lf 114362498113606) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 140751985573976) (lf 2072701) (lf 2072701))) (node (node (lf 783713206245908618) (lf 810727101388193808) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002839869819446395028) (lf 98960878780468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761933) (lf 7969732104954111623176) (lf 761933) (lf 761933)) (lf 3473695)) (node (node (lf 14564139145) (lf 783713200205316126) (lf 14564139145) (lf 14564139145)) (node (lf 12685058221) (lf 8265060184905422045248) (lf 12685058221) (lf 12685058221)) (node (lf 1941733) (lf 8707908119275567382548) (lf 1941733) (lf 1941733)) (lf 3473761)) (node (node (lf 22542605918217) (lf 8264925063722461151272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495254456089550922) (lf 1044920335231418382) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 7449731119) (lf 135255903092846) (lf 7449731119) (lf 7449731119)) (lf 1134993975838007326)))) (node (node (node (node (lf 1204363) (lf 94568939372588) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 92364211814440) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556239) (lf 11007123492) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 8560118003799113007142) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 6346391609265000529936) (lf 13624270987) (lf 13624270987)) (node (lf 4362461225) (lf 7084360467899201519662) (lf 4362461225) (lf 4362461225)) (node (lf 1777753) (lf 138005085552756) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 9003074085033454960744) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12013707411) (lf 7822284257551779889168) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 8265060178308352278580) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 1071971069651173384) (lf 15101321375) (lf 15101321375)) (lf 3506485)) (node (node (lf 855771350710796430) (lf 954849988058726430) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197744825) (lf 963882476215320652) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781959) (lf 135250937036836) (lf 16577781959) (lf 16577781959)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 864790088797028387) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 7527055302971760164908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 16846340214) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 9002983986652628320312) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 7084306408210998558736) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 7527136368864564609070) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 1130534364192292972) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 14295408773) (lf 1008885487811280912) (lf 14295408773) (lf 14295408773)) (node (lf 1548459) (lf 1135012667535654966) (lf 1548459) (lf 1548459)) (node (lf 9445746397716005191888) (lf 108861046964236) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227975)) (node (node (lf 88255274378863047984037892) (lf 7822338308443889827870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15302492292) (lf 1130531058946473992) (lf 15302492292) (lf 15302492292)) (node (lf 15906726059) (lf 134152767569976) (lf 15906726059) (lf 15906726059)) (lf 810737552788455440))) (node (node (node (lf 11208302727) (lf 123156241842230) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 918828887084285996) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443449557) (lf 1130538757541249062) (lf 16443449557) (lf 16443449557)) (node (lf 7986683961) (lf 9002983994349209714758) (lf 7986683961) (lf 7986683961))) (node (node (lf 81604190059559036492267526) (lf 7895981161854204739600) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 9298077843139431333934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (lf 3277077)) (node (node (lf 118208171532435) (lf 9297915704756752678942) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 1008923970718318646) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891)) (lf 3359063)) (node (node (lf 88859811120682653817520134) (lf 7527046293573482151976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 1071941932861472780) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497500845) (lf 129756868477016) (lf 130307497500845) (lf 130307497500845)) (lf 756694358199435294))) (node (node (node (lf 9731907719) (lf 112161125417036) (lf 9731907719) (lf 9731907719)) (node (lf 25841409253391) (lf 963864884029227052) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215052822) (lf 1044943975603830854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088509751603462204) (lf 140753059315816) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 9346855575561) (lf 810727102998806544) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 963869282075590708) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 6789149491433807593480) (lf 16980386013) (lf 16980386013)) (lf 3195173)) (node (node (lf 972878684649324680) (lf 7822203200455068467230) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362592311) (lf 1008911876090347584) (lf 4362592311) (lf 4362592311)) (node (lf 1876133) (lf 135249997512726) (lf 1876133) (lf 1876133)) (lf 3309923)) (node (node (lf 7046766631) (lf 7822230227550390878248) (lf 7046766631) (lf 7046766631)) (node (lf 1495254456089550860) (lf 1107970730014720014) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 16040935598) (lf 17181884534) (lf 16040935598) (lf 16040935598)) (lf 810740302842593320)))) (node (node (node (node (lf 872488965) (lf 1135001675037114412) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 1134999473396187176) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920480632667160590) (lf 16845832248) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68727329169461) (lf 140751448358950) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5167489035) (lf 7084261372214724771856) (lf 5167489035) (lf 5167489035)) (node (lf 532527) (lf 7822230230848925761582) (lf 532527) (lf 532527)) (node (lf 6510288983) (lf 1130531064315183192) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 9076897090125446414440) (lf 3162371) (lf 3162371))) (node (node (lf 14161436819) (lf 79170072281104) (lf 14161436819) (lf 14161436819)) (node (lf 106115288703145) (lf 1135006070466002996) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348696) (lf 8707836055084459556872) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 7527136360068471586846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 9298167931624653324364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 118758396592166) (lf 1908841) (lf 1908841)) (lf 3359103))) (node (node (node (lf 1006706695) (lf 1008905283517022260) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 9297942734051098345516) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 1130512369127571492) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 1153049060304551992) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891648401546) (lf 7822176171160722800656) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170899) (lf 8265006131814288850990) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 140754334629998) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 1237015) (lf 8265105194513416765456) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 123151745351734) (lf 1564843) (lf 1564843)) (node (lf 1153045214564909264) (lf 134149814779916) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457353)) (node (node (lf 125905692598437) (lf 963857187447881758) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 1130538755527983112) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501035) (lf 118760544075846) (lf 8389501035) (lf 8389501035)) (lf 864780748316999696))) (node (node (node (lf 13355835527) (lf 918839882200670272) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 1008900880973873196) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416725) (lf 1130522266074546232) (lf 16443416725) (lf 16443416725)) (node (lf 7047159865) (lf 8781695123058330501190) (lf 7047159865) (lf 7047159865))) (node (node (lf 87420906365063) (lf 783705503623921680) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447589) (lf 1135002771931119662) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 12416376981) (lf 774706002158518302) (lf 12416376981) (lf 12416376981)) (node (lf 499765) (lf 105558351347776) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 140751448162318) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 783718705347707014) (lf 8264916056523206393896) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1477237858288345096) (lf 698140415144149006) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 1067481769849749676) (lf 17181638744) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 89620801306654))) (node (node (node (lf 92918464454789) (lf 1008918477656555596) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 7896125292435443646508) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 1130537660177088582) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131196) (lf 140753461969006) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 79724190736521) (lf 9297969740255699828752) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 7527136372163099492404) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 8560036922513145774088) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 1269907) (lf 810734797969588254) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 9298113881832055013440) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 1153030366324899862) (lf 7449927751) (lf 7449927751)) (lf 3457393)) (node (node (lf 3825541157) (lf 92363809013800) (lf 3825541157) (lf 3825541157)) (node (lf 15906480331) (lf 738675561106538518) (lf 15906480331) (lf 15906480331)) (node (lf 909421) (lf 9002758795676143108132) (lf 909421) (lf 909421)) (lf 92369916067880))))) (node (node (node (node (node (lf 1106053) (lf 783720904101576748) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 864783492264230952) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 114359612391446) (lf 14027432077) (lf 14027432077)) (node (lf 16577896691) (lf 8560262117887677497380) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 123151745400899) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 1135001672419491884) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 138003206504536) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652350) (lf 9076843038133824847960) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 936828446616682632) (lf 954842291477331984) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 918833285130944564) (lf 1515577) (lf 1515577)) (node (lf 6376054863) (lf 936857583271591944) (lf 6376054863) (lf 6376054863)) (lf 3244331)) (node (node (lf 156136825651212) (lf 7822230222052832739358) (lf 156136825651212) (lf 156136825651212)) (node (lf 516127) (lf 1135019264605519944) (lf 516127) (lf 516127)) (node (lf 16040927463) (lf 9076843001849941131286) (lf 16040927463) (lf 16040927463)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 95668451000366) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 8265105207707556298792) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15034097868) (lf 15570526312) (lf 15034097868) (lf 15034097868)) (node (lf 139104664330421) (lf 1153049059096592422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5167751181) (lf 7895918111459421437968) (lf 5167751181) (lf 5167751181)) (node (lf 4362444817) (lf 918829986595913774) (lf 4362444817) (lf 4362444817)) (node (lf 123709622509781) (lf 1130533264412213352) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 1153056760912593012) (lf 3260675) (lf 3260675))) (node (node (lf 3556941829) (lf 918813494055895056) (lf 3556941829) (lf 3556941829)) (node (lf 516157) (lf 9298167918430513791028) (lf 516157) (lf 516157)) (node (lf 123710025179345) (lf 9003056017858387312648) (lf 123710025179345) (lf 123710025179345)) (lf 3350935)) (node (node (lf 1351843) (lf 9298023791147809767454) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 9298167937122211463254) (lf 614467) (lf 614467)) (node (lf 128108541542568) (lf 135251071254566) (lf 128108541542568) (lf 128108541542568)) (lf 3506559))) (node (node (node (lf 2617368583) (lf 4832280611) (lf 2617368583) (lf 2617368583)) (node (lf 3020251149) (lf 810742496161595436) (lf 3020251149) (lf 3020251149)) (node (lf 12544308438262711230546) (lf 1130512369261789222) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805928259798) (lf 1062963874557165638) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 43432789811215) (lf 6641602564839673528336) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864371) (lf 963865983540854830) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027)) (lf 3293453)) (node (node (lf 47832447049751) (lf 6641584558137745408030) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 116553870327862) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1153040261258608652) (lf 1892581) (lf 1892581)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 9298113863140357341214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 738675560435449868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315497005) (lf 17181491270) (lf 7315497005) (lf 7315497005)) (lf 954852740864573456))) (node (node (node (lf 1122313) (lf 963875879145463872) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 7822284272944942678060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 1130537659237564472) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 1153056757825585222) (lf 2072827) (lf 2072827))) (node (node (lf 6420178585566483398790) (lf 7895990169053459496976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 9298122879135705120814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369941) (lf 17180983304) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 12416360585) (lf 8264916051025648255006) (lf 12416360585) (lf 12416360585)) (node (lf 12953559221) (lf 918839882334961728) (lf 12953559221) (lf 12953559221)) (node (lf 1908965) (lf 135249863294996) (lf 1908965) (lf 1908965)) (lf 3375457)) (node (node (lf 1384489) (lf 783718698971414568) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 891797947900542990) (lf 13758980235) (lf 13758980235)) (node (lf 909391) (lf 134156257230956) (lf 909391) (lf 909391)) (lf 954852741804097566)))) (node (node (node (node (lf 1138823) (lf 94568939175980) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 7896071247040891846696) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480269) (lf 1130534358420930582) (lf 15906480269) (lf 15906480269)) (node (lf 16577880243) (lf 1153049058962374692) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476770955) (lf 1008923970718318659) (lf 11476770955) (lf 11476770955)) (node (lf 4362461229) (lf 8265105209906579554348) (lf 4362461229) (lf 4362461229)) (node (lf 9076770979996205891734) (lf 130855843618926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224555201) (lf 9076897081329353392216) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1543675923) (lf 864770298124697616) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 1135006070465953844) (lf 35737953558569) (lf 35737953558569)) (node (lf 6375989279) (lf 972891877848842248) (lf 6375989279) (lf 6375989279)) (lf 3375413)) (node (node (lf 1288081174635470870) (lf 864777994169139230) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 105565935485086) (lf 1135023662652096584) (lf 105565935485086) (lf 105565935485086)) (node (lf 16577847527) (lf 127554355527716) (lf 16577847527) (lf 16577847527)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 1008901984982138926) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 783720896786710572) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 16846274670) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 1044949475108126776) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112711552835723) (lf 6420223621556246741008) (lf 112711552835723) (lf 112711552835723)) (node (lf 532521) (lf 1008901980485500974) (lf 532521) (lf 532521)) (node (lf 123159866687700) (lf 1108013062084804712) (lf 123159866687700) (lf 123159866687700)) (lf 3449251)) (node (node (lf 12147925139) (lf 9298077826646756917264) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371881738282) (lf 954868679756480566) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 141302345474265) (lf 1153056753664835592) (lf 141302345474265) (lf 141302345474265)) (lf 3522881)) (node (node (lf 1351717) (lf 1008893184392626206) (lf 1351717) (lf 1351717)) (node (lf 15369674885) (lf 1130494775062216712) (lf 15369674885) (lf 15369674885)) (node (lf 7449960491) (lf 127555697705016) (lf 7449960491) (lf 7449960491)) (lf 756694357259911184))) (node (node (node (lf 4765048839) (lf 117658683621430) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 9297969755648862617644) (lf 3020201997) (lf 3020201997)) (node (lf 14564368595) (lf 1130534359494672422) (lf 14564368595) (lf 14564368595)) (node (lf 7986913337) (lf 8560262136579375169606) (lf 7986913337) (lf 7986913337))) (node (node (lf 25840603750407) (lf 7527046280379342618640) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864341) (lf 7822338317239982850094) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728715) (lf 7305586267904576503816) (lf 1728715) (lf 1728715)) (lf 3293455)) (node (node (lf 10671546503) (lf 7822176178857304195102) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 963886874261880886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 129751902421006) (lf 1925351) (lf 1925351)) (lf 3342675)) (node (node (lf 30239724216359) (lf 6641602578033813061672) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200121478) (lf 114359612309516) (lf 126458200121478) (lf 126458200121478)) (node (lf 130307900154029) (lf 16510484598) (lf 130307900154029) (lf 130307900154029)) (lf 1008895936393117712))) (node (node (node (lf 9740205152082650513412) (lf 112155286896707) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 918828887084433452) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 138002669551686) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585663037532) (lf 1062977069367787624) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 783713206245908614) (lf 7084360451406527102992) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857884217955877012) (lf 918833285130797108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1024093) (lf 8560027915313891016712) (lf 1024093) (lf 1024093)) (lf 3490079)) (node (node (lf 101165137297544) (lf 7084333437505344225310) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091061) (lf 9298077853035035983936) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 108861718052886) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 57727112241189) (lf 9297942731852075089960) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495245658989871116) (lf 1071941932995690510) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16040935654) (lf 17181818990) (lf 16040935654) (lf 16040935654)) (lf 774711505823563816)))) (node (node (node (node (lf 1335435) (lf 94563235029036) (lf 1335435) (lf 1335435)) (node (lf 101716168335497) (lf 954855485617012776) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197523471) (lf 11141341222) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389566549) (lf 9076626837863919976486) (lf 8389566549) (lf 8389566549))) (node (node (lf 7453250302387237781643) (lf 6420178585559972954128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154452497) (lf 810743595270570030) (lf 3154452497) (lf 3154452497)) (node (lf 53332287348821) (lf 135253890130038) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304157438144) (lf 1153051262549065832) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14161191059) (lf 7896071233846752313360) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 9298077846437966217268) (lf 4362543157) (lf 4362543157)) (node (lf 14967038111) (lf 1107999866670202888) (lf 14967038111) (lf 14967038111)) (lf 3522869)) (node (node (lf 999886538786652302) (lf 1008893184392478750) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197728441) (lf 1008918473160114252) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 17181212708) (lf 16577781927) (lf 16577781927)) (lf 3473789))) (node (node (node (lf 1220741) (lf 864790095440904244) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 7822203208151649861676) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 2097403) (lf 14430150867) (lf 14430150867)) (node (lf 974963) (lf 9076770962947600744504) (lf 974963) (lf 974963))) (node (node (lf 112711552835717) (lf 756683907067609104) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 864786791201767470) (lf 3691421747) (lf 3691421747)) (node (lf 778315) (lf 1130537662727225452) (lf 778315) (lf 778315)) (lf 3383707)) (node (node (lf 14295670933) (lf 1134986279256702992) (lf 14295670933) (lf 14295670933)) (node (lf 1548443) (lf 112155286896694) (lf 1548443) (lf 1548443)) (node (lf 1013431976714764496) (lf 13959790604) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293511)) (node (node (lf 88255274414891845003001860) (lf 8265060166213724373022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15302557828) (lf 1130533257969762312) (lf 15302557828) (lf 15302557828)) (node (lf 16040943819) (lf 135252279214136) (lf 16040943819) (lf 16040943819)) (lf 79168461365264))) (node (node (node (lf 13355786375) (lf 123151745310774) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 94563234922540) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564368533) (lf 1130512370469748792) (lf 14564368533) (lf 14564368533)) (node (lf 7852597337) (lf 9076770970644182138950) (lf 7852597337) (lf 7852597337))) (node (node (lf 81605370723237347941498886) (lf 8264916043329066860560) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025196665124454420) (lf 954858784151945262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1663131) (lf 108860778528776) (lf 1663131) (lf 1663131)) (lf 3211543)) (node (node (lf 118208171532423) (lf 6641602572536254922782) (lf 118208171532423) (lf 118208171532423)) (node (lf 532541) (lf 1135024762163740726) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283)) (lf 3408215)) (node (node (lf 96218610196615) (lf 774711500119310376) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 1098963530625744908) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 130856380121176) (lf 139104127393965) (lf 139104127393965)) (lf 774708756708950046))) (node (node (node (lf 92918464454791) (lf 112155421147203) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049810471) (lf 1008900880974020652) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 1130533262130511942) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719085) (lf 1071986467645800556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1140973581) (lf 7822230214356251344912) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508519) (lf 1008905279020384308) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832804045) (lf 7305658325498614562824) (lf 14832804045) (lf 14832804045)) (lf 3227941)) (node (node (lf 118759605059720) (lf 7895990176750040891422) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592303) (lf 1135012667535769664) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 17181098006) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 31338833174537) (lf 8264952085320225423400) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027432139) (lf 114359612375060) (lf 14027432139) (lf 14027432139)) (node (lf 16040902830) (lf 6789149506826970382372) (lf 16040902830) (lf 16040902830)) (lf 92362600939555)))) (node (node (node (node (lf 1409359877) (lf 810743601377476654) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 8265060171711282511912) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920488879339945998) (lf 16845946950) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664576213) (lf 8560262118987189125158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3020038157) (lf 711647910793822224) (lf 3020038157) (lf 3020038157)) (node (lf 385041) (lf 7896017207143898185774) (lf 385041) (lf 385041)) (node (lf 5973401673) (lf 1130534362850115672) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 1153055660595642472) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 954842291477479440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 7896161325630509187124) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348696) (lf 9076770936559321677832) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803)) (node (node (lf 303139) (lf 864777995108745246) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 963886874261880910) (lf 140750441922748) (lf 140750441922748)) (node (lf 860233) (lf 127554489745446) (lf 860233) (lf 860233)) (lf 3383707))) (node (node (node (lf 1543577607) (lf 1135006073083625524) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 810742494550982700) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 1044925283906158628) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1153052358839484472) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891447050372) (lf 7895963147455695224848) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 9298023799943902789678) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (lf 3457291)) (node (node (lf 30238650327059) (lf 9298122862643030704144) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 138546787188790) (lf 1564827) (lf 1564827)) (node (lf 1153045214430691536) (lf 135249326424076) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3375437)) (node (node (lf 99517145063557) (lf 1008893184392675358) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630151028807) (lf 140747891343368) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742797) (lf 127556637229126) (lf 7315742797) (lf 7315742797)) (lf 864770297789153296))) (node (node (node (lf 11208417415) (lf 105564055650368) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 1135001672419295276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406036) (lf 1044936279022436408) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862825528) (lf 9076843028238220197958) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 96216999387271) (lf 7084333429808762830864) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 7896161322331974303790) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 14563860629) (lf 7527046288075924013086) (lf 14563860629) (lf 14563860629)) (node (lf 8389107765) (lf 954868679756546112) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 1153040261392826382) (lf 7315693605) (lf 7315693605)) (lf 3391835)) (node (node (lf 1035923583082487970) (lf 9297933724652820332584) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1663051) (lf 10403037198) (lf 1663051) (lf 1663051)) (node (lf 1135037413930401964) (lf 130857453863016) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 864780749256523806))) (node (node (node (lf 11342520453) (lf 1135019264605519939) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 8265060173910305767468) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164807) (lf 1107994370387132486) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 1108019662711341172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 114908697059469) (lf 864770297587744784) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638307581975) (lf 864790089736650804) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 9002758780282980319240) (lf 6510338135) (lf 6510338135)) (lf 3227943)) (node (node (lf 1269899) (lf 7084360459103108497438) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 8265105220901695832128) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 140751448227862) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 2751766537) (lf 954855485616865320) (lf 2751766537) (lf 2751766537)) (node (lf 13758980237) (lf 747682760361295894) (lf 13758980237) (lf 13758980237)) (node (lf 909417) (lf 9076545771971115532324) (lf 909417) (lf 909417)) (lf 918826693899681832))))) (node (node (node (node (node (lf 1138821) (lf 810742494416699427) (lf 1138821) (lf 1138821)) (node (lf 3825541129) (lf 7527136365566029725736) (lf 3825541129) (lf 3825541129)) (node (lf 130306155323533) (lf 972862741730230294) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 1153040262869221412) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885804043) (lf 138546787237955) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 7896161321232462676012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 127557308735592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 1153049062452035672) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 114358941237388) (lf 963849490866290704) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737953558581) (lf 98961281581108) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 8707754990291166740488) (lf 778327) (lf 778327)) (lf 3309867)) (node (node (lf 1279072875734794252) (lf 7896017198347805163550) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575599) (lf 123151745400904) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375)) (lf 3539321))) (node (node (node (lf 9463472261) (lf 95662746656814) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 9298122875837170237480) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027423888) (lf 16846225512) (lf 14027423888) (lf 14027423888)) (node (lf 134705544077493) (lf 9076870032243798425638) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 81000834017446539126980612) (lf 8264852992934283558928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 532525) (lf 95662746550318) (lf 532525) (lf 532525)) (node (lf 14564384981) (lf 1071984265065775208) (lf 14564384981) (lf 14564384981)) (lf 3293443)) (node (node (lf 5704425477) (lf 7822338300747308433424) (lf 5704425477) (lf 5704425477)) (node (lf 499763) (lf 105557948629046) (lf 499763) (lf 499763)) (node (lf 141302345490649) (lf 9076842994153359736840) (lf 141302345490649) (lf 141302345490649)) (lf 3375425)) (node (node (lf 1368227) (lf 918821190503039006) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 10402988040) (lf 680003) (lf 680003)) (node (lf 128108541542568) (lf 108863999754296) (lf 128108541542568) (lf 128108541542568)) (lf 3539327))) (node (node (node (lf 4764852231) (lf 4832387126) (lf 4764852231) (lf 4764852231)) (node (lf 7315234859) (lf 7822230229749414133804) (lf 7315234859) (lf 7315234859)) (node (lf 102762974726248130400632852) (lf 114360350629926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577773782) (lf 1071971073811923014) (lf 16577773782) (lf 16577773782))) (node (node (lf 43433863553039) (lf 774698304369164304) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412501) (lf 1008901980485648430) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827019) (lf 6051171642093026263048) (lf 1827019) (lf 1827019)) (lf 3162383)) (node (node (lf 10256777044238822162438) (lf 756691602441043998) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1400987) (lf 117653516173366) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 1153049057351761932) (lf 1925349) (lf 1925349)) (lf 3408207)) (node (node (lf 8412526037914533249156) (lf 9298122870339612098590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15436792007) (lf 747682759690207244) (lf 15436792007) (lf 15436792007)) (node (lf 68726792233005) (lf 14497218648) (lf 68726792233005) (lf 68726792233005)) (lf 954842291477438480))) (node (node (node (lf 40134926016521) (lf 1008911880586788928) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877763625100) (lf 7896071249239915102252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254295) (lf 1130538758749208632) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 1044953874765250648) (lf 2056435) (lf 2056435))) (node (node (lf 711647915559436422) (lf 8264925050528321617936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424759972) (lf 9298167915131978907694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761941) (lf 6125057697579801018376) (lf 761941) (lf 761941)) (lf 3408159)) (node (node (lf 14563844233) (lf 9297933719155262193694) (lf 14563844233) (lf 14563844233)) (node (lf 12953559213) (lf 7822338327135587500096) (lf 12953559213) (lf 12953559213)) (node (lf 15638241445) (lf 17181081620) (lf 15638241445) (lf 15638241445)) (lf 3408225)) (node (node (lf 2751782949) (lf 783718699374067752) (lf 2751782949) (lf 2751782949)) (node (lf 128656552321162) (lf 114359612325902) (lf 128656552321162) (lf 128656552321162)) (node (lf 909359) (lf 135255768875116) (lf 909359) (lf 909359)) (lf 963857187447791646)))) (node (node (node (node (lf 1204359) (lf 864785690750451747) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 8265006128515753967656) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132620) (lf 1130537656955863062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 1153055656032239652) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 1135024762163740739) (lf 13624254603) (lf 13624254603)) (node (lf 3154485265) (lf 9298122878036193493036) (lf 3154485265) (lf 3154485265)) (node (lf 9076798002144061472918) (lf 138004682899566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042656) (lf 1153055659521900632) (lf 17249042656) (lf 17249042656))) (node (node (lf 3422740499) (lf 7527136352371890192400) (lf 3422740499) (lf 3422740499)) (node (lf 4362543159) (lf 7822338320538517733428) (lf 4362543159) (lf 4362543159)) (node (lf 778271) (lf 1044949471886901256) (lf 778271) (lf 778271)) (lf 3391797)) (node (node (lf 1288081174635470862) (lf 86866250874910) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 1008923970718318664) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 129753378816036) (lf 16040911047) (lf 16040911047)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 1135002774548742190) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 7084333445201925619756) (lf 3154485291) (lf 3154485291)) (node (lf 7718215763) (lf 16375832692) (lf 7718215763) (lf 7718215763)) (node (lf 1103514964915290292) (lf 140751448506424) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95117487743109) (lf 6641584550441164013584) (lf 95117487743109) (lf 95117487743109)) (node (lf 335889) (lf 1135002771930923054) (lf 335889) (lf 335889)) (node (lf 778333) (lf 1130538761970434152) (lf 778333) (lf 778333)) (lf 3482023)) (node (node (lf 14295408787) (lf 954842291477528592) (lf 14295408787) (lf 14295408787)) (node (lf 1564861) (lf 963875879145439286) (lf 1564861) (lf 1564861)) (node (lf 141302345474257) (lf 78074720927756) (lf 141302345474257) (lf 141302345474257)) (lf 3547567)) (node (node (lf 29140078370853) (lf 1134993975838048286) (lf 29140078370853) (lf 29140078370853)) (node (lf 15302557900) (lf 1130512367248523272) (lf 15302557900) (lf 15302557900)) (node (lf 16040960235) (lf 129754720993336) (lf 16040960235) (lf 16040960235)) (lf 774708755769425936))) (node (node (node (lf 9597689991) (lf 117653516083254) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 864785690750533676) (lf 7315234853) (lf 7315234853)) (node (lf 16443416787) (lf 1098969578946330662) (lf 16443416787) (lf 16443416787)) (node (lf 7986815065) (lf 8707836089169320017990) (lf 7986815065) (lf 7986815065))) (node (node (lf 43432789794823) (lf 774698305979777040) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987297813) (lf 7896125293534955274286) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056403) (lf 90169080578056) (lf 2056403) (lf 2056403)) (lf 3178773)) (node (node (lf 14429708439) (lf 7895963155152276619294) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 1008922871206674486) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 130851414065166) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 88858040197222780681601030) (lf 774711498508697640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 126458200121478) (lf 972862741059141644) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104127590605) (lf 2097360) (lf 139104127590605) (lf 139104127590605)) (lf 1134996725959720976))) (node (node (node (lf 9740205152083120300038) (lf 117653516124227) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 94563235069996) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 972886381565771846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436585662906428) (lf 1071984268622545000) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 783713206178758790) (lf 810727102596153360) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 98961281433652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305045) (lf 9002749773083725561864) (lf 15101305045) (lf 15101305045)) (lf 3522847)) (node (node (lf 118757323341960) (lf 783713201413275678) (lf 118757323341960) (lf 118757323341960)) (node (lf 16980091053) (lf 954868679756595264) (lf 16980091053) (lf 16980091053)) (node (lf 2007269) (lf 13959872534) (lf 2007269) (lf 2007269)) (lf 3514795)) (node (node (lf 3825541159) (lf 810740295527727144) (lf 3825541159) (lf 3825541159)) (node (lf 1495254455082893324) (lf 1130534357884059662) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 131407344877742) (lf 135256305746036) (lf 131407344877742) (lf 131407344877742)) (lf 783718697226534947)))) (node (node (node (node (lf 1335443) (lf 954857689941966892) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 963862685005971496) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920488879339946054) (lf 16845684774) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389566517) (lf 1153022670817132582) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 6641539514444890226704) (lf 1155085) (lf 1155085)) (node (lf 385065) (lf 7527082325669036064814) (lf 385065) (lf 385065)) (node (lf 48934106603593) (lf 138005219770486) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248813248) (lf 9076870068527682142312) (lf 17248813248) (lf 17248813248))) (node (node (lf 12013723795) (lf 8265006115321614434320) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 963869282075787316) (lf 3825639465) (lf 3825639465)) (node (lf 123160269340830) (lf 140751448113160) (lf 123160269340830) (lf 123160269340830)) (lf 3359031)) (node (node (lf 999903581552459926) (lf 1134993975837900830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 1135019264605536332) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 101166210285606) (lf 15503777959) (lf 15503777959)) (lf 3506557))) (node (node (node (lf 1351813) (lf 954862087988478004) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 7895990184446622285868) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 747687708499165220) (lf 16309199059) (lf 16309199059)) (node (lf 974935) (lf 9003056044246666379320) (lf 974935) (lf 974935))) (node (node (lf 774698310208405636) (lf 7527028265980833103888) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 7822284274044454305838) (lf 3557187603) (lf 3557187603)) (node (lf 680011) (lf 1130537662861443182) (lf 680011) (lf 680011)) (lf 3178761)) (node (node (lf 117110136283269) (lf 8265096187314162008080) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056381) (lf 5235081270) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 118756651761676) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342663)) (node (node (lf 99517413531813) (lf 9298077834343338311710) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554316932) (lf 1130534357481406472) (lf 125358554316932) (lf 125358554316932)) (node (lf 9224444023324234301610) (lf 17181376568) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 89619861782544))) (node (node (node (lf 10134610055) (lf 138549404860470) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 954857684640120876) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443482325) (lf 114361558589496) (lf 16443482325) (lf 16443482325)) (node (lf 7852597305) (lf 1153040265150922822) (lf 7852597305) (lf 7852597305))) (node (node (lf 87420906365067) (lf 9297933711458680799248) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593222676) (lf 963865983540903982) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956932425629850) (lf 13959757832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277079)) (node (node (lf 963857191810515078) (lf 774706000950558750) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 1135030259721961526) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 6125057700878335901710) (lf 1990819) (lf 1990819)) (lf 3424599)) (node (node (lf 127005338443943) (lf 7822194198753371848744) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 1130537656284774412) (lf 57730333745161) (lf 57730333745161)) (node (lf 1135037413930598604) (lf 134154915053656) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 783715955963707422))) (node (node (node (lf 11342520455) (lf 954875282128011340) (lf 11342520455) (lf 11342520455)) (node (lf 61026049777679) (lf 1135001672419442732) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804250415303) (lf 1071965573368102982) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 140753327751276) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1140973577) (lf 7896017190651223769104) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508503) (lf 1135006070465806388) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353237) (lf 936839991085285384) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 118759605043336) (lf 8264925058224903012382) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362592287) (lf 7896161332227578953792) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 7305658333195195957270) (lf 7047274567) (lf 7047274567)) (lf 3375473)) (node (node (lf 57728185999399) (lf 9297969753449839362088) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323595) (lf 1130534358286712852) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 7969741127546529169444) (lf 131407344877742) (lf 131407344877742)) (lf 92369915920424)))) (node (node (node (node (lf 2483101701) (lf 95668450803758) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 9298077839840896450600) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879339913230) (lf 1704091) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664576181) (lf 1153040263003439142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167521805) (lf 7526983229984559317008) (lf 5167521805) (lf 5167521805)) (node (lf 4362444841) (lf 8264952088618760306734) (lf 4362444841) (lf 4362444841)) (node (lf 6510288981) (lf 1130538760896692312) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 1153056760107286632) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 963849490866438160) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 8265096207105371308084) (lf 12416622761) (lf 12416622761)) (node (lf 193520556818524) (lf 1153040260990173192) (lf 193520556818524) (lf 193520556818524)) (lf 3473723)) (node (node (lf 319523) (lf 7822284265248361283614) (lf 319523) (lf 319523)) (node (lf 140750441922744) (lf 1135023662652096590) (lf 140750441922744) (lf 140750441922744)) (node (lf 860201) (lf 129753513033766) (lf 860201) (lf 860201)) (lf 3408255))) (node (node (node (lf 2617319431) (lf 105557411676195) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 7084360466799689891884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089988771796639890) (lf 1071946881670430756) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805928259798) (lf 9076897063737167347768) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 918828891648401540) (lf 8264898028930557345808) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308920467) (lf 918829986596061230) (lf 16308920467) (lf 16308920467)) (node (lf 1810635) (lf 140753998405750) (lf 1810635) (lf 1810635)) (lf 3178765)) (node (node (lf 47830836371475) (lf 9298167898639304491024) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056383) (lf 954875276826345526) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 936838891842076684) (lf 843877) (lf 843877)) (lf 3391821)) (node (node (lf 99517413499013) (lf 1134993975838097438) (lf 99517413499013) (lf 99517413499013)) (node (lf 43435608825863) (lf 698136016963354636) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693645) (lf 129755660517446) (lf 7315693645) (lf 7315693645)) (lf 89619861930000))) (node (node (node (lf 13355901063) (lf 105558351306816) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 864785691287486508) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 1130531062167699512) (lf 1761367) (lf 1761367)) (node (lf 1693418338862694456) (lf 1153049061244076102) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 96217938927759) (lf 783705504831881232) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 8265096203806836424750) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389402717) (lf 130851011411976) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 12416376969) (lf 774706002561171486) (lf 12416376969) (lf 12416376969)) (node (lf 499757) (lf 963875879145504832) (lf 499757) (lf 499757)) (node (lf 7852564517) (lf 1153056754067488782) (lf 7852564517) (lf 7852564517)) (lf 3490139)) (node (node (lf 8486285992611741450374) (lf 6641611585233067819048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 738675560569667598) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413527748780) (lf 134155988795496) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 918823944785068062))) (node (node (node (lf 11342585993) (lf 116553870327875) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 954857684640317484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211661586583) (lf 1130538759688732742) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 8707908156658962727000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 114908697059465) (lf 79169669480464) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633159703) (lf 7822284277342989189172) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338127) (lf 1153012773199069192) (lf 6510338127) (lf 6510338127)) (lf 3260711)) (node (node (lf 156134677839884) (lf 810734799177547806) (lf 156134677839884) (lf 156134677839884)) (node (lf 516151) (lf 9298122889031309770816) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 8560262110191096102934) (lf 7986798663) (lf 7986798663)) (lf 3252619)) (node (node (lf 7046766629) (lf 963862685005824040) (lf 7046766629) (lf 7046766629)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 893033) (lf 1153012775078117412) (lf 893033) (lf 893033)) (lf 1008898686447255592))))))
set_option maxRecDepth 524288 in
private def p26617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30843278c248deb1b0c37a4f8b9a6a03d46a54f898c4a19f27c3c197071617ca05fc3df09ba0fb205dc0bb000e02fa7c2c38101a2063a30ec6210c3a1562395c6370d05171e1b085c70ce10fce3b6876f0e55065e0bc819687df0fbc25983f28dd311c43ab86e88cff13e433f43a18cca19f433f86050ad215621cfc3a1065e0e7a7c1c03507611a8621e800f091612242c983ca8d3f000c350869e890b017c2424f818a3e3dfe3448f7d9d6e1d92242c4850b260f3a7bdc565075d3de60d3821703c13dde2ad81b288af113c22b84d69eeb162c0f04f73834a00dc00c4f71886a135a5f7c23504b91b463c586d097db2fbc5f684d69edf15cc01b83b29edb1e2c3794f6b8c0a191223cc47907913da62c483ca93cb044c1a6409582fa0252372c9e50dc93d9e2c78f658b2e0a027b1c1b900311ace377851f0d661dc27b0c4ed09c22a427afc5030a1a2a0a7aec01302ad3d4e7a986e49da3178414246eb8d5e1baa3a4ced10e913d6e2d785ec9eb3165c1e54f578b2a07827aac1a703c53d4e3ce87649ea304bc09980189e9f06e412e4f4d846a0a127a5cf2f0a3d3d262cb83ce9e8f069c2cb81e28d871dfc3614f4586d20e723a2c79d0e891b4e3ba86d29e87181431447158d661c527a0c6650cfd3cfe2cb81e08ea71e743a94f3d8db61d9a357c6af0e913cbe76187669da71d4c4f2c79d0f191d663b787588eaf1ab43ab48b586ce3c5a36ec7110f0a1b722fac17902fa039a0ccc4230bea0664769868d1da622d446f82af055227947918a30916b0e0c2f3829d052e246c49188b50a163acc7974ed39e7a3b4c4864f3d85620a6c46f4f398c2e0d743374f378e221e143c94f298d5a1c641814f018b1a17b277ec23505013bd62c385a28ba708d42e981bb04bd3b6e31c8dea942b158c315854f0b4523be2a286408b5716ac32a86571b5516ae6d686591ba116a62d485450b551ac66d98dd70cb6377a0cccedb0d1a17d4211852903321ac4477479b8a9e154c2f646b58a8a151c2f646b18d62246c15782a91e511ac63588ef512460aa453b46b186b60d9c11a8397060a0c8450a84ed1e0a185c3c687930f2e1ad435686b10f361c443708185012e09740d682d106523be62858eca9def3aac3cb4ef59e0a1e3435a879b1e6e05e4780819691df23bc5838b0d0a1617942768363055229041b38aeb06fe1a243cd86b50db21e3475ac1850ce2025c2dc8f168ff71634320419988463b6c346819906c60d7c53b84071429066676d83650bea06641cb47778f361e743bb419989e214a429884230bea3b6c346831b0ff63ce450a8ee50f1a1ad43cd81991e6d285677b89228333179428581790332030475a8ef7055e3b944fd878d06fe1ad43cd86888ff70d9477a8179032e06640708efd01823ad477b86151e72142c2f282af0ff627ec50a837f07561a2400c879f02321aac77c4f3b8b0a16a277bc2af14353bd677a8923171226bc77b8ebc9deb3ce477a8f311e6d3ce648d82af14253bd627686710b723bcc79b879b0d6a1b640c280971e2e256c75e8ef511953cde2f2850b1e4e1a2431c8f35870a263a3bdc6af0ef53bce1af8ef29e671a1c798ceb70f193cbe34488ef1e5b1e7c795cec31e093c067808f269e5329bc7918a129e4f142c2f286829e4b0d9c1cb4f0586b63c12791c3671e430c841cb4eb1863a3ac2780c6370c72053c59c4eb59236248c28585e51d6a1a0c31c88fe9d6b0d8c75a85b90b86232c1b384051e2d3bb60d481ab06993b6e34885f5084614a4776890d1db605e40cb819901c2038c42c86650552297c1b785d5046a097c78b834d005e045c00c4eed86aa108c78c8eed055a0ac478083151e3f142c78ec3790bca3c6e78983909e330ac448d4f17846a098a78ac639166d3c4e75686889e2319343258daa9e1f0f9426b4f0d86660a02785c66506de17543404f098c9619246e84f07809e020400380e69e0b13b430b866e9e073bac1c84f01884623bc20388b48e071ca436dc7910db5101e1b58235036e3bfc203825e8d3b1a7438182329dff06dc1b5825c9dfb038c0cc470f8f221c3a223c499085a111a77dc42d08e13bc616c8ef09df313b436d878f030619bc08f861308b93bde5c480c5135d3bd64ad80c514dd3bce27685c30ce13bc611a836b06993bbe27681829ddb0a9c15888ca9dd73b0c3944ee99236034444e4ee7856a0c0a772c4ed0cdd3b8e09a81769dc3158c2d14edf8ade0ed276ec6f10df31e2437c45f5884617d448d83710bca142c344879b0d6a1c9c76e8387121a23fc187835507213b7648d88df053624341c4889d1dab034475e45f585623b522f9c5f30a9a17d276aced51db60e1c76e4ed583120e2476a4edd9dba0a744b74edd81da0a745604edb96b62664076c0c51d7903ae075800d01d91cb6359872c9db3179c31c86849daf179428586390d053b564cc838b1da70a745584ed18efa1e8a384c77d0e113b3e2f38ecd8a1e1a22765c5e50d113b2608880189d8f05e40cc4ec5886a1172761c7910f1d3b063938ebf8f3a1b9275ec50d0bca0e143448ebb831e3ae63d286ed8ede1bb275bc79d0f353ad63cd87a30d6a1abc3c687490ce212cc20e4eb386363ac61b283969d5f0dac12f4ead8f361e743934eab8d621b82754c4ff0a3d3a9e27083550305148e28183770319148629184af0a41) (q (ReplayFast.packedGroup 6 0xbcc4ff504d8af207e40e85023807e07e4811502184fa16447aa473380964082046c2570b660232023c047201609c4399504b88b60eda11fc54d0bad0236046823ea0931614823c5610b4919e62798678a08b16bc7f2504384da0742365c6cb01a94106015903f8aca0eca81ec389032540ae56b8145154d3dae2c38f6a8413082470081f31be91b2e36586a29fff131c29a4fed8dde12e27f0c51303293f76041869e9f13116c76f4f7780aa0f22718c3e5012930ee61c8c3b09ad1e76188831712f51e46022826d0af207423c5c58f079d1e267f58ff08f0b15842d1477f8ad60eca3bec6b518611dce3cd902a8edf1e7c7618ef28edb144c76347638b0a3d6a104c20903de37e23b0c6d300051d7e2ca86408d6301147ee45ab8b561ac23aec03f1fd91d6e0268ffe8e9b0e8c7f047438c9238c23a0c19d1eed1cbe3328f888e57141c39541b1833a06c20dac19d0369073e0cf81ce87870e8c1e141d1833e07421e2c3a307891bbe39786ee8dc71cbc37147078ede1c1a39fc76f0ed91c963b787428d531c9435446a78ec61a9a39ac7630e691b363b186cc8d8b1d8c36240898efa022239dc77d0e811ce63be873a8e3f1e1439c47118f0a1c42382c7910e091af63c886bc8e3b1e4439f470b8f3a1c2a38bc79d0e2d1a963bf86a485731e2c15c46c18f161b0234dc7890d35150e3b9854289731d8425c470b8eb612e2383c75f09711c163ae84b888671d34219432d8e3e0cb235ec71d06590ae638582b884671c1c11946a58e0a08ca044c6bd0111000e35280028d471a8c001469b8d36000a353c6a700051aa63548002a077163c1e3500b808e402a7eac4a51fa93fc60268ff08aff0f4c2bf4fcf834a3f3a0d9c55d036519fe332867e9f0b14347c25039870e3c9223cc05f08f104760bd811c8c23199c308423f835208fa0efc1a703bd07760d381dc839306940e441c7834a071a0e1c1a5038507160d281c483b7069c0ed45b78cd216da33ec6650cf919ee332867a8cf3199433c42c183560b020e0c1a5038106560bc8194833705e40cd419382f2064a340c6650d013b961b18ee4a06f01747ab4f7980ba3de27a3c0611e8d3c2e27c8f0aa06b10141d95033886a121a133c14900310986130833304cd40c608f8170a05f015423bc58f07950f3623b83cc8e4316bc2eb440b8ad6102a370c6e1065a1dbc390502d80a607860d3859103c140ae2c6863e9f0314047c05029834e16540ee4f57834e3d5a3a7c7910e9d409e161812aa0430e8c8104f4980c23d227e6c11509ad116622c8fcc83a7067c0e9502581e601aa811c01d00d9408623283c2891f067c247501f81f201aa80ec5b109ad406e7d0806888fb120c23e477580921dd280cc4f508b9405e2c4901580aa0f2a363c7890d8d404e00980ee9fe7159422a8ff28e371e7438d832ca0231624318500f8b0e169c2a48640a01b0dac1764fed833e07c47f6500b8af610541e050098c0a190279fc1a71e7d3dd60d38f748e6703543658732a00f161c2d25005866609fa10cc58b04323a32038c19f00e1400e0868146a003154400c4fff87460bfc7f08ff11fd73fac39a4ffd8ac2102e018840d07650ff620583fd09ad11f623e84d68aff01042bf4ffb834e0782746c5650b4d01c62c08e8c80df16bc2ed400180de000403845f18b0a17c27fcc6db0dcd3fde11e834c9feb067c2c082ff03a53fce01a83b49fe3067c2c181d29ef3162c7bc4fef8aca0ed27f6c26d03a115fe1d1857f08c60f0a7f5c7630e01123e13781d0891b1234262848e9eb301847ac4fe9894e3f9e21a848a9fcb18142b785589fc715bc2298f929fb70bfc7ed4d3f803e006c69f4fe18afe11b41e146bb8ec61aea1e6c59300aa0f327efc5630b4d3f6e0cf8fda9fbb067c13681d101a61bf4365c77f0d953f6e2bc804903a51dd60cf810d05e6074c0a386ff0daf1dd436b42ef80b60f2a175c2ef06620baa7ecc501070a1a1c7ebceb903193f5627785110a693cfe0308f3e9fa7053c28a848a8c6315942d1462d8c5a18c46c682011b5918c6102820d1b1118b666d8cd30406333a2efc6310a9218b22eec5df0a8e17727e8c6910a753f3e2b981c89f9b114426b4fcb8b5e17ba7e4c08b016d3f1e302862a9f8b18147e1c56f0c553f0627986909ab315142a385ee8c8f17a46ac41b3833a008c12981b28c87190c2a786469f7f175434741e3834e16540f14fbd870e3d327ddc0e9046e022c132453d89de13c41db453b8a7a12ec29d4fb98f4e1c8e196872f0e453ede18187a10e331e1438c4fb584be099c11b80b89f670e1c2f74fb18a2614d27d7c08b01713eb604580e69f5706a411b80189f3301047cc4e8d85ea074a71fc387072d0f061d183c09c6b38fc32b86551c6938fe71f865b1d193ea62c785ec9f4f0e8c02683c29c6319343258e309f4b0cd41a3825c9f47069c2c885589f431be435b4f9f843609727cec2690be523ee7ce88fb0c2a23d27cec6170c3224e27cdc06b0de71bcc3c586b89f330e8c1e0873180d61cc43c486b69f2f003c00980e69f2b192464b4751846a09fa222c4450f261e143a84f9380560ed2305c5590cce182c26b478f8b0a1692355c78f0d561d9c28e47838f26197c356c6ad0f053e463c487309f1f3e3c6ce81e71b193e3e0ff81f31b0d3e360ce81b2986316142d14c219862) (ReplayFast.packedGroup 6 0x2efe07b80f9177d17d608585f4808f020c07a8415008d478e0ff908e80df100c03751e1806604e28efc5af1f4547762b591db88060eca8ecc041040201b2800c17b02fa40028ebc56520e91bce3798068a39b473461451d5807a01a28e9c08301ea029a8e6d1cd23a317fc6124c8398d60f4c64151cd8efa47328e7c5032349400e01e9002a39b17ec61551c982f605f48e451cb9f4201aa8e4c1a5003130de2a885550bd92eae1bb839097532ea40f381fd17552ea661b81f11751471e2a8854b0b4547160bd817d100a0062397c4f706da1cba8e1c0a5030905560a981550031470628084e10e0946fe171919c8c4708ec142461f8c3e188c2ac51bd8a0246ee89e91b99efa14728dbc54f0a8a18ba8dac4e1234146ce28a814f032946c628a814f032d46be27091a11e7a14728d6c4ff235713848d091a99e7a147a8d3c0c5031e3d4c29051a5831e468e7a9851ca3430d7c04e8184a33f0e2434b51618b620f9a79bc38522c10b5e79b82d6a33b15c40e4428783aa088a141c28706760a0a8cdc07f045544e62849138a33310b438551978332109a575c315061e2baa8cac0c1032143f634390c7062a43f28c9c6370f0d1d563aa91919d8643328c7c637085a0f7c27190c50d0d463631c8b26a31714442548534a313185c30c8b8ca2d713cc8b551878bc2072c1c38280a30b137c79c5183887a0472790c3871e4146061b48f40a2ff0da48bec68d073945ee3cf8ecca2c7143c1c2863d22c545e61b2831d073545de02c81daa2eb167c74c4ecd870a3b328b9c68f073d3b3e1c08ecea2e30d640d7831705ad45be2b681c4a1f7047c87d516d870e3ac28b5c68d1e8145a62748670a2cf18e415a8fb90d0d459630681128f071e0c7725163828a1a2c8b0ceb903213b460608ed0a2bf01740ed515d9e6e0b42854c4ef2151456e3d08793217212bc33851598c7225bc87085e70d09455e2c685eea2ab070c2b8856d0d01454e18e839ea2a317cc74c514f9d6e3be22e3c4e90b8d4536195824305a10fc61ef83f08f0f10b424c84708e2b1c543c3514b80f2042a8a4c3792223141c88851478c6e45161bc8686a2871d642385141836e0aec172513f9d6e44f628090b88cbf18e432f513b8a123adc89cc38522213cce28483850c6e3ccc8665137884613c429a5131815e44c289aceb71d9714341c28ecaa267179c344513181520062897c1b7044544b621180b30baa3ffa895c4c7081d44a62b583b4a213186c88451278a1e42e26bbcd7707d5449621191238166042a890c3df07d51dde3bb8600a23f0ad4884511d83960c02884c35d2211446e2b783b2a23316440ee511780b20a1288ac6390d0e431c32e511388720472888c6370d0d443e3c68f38a21b14340688190a21709742b681c6a2130b4c38887930cdd441e190807702e9440e0db9103220b19d412f5103836e0b9a880c367218143fe21a8488a1fb186432f50fb8c260ba287cc1cd060143de15a8639039a0c0438c87a1217143d631b8639167143ce28884a90a6d10761ef841c9fff3ffc20750f189d21704877c3630ce10cb62cf865c84af095c1a682c10a920cb2876c4270a7543ae30a8617161143a61358300a1cf02cc13150e589ca3ce2871c71d07e1430e31e82b5218543861c1838512dd437e1b490c0a15f0e2c85750dd8936148275dc3851d761a1a3a5c593078d1bbe068850d0bd610743a3874b0d5e1c1437787a3032211ac34550db8e92105a86cc50b07be434a86bc5eb0d1143563cf8ec31e71434e344874908394346176834104bd433e27286150cdd433630a8ee4a1973cc433750c98cbe431e35687a08e4b1c943d250c58e0e1e92861cfb90d1543061c3839ca17f127472a50bd8a160eec31e8497085a11ba85dc63d0d0d42e61bf90b78c721a1a854c511215142d685283eca1670d6427180a5216304a40c350af81be1db2856c4ab09de14da855c321073d42a62528536a14f072c14050a58e761b7a851c07f02051d663ac87a49fe3164c80a4d778e4a1e5a67ac3e709ad333612e82390bad332e22e8553806a1dfa1e0c5690c560cb62a985d685fb017c1e442f985f20bf4026804b19950bf617c8cf50092333217cc03d007e01046bb424b805207120a0c03b01ee01a2044c19d07461ae435b8f6d0df23e447c68ff107820f0c125824305fa0be40a0832d0d3e0f840444ec980ae3b22837c58303a13e6e83780f91f35044e08982c0a1430164810501380ae404c0ab509f803e03e47cd908ea13b016c23b509b8ae640d20d8c2c90361421e2b99086836b1bcc0da507f806641fa84cc5151d8d425e00281c6a12b00b409c509380ba3fea848c0310761423e2ad906ea11b15cc01b83b6a1171ca41c850898aa6151c3175025803600ec8125087806e0ed2842c3f509ad420e2028faea103159481a4f89806a3e2281ac03120693dd62af906e8afb084c7ba448f8afa123a83fc21d0ace0b7616e81c6a0fb01847b445b787c616da83dc58905dd41e60358fa103a141de0f285a8a0eb162c2d350738d3641c635f80a6a0df008c1268f8ca0db15c40e3506b8976122a834c5450389419e1b58f16a0cb04d4762506382960472830c5670389417e1c38eb2a0bb131429a505b8ae6071a82cc367072e415e19d8262a0ab15cc0e241c180520702829c055010141460158080a09f))) (q (q (ReplayFast.packedGroup 6 0x7646218c031fb631f20ecc5f5008e015c02c8277188e30143ad8c94833f17d402c803904d2067c6398c4303b241320cfc5f500722f740cf8bd11892006c2c19078833f17d401c8bdd033d07662fa803917ba1c0435d806b00362f0a0cfcbcd188e006c8e5904c81a7321c1ea8c6a808f018402380d318520a2463540d380c217d401c800517ba09dc06983d50aee067c0ec801b00d63e6435b8f9109aa01741e18bda89ab17d402e8c29082a0f0c3648c0a878715dc01c83c308be1d343608643192907660ec8c28833f17d40028c29033e006c0ecd1dd1799067e19e834704fe01942fa806307aa00e45ee82771852135426584c309a201ac35b86f9033e2f842478bed03b22fcc2c68fca83b301ac35b86f90afe01c45f4816317c5067e1ea85f500722f7413b806b0d6e1be419e834704fe09dc1ea87910be62f1a0cec5830eb9034e2fa8c29000a2f92037cf5b1851011e03085f500722f7413b8c29068e0cf40bc8fa5211e2f2c03586b90d6e3db47c8819f0746011c134827f050a01740ea806f187a2f445f58c09033a3e6c12680830d3e14fc4a0813f078501be1d18bdd0bea00e413b908f00d61adc3638f911f4a15dc1e1806f17be2f145fd808301a604fc0a287f50d3501be2fa803904ee30a484f806f1799067e6398bb10e8230e2023c5f5033e019411381d917ba00e413b908f185201845e5806b0d6e3e440238bf512e2427c5e94bf59f9630a2023c5f500ca089c0ec805d17ba00e413b908f185201845e5806b0d6e3e440088c3d17a22fac6048f9b008e1d342af8ca7195a41146544bcb9f4a17d40028bcb07aa2f968ee8c86979731cc635806f23d125c65ef900b187d067e0328bdd04ee46fc7d28bdd00ca040c5e5406197ba17d40328277068e0cf4030805b04fe067c7d2822712e204144568bcb852222aa4b8c5f50d8300148ee8c28833f067c1448c28833f17d4030805b00be00e45ee8be704ee30145e68c470036020c136819f0d6e47520e7c05f00b62f9c6028bcd188e1b0400d808304da073a360d025178518467a586708513100c7b742779852079483b827719221b0414485f500c2079483b82770d820a242fa8c9100b201741a384cb067a13441058c7318122fac5e5861112e20a146538491195a09c48fa4bcb98e6105465386c98b223d6a360c20b03fa30f213bc277174d18462d7907703ca0d0c2688c911796082c0fe8c7317d630f402080f70ada0a242fa8bd1000a006c0418fa3038e071416f82410c2240a413480d50d921b048e983e91edd2f2e1058c5c851300bc1444971868e0cf481491171ead0a262b6825b038909de1448c1500a609dc5fa8bca851309dc0f78c1884ef07940b5827705123d5c83a8c20851309dc0f28d3f051201e48009046851347dc040427782be05ac0f2804f00a6015469f84cb09a212241a3833d0ac24124803828917fa30544b88be518fa31dc637827705fe119c5554971985605e44b88be917e6119417f8aab180f17ac5a3497184ee1054815897097fb132c1a3833d051213442448c0717b62ff46018c0b1822118c13b8c56a3ef009c2fa4c4b82f605f462551f588da2b5a0e7c19f0d6d05060f8826d05e605047d081ce9dbb3b747c640bb868e0cd40be80b9017600bc12f51f382f605f40d38061003115060f5806a833f067c36386f903a2073c0698541027a1a6a8f2c4a9078d476e287818ea39b001407751c980b203ba877cc8d091e311a810c4ed21dd3f7e76083909ee713b43384d3f984a07cc60a4c9183e2082c62447618ec204aa62bc41515ad2f762fa8bc301ea03e45ee804f174d17d68e685f51876307a625c54b003130ee2b5802b23b52f4e2fe8bd297eb00a48e44bcb982607ec60c4bb189aa132c26184d11796093461d45f18b5e17c2379c17b02fa00ac00c45f5868e0cf40be8179189647cc5d88c6b23ca408464685f50502311c077826f020a2f9c20a88e08beb312c5d891f318d601048fa91e5179a34fc643834702f60cd40be81a71ee617d412e8d8b049a324410b86f3006a0062379cc5717ea06c637981b09923362c1268c6b1ee6162c26584d119223de47ab8491180a325423689d89923362c12683350686315c7ef8c9105ce273616589cc8beb312c69f8c870b1640841a3833d0426077c2fa82849ee705ec0be81fd1ee6362a810cc4b1a7e408464351f582f605f47b9908ea0eb158483a51f39a7e3da4612501b807e406c24751bf820622b2625cd3f1896309262ec20718b9312e8e68347066a15848df825d0b4640040dc85a8978f2f1c6258c43008e2f828dfd1bf239947c619a833d072d47ae8f5829b052223228f7c4e1226b3aa489a8764a3d7230c15388dca37f158420185db0a9a18c237ac6f5014d423e00f801b17891cc601991be8aff0104398857ea0431d8c8e64d3fa39a0d1c0bd833502fa47ac69f8f7304ba01ba69fcbb102fa05ec8108f7323d6082c1ea8bcd1a7e362c635908f213a1bdc5f386bb02813d961a3833d02fa05e40778f6505dd47b635c8068a3d717f461551e98bfa31da810d02102fa05ec7b95021983e47341a3833504ba17f48108bd300df15ac03750218bfa2e9c10591e92042010484f8c12a3d311dc61551e78806114c1d750218416135426584c309a230ec84f85fd007e00ec63b8c4320422f928f2c0f91799) (ReplayFast.packedGroup 6 0xe142878fd71d9947de2f28deca3eb34a40ff8cf0a3e718dc5a9514f86fe453a8b4c79f1e970d8c7a54c77856245a418e831f18ed357e6af80f71a593d5e1b18f56a3d31e6433951e7832e015c76351d98f1a3adc4b851cb86d6470e347839c8dcb1b9433651bf8c520b9a8d3c63917c945a61589168a2d71a4c6ed516986d60e5c8abc29d1575453608f82e4a267161c32040e5809e020400380e4a25b04d42538170a25710fc26b51178a120e144b881451fad445688a820103ea361a88accd103d2333a889d11303ee07d466d51139b3a08346684eb993d628044a8837b1d7143ee347839a8bf3374c6ea85f91ba137ce31c8df2a1df0e0475c508f85622e04847831b055e28a286bc02704b9423e84782b1170240e4514829515cd42ee1c48396a05b0a14816827ea13f014c7fd508fa11e2e864e48b570c722f940628ba0a11f0ac45c083891d6541de115822500a6078a75cc5e718e63ae476650758a0e2fa2837c3570cdd419e3198bc2a0ab179c2f98deca09b025c77f427584ea1a127e7cfcf0309412e2858ad8a08b288431c850b0d0d410e0a78170a05704d4175502586da440a811cff908293ed609d816c8a7f3ed429f813105c9406e1aa8414a017142c86b500194023b5c5104ffd809e015c0b74fdb82c6065a7e7c4af0d0d3e9661c87a69f373cfc2464c1f92ca3d7c60f4f99988e2a0a77dc3791df53b467668ed123b53d5e27686711dee11a27a5cec30db613b42348671012e16e48334f35897644aa639c50f18e53bee3c687991de3237c61c4267829a099a774c04f01013b060a491129c5f05dc0b88051010109d619582750601386e27683631c6a060a654c0e3195135f60df813105d50bce70d8d7d05e638ba75dc0c516e538d677b8ee49c673b1c0458c6a9a7f18a41744c83932a2d2428689951906063a0c5cec10315332618c830f1401331e5ea82ea983f259460f8a82995b0d0419982e69953038400c4ca785ce0ba464ac033038932462e18a7c991b0aec00c4c8787e22dca63ec28118fa0a12641cb49018a265260fc377183d31f602c8ffa98ef2aec14a8a0e98e7030c0c746458a921514322426584ca0bb261fc36b187d31be20a8a1c98d7065c763805701d131762148dce98af014c0ed4c49846a0dac0008ef104b9311e062850d031d310e0df8260987f097c16cc2d9069930f611c85b698731cb41c84c2186ee063a60fc0c5031d30660a28509031930562e09168982313b48d04c0b9de613b477b91a084cb0d041324c09846a097a602c1fd1f35300e1bf911497fb07c480d4141807e05025fdc4ff234d2fd61e991d897e70d648a64bed83fe427a5f5c4f322592fa61c191328cff13f433f4be7803a47525f2c50f1d752f8e1eb9022808b01148214433874e10ca15cc1a3057108ce0d082328d3b068434e46a583421a925e5c35f17952f0e2878bc292e30dfc4b8446986c611a25f0c04d20dd1e460f9879097bf0e243b64bdb9c6a1924328864f1c650b8e2b782e297ab00dc82a4bd386d245aa5e8c0371f9d2f3e1c491b0979b137428f4bcb89d6470a5e4c513095614da5e3c4eb07221c0c8e14bc59ede102c12e4bc3870a1a1a5e0c36309da1b6c761818321f63b925d8c36d026a189417449718a0e42ea46fc50f1d7e3adc0c682f70d0d105627584148feb140428e47858eca14723b1c4fd0ec3138428e46e98dd206323aec33b065e097a3adc08300421d823a6c5030a3e3e043b285e11d7e3ef4060818e8d930dfc79a46c78a3a1b067be86868cff125477d457f87be138c25c453f86820cc40db825e89ab0d5c867446989da061222dc5d50cfd105604f8184881311a438243fb87f6102426b43c3807e413212cc56d04b20712171c035209509de66481e7198d076633a85310d1d073e2b591e681a71794553406f800a0f2a032c3210445018605985d6807302040b58224800300045d38039183d011e77488de807330ec61440019852000426a8c2900021d8c61481d9008e018403280d300de09bc01c40d3a3ba311a032d1dd190500e661481d900c201bc1a3833d05020004032827701a6102c7f985f517ba00e40e7810500ae43bc38086bb05c6006c00e8bc085c7475460241cf82f203ac4708be7082a31aa069cc2903b24772037d1dd1919018661480d30001011e61481d923ba011c0008ffd1851011e02381d904ee17d45ee803918d647cc0e7404783b200040bd806100360074023908f17823fcc83f8bcf17920f0c09c82e300dd0f0e000804700c2006c00e8bc11fe62f3c847907f1792116c037c65917a9011e030801f182630a40ec817d008d01860ec8c2923ba01bc02081d904ee0f0c29f806100d61adc7c88be72016323229fc1a702f605f402c8018878701041a3833d02f20a041e180eb01e201ac35b86f90a7d0f0e5f383c3188d01be000858500dd14fe615848f182913562c58784878700fc0e580f700d61adc37c90ee83b3001401885f4833f00147b440d38b121e12030c0f717cd0006000840b1851011e206825b0179000602380010bea0d1c19e8059050200140328c2902f203ac8ee810a800317d43608c290b5e17d4023805700b2018413b80d3033e00046398c4918121d6c8ab8cac800301840698bdd04ee076438086bb0001076613b8061008e034c0cf8c290b5e17d402b805922ae)) (q (ReplayFast.packedGroup 6 0x3f3a941cba10f0648d61b38f209f33302433d8f41037618247cc51cb8d1e4402825c351229d2e865d08f2b853a472a777c50724692e8679587831dde14fc5d0904b05322a7a825c35105322ab4183863924b61c9c75b904b2289440e15a827497430dbc5d0853f15762c0c598835b056a0c2c13a86d90e1a10545b585d51e16184c16881ad04be08b47dc91029ddf3cac29f8eef250a4a0c54f52859e560a64777ceef15754a0e573928186aa49f293fc4a708b93bbe29f8b0317020d6c7828c390f1a1e5c5bc8eb71d5641d420a8eef16fa2dac08f8435094e13d422e8fc51fa530e69308ef721c90b361b1879f0f4e0b3461c526d834a069c1124f2b8f0614fc1b3926d13ea27ac1ad83831e5628a450082b5061609d436c8ed918de1e7c2ea8f0b0d7a08b49054f2b8a7e49b44fa8a01056a0d6c4f58f0506163caa936c78324c70d9c60846dd82521b72853c5e70bca2b62795c2750f19307e1c48367073909d631c82748f070aa47958783214e29a429f8a4b06b6307c75f8727229f0de490a50a7871629a41bc853f14960d6c52d914f056a18e41c887271d6e1c5c38d9263214e0c02935c72724cf3adc888511d8c7244723c1c2a90f063cac4ed83691e41497e18a89a2a23b0dfc18582b50a1e2f0c5f291670f4203041168719223a09fa8f4c4eb07e13cae79582a923d14916094861905a5480e2c485589e573cac90150bb8c2649aa822c30f15e93e6627b862e9e5741143c1836918230c8485d4ba187060dfc55647838f062e84608878312ca296c29f8a4b06fa3cac3738f9898231e0c608926724d91e0e3c1925f248a2a4292fc7830a7e497c58182a51495497e1b1925f24fb0de4913cf2b0e52485618a8390a29f296c1838a68859b0d8c1664437887210dc1604783a44e14fc3c18321229d429e11685e1214d453e5ab8639164a0c2c90a4fc9805a3f223c1d14f0a7e292c52d861706162f3c546863b0f06127453a527b86fe18f47db8970a4b3048409286a8a29f14fc92c8af5229e2c62913d22713b549ce2b69272a4f308d478b825f24ef00bc93ac567038d49ce01481c6a4e33c144c4526f846a3ad43cf86e71da149b629f8a4b131230441c286d91d7e311c58c526b835a0b4279cc6e30f323ce2934cf051e624442933c6e30f323c12166c6db1d863bbc1668ee4a4cb48a478252639506142c3455227945214fc4fa8617244d49861ad84e70252060a884c4ed0252442292fd25914d14976394925b86e60e4275ac36309da1b6c7618eb49da30e147685173a2e63bdc60a4c1986fa306292cc6171c69495e2a2862aa4ab13b4929d0d5224d48fe36d8182a0b700dc82d45638ac618aa189d23f15ea0c4c598523f86120c3458146dd8dba0b4a673c4ed06c6339c234520b84c6097c017906ca3e718e48f9453f8a7e482c91f5209a4121c9a905c53f24160c6c9125251a24e26f2927c3791df1329e1b68ca70d010a16142828100b23eb246fc37f11be1b62926c50f070a0632925c36d0c4a13dc3405249870a237a8edc38523b5491e2cf8311180549161528b80a29f30448a786d8838b071401482e4a487158c314854f0b49482e905924186ca38fa67fc1f719fd48fe15882a914d148f61bc850b07223ab485c523b8bc2030414141c585ca484c0e252399df226f291bc56d0bb148d631e868a9fef19a47fb52338a9a1762918ceb724621784766523186fa3afc75b91db05f6030438d822d050948be3af8282a45b488c02e827ea4570df462342fb86fe143c5e182fb031948a68a7878ca44f38d45145225855e0aa44ed5223850a078413f4f7189ea3dc2667ccdb19a207b46675221800a03a290fc6db2341487630288ef0c51486e31c8db4a4331d642375217887a135a43dc87b003148566da8bcf0c85484e172857105d1329e173856d194d48463d2868aa41f089411580531ea948361c28c46a4170a7429f82a91471472e8e58976a4133adc5e152078f3e3b6213ac37b1d6e1c5c13a871a833714540cd52059dd63b92901c2b114d20a3c55d52018b26190276dc5e71db547a64b290ef147111c631d842d093205142384e359c6a3042679c3891d61339e37191e8840733cc673820319f5444e8898cd31b2e07e46d65045a08a0a3c14a89daa08b27ac1508a3898ef142c5b94c5d887a122261fc6970e5d1c0e38183908a7f41140db8c3f18ee0ac418f8c5d1e160bac5b5811f09d6027c8ab86df0e7614fc2dc83ee98bb31dc078853f0baa19d462e453f8a7e31dc1b5845b187e1a5a374c5090dd114fe82280f1063e06dc1b5853ea3ff1a5c7a051fd8cba110c33050d38a16434a881d00b16e5438e027805304fd411661f8eb985620abc5074c49862218e46da86410b0e16546d681f31b2d30fe1b58c77187e0c6c1cb831b06d60ce419d9103073d30fe63b86651d7247ec1c38235187e16e42ea8c49012e0abc5008a1d06fe288482283df0f3e13ac8714c3f8cca0dac61f825f09860b7c34051fb855e0a744f54ed986f63b628fcc3b7211a00c412e4eb9a0720dac85d8eb8a39703b456c4eb9855e3ae28abc09f030131de1588c7722ae0e1c1c58ebb93462cc431c8ebb17c945ce1b18414a2af0ac43529156a2d30d8c77746a5863a45ca351c6a50d45423e2f28b7298ef0ac48e58c77211e45a41bf8b30a2d32dcc8b48ef89faf) (ReplayFast.packedGroup 6 0x98a044c04d01111d361c2874ca1870dfc861516786fe459a377c3850ddd184626f8610a1fb0de487e52d586fe2a82381c3550e054b4e2808f7f9efe1472968c2e71f120b92967c3610cdd4b361af8184a597003400280bca59346f452747038e060612700c12d1c014b1e2b783b6a58b114c17445c79dee171a961c6db08d2025c1b5826306822f02674cce90a3d34be28191a899db1d9c28f4cc599da331407c8d2ea06f40dc2434df99bf2352a960c20503d6386295fc4cd097e117295ec36d0d011b06360851ea57714048a252b993ba0a9446052b786720cbc1735295834a4a5295ac3791f0122668de8898a56710e40ab4bc786be2f1a958c097255f0d540c252958352097a6fbc4dd09b62b324a0d29512820aac6fb494192822242956c5b90001380621e8e00a55736a46e4820d19ad4aa67b783af1f0615bc17552a782761222946c4df09b62dea895c7ed054a1fe2363c5010d8d0aee15d8345057a44aa8d1c45d0c4e0eca868c3551755418e09d82da9beb06946fa4e419c821ec414687ae9c830a9414c88049c3b128c5af4e0581620062700c2bb20c537e607b8cd69bef224c14f929494174a345054df5834e088a68cc6db179534367208e6707aa3432680c36b21a133e62b583ae99db03dc07a8cc299d33d4c0c642db8a06468c0c642d980523ba2101c2db05b107de52791af11f907a60f481f719d207b4102820283ef07a410681f7040533a667481f91be907a66768cf903d208041014cf99c2607ac6804ced9c0237e40fa8cec99d7346467581ed040a33e2675cceb03f237da68cce051a3207ac70e4d359a6a03e466b52a586820ccc176443f8a9e10fa951c2bb025a04724a0c2a512814a8660c88fc991b3bb4646834c9b4309c41368da0923b127c251891ca53f153c2a28628a37f06940d585570a9646fa94ec4d506ae3c0a94dc503031d4a662818377252f147c7a9818ea52b25244ac82a111354a4e0f98be0a4270dcc18050f98946127c5ae437b86f643e28d2c50306ee469269fd2131a7d4a4639f8520a51f0d4c1ab88d6a51b28441b089d09417282c8678a10a517003c0028138a51301fc08450f7861243da7b9c29113d51c4e1b186db1d8611a47b980970e251b7630c86dca50f2fa47988c14a50b3cc43384d418c263502941c2b51be52f8e1e18fa117c52c7e2b8862a8f072c7c3c18b24963f185c58f527d8ada0722189c313140227d41838a0ea443001c91040e7800e0014073527b85820d32938c5a30449183608b860d0581357e28580c71abd42c61ad84e7216149be0ed8c5700ba05b2887c63914013aee75d910ea4bf47647795251828a49ea913c151009e05d2912c309070643da8fdc5a91bc540061b3838724dd3ae680080e181c23ae2800d00101c244048fd51cb86b64472822c1ed1a1d3bbe1bf8eee98e70e0c63946eb8dd6107258fc615163d408e2f28a82a0034894070c1e501c13e661a882d29e372a7c1838aac9dd70d5c3384ebb86ba440a305c5930c1537ce11783590d79357e2f5841c8ce70d743394d41823e0b4a648c5f30b31320e6418b9b0b8a2a42641c5c11921116e1b7845a816b06e405a4c6fa046311a5d1c36f06992e861ad92268dbb0d6c36e926090cf004c00780e885e716e417947838c322e8a389c5b904c11826304862a8ba70d8c8b940b5816a097212bc60f087a0b02070cba101c2095c29f89f506b61e0c11a85b718de1b6475b90008b6f0dbc2ea920b1e150bce905867a84af0384514853f13ea0d6c12b927d141d095e3c191cb174103865d087830a7e4a0c07082570b5e3aec179898915ea0d542db925a85e70de41a883910e4e1ca436d8eb71d7e10541798c4724a2320a179c36f046a26d42ea8f0b1812098c30981ad012e1c4a12bd28301c214fc17983850b5e095c5928b0315ea0d8c1c885b79d5a449a12bc53f0b5e0bcc1c285b706a20e4439387291d7e3adc36d8bc30c72095a2dbcb8124aa2cc22d7c5af208a2c0a2d7c31506162cc2179c9891346497c4e4835b06f20e44775927084af265412b80f523b50afe1bc8f1a84af11a45ab40e18f064a0c070836f0d2a06ee078842b1b9d038e8d8864281c31e0c5d0823501c23c5c1c5817925061a5c12b86650baa172c1a680e3046a09740dc81a5071605e40788ca9250a10a415f81171a8206ec07c82f30436345a12bc783174208d40708f17071616bc3c18ba125061a5c11a80e104ba06e40d2838b02f232a415f81bb250e3bf20ddc1bb034a03c410885b70852350407c8d1681c305e45d0838b0f0608d40708665069a4a0c29f869708b63e642e580e301e200c47d740e1a5062e841c58783046a038460485af181214fc0bc838b0d26219c11a8257250a174c05a85cd19520afc2db85591dfa16346f940e18f062e849418693071608d40708f4d04fe08443cd87fb250a18e46af40e18f0606e45d0928301e205e41c58867046a03846548efd057e4a1e3fd92830d2637cc942c2b11661038e7a680e304fd16be7a6827f0b5e038e0eb85ec81c3038c070838b02f208d40dd81b90172006415f85b690cf0ac44334257871605e40788faf085200240dc8c9904ae30222dbc23503ae09f42ac85cd0b6d0afe33382bf06993f3e009800901713b4675f8eb71da11c4e1ad899506fe0ad4185863905a21c343898eb71d56)))) (q (q (q (ReplayFast.packedGroup 6 0x2ece04f90b4975f18549714bad8cd61a3a59cc37907212c7e77b902095d7184c08f8e1a8bb7025c7ab40f38a8a15342ed406981e601a250cc3610b86137c338478980563b7a39ac7351ada119c6e1473588ca118c6b9460ba23611722bccda70cae37022bacdc71b920f446dc457389de14d21a2c39f072e0da4347421b8b3e167450c407189e64b92025c071043632142bc804b20b615cc62c82df1926195432583448ae7194c32d8345992e161c644421b8096086a107c1990a6d01c6025905b066e0d14107804b17aa01c42b985a9191115ce2b9804b17aa01c464b905b05be192464945738af216342c3804b17aa01c465c8c8888f30d8c781902088ab07c407c803f20f1114e0f98c1688231044385439984b630d217cc6670ebd0b7601982dc84b714c4332868e843701c45ea420fa10e1154962404b8ae6086c0258213041e317c33386650af2165417c8cae8437012c2bc859504b6195c32d8651193e086c65e425b809615e42ca820f17f2319a025c04b182d076633392008097076412d839900962ee43248bbb0cce17f43fd8bb6809711e4025425b809611e41cc84530aea0f542ff87010d7600fc6cb86690cca182c3248bd704b632d2305c39908a615d41ea803f0bfe1c0435d8d970e6a362422f86430cd219946f38bd904b7096c91b45758732012c0d28479006e15cc2ba91dd0bfe19a4269834b0992130465a8c750c1619246f345758cd2134c1a584c9098231b4649860b1f2901c601b8349066e01c223cc6670cca15d2229c03f03ca123c2298c8f08f20e62326ce331a6915d616f8b1e88f33e741e1445383ca00fc2478579006e0e64025821d0bfe114c2c691dd1965114e2ff803f091e15e423c858f08a511e61448cb288a715e41e1826919210e66025821d184d01c684d91dd04c5012e02581d90451012e038857500960cdc264833f099e06942b38bff0f12161c2c2845315d6121c23c83990c9a199c19b8665068a129c0ae8d3e95d711e45758b390c6e3302575c639198119365758b2706162be2229c1a50ace2ffc26484cf210e114c63f8bf70c9a121a229c3d308f200dc1a48337068a328c64c8ff308a6477484082e904c62f423c4c5670b4512162878f3685eb18dc3c48d8880e312142ba81d9034a2ecc2b38bff175e301c5d68583009a07941a4833f0b0e16145dd8281176e01c417a826f0e021dd439a845f0bca0f12603c6690cce1562600c6670c812ffe33486672405086e2b986670cca086a326c4530c9a31ea5fcc6650c92314c6328453253d15d623c8c68890b07642cd822885f319343298cab1936086e2298628809707640f284c9099e08a410d85790aea16142c48491009611e4660404b85f212140258bf786920cfc1408c4518f20bd45fb404b86920cfc140804b17fe313417b846d180e1dd2025c07105ea1c0439a804b181a2fde13787758c6e2aaa025c46d00961dd432985e517ee3fcc64e448586920cfc1408c411802315463182ff08da121223cc337067e0f3633283970d21086e333913283b30794108821b1902076423c8ff1079a132426785778912190a1e6c029066e0d142b990871fc6115417481c9079a11547f1857706920cdc321845f17f24c0c62c85b9196d2fe632b8c5117f21dd4607448584de2aaa23ccc810436306c3288c3283b3076423c821b03b212146408c5b03b2086c24293051901076610d81d918e2320265dcf011839316e65d8c5a98e305846388f0187a2308a638cc550cb631c265cc5fd191d32de81a82629903087c613466d8c2616e43364c618cd23ea2629c6510c9e316a0ecc21f0422086c0ec8c268af319a433381a50ae615620ecc1d90cd215e42fe8fa918c515e633484d30cce0d2c26484c1034a15e430585590b1e17f43288cb88af315b42b885ff0cae32d20ecc669196e17cc134857903b23c0462941d98cae17fc6308c7518f6196c6388c8103b231b2630d2930e021cd46c4845f0cae17fc32d86510ee6379c64f8c971982076465e45798cd219942ff86b518b231a4630868f0332175a2bbc5770af23112629c65118a54c1632d864f18cd32ee3288c9e996f17f463185ff0cae32cc65b865b193a323c0ec8cbaa607318461d8c58a5cb0da4972421580a608540405301849e3e3297fc56f1d894bf62e285c312594bee2c28591044d012e025846d07894be6667820503f2361a908c50f07063e142f586ed24214b861bc84df25c14bde24f84db0fe94bd62f38f80a4b70d842e18610a03f0c3c92d46fd8a260e240cb448389061d2a361c04523a61b0c37e4fa79a2e39ac1e98e4a9b2f006c0f8901e8a83007c2a04d898b063e9a669cd891b2e07ac66952f38f3e3b0c81052f1892a1d8a977c5030a3e3df45e152ed8a2243fa360c5010d814bae02981dea5d302cc13052e78b8a2772972c68d0cf93b1627784a51d8909961b581b704c94b8e276851b1e5e3b9280ec56b0bae19a480e4ff99ff20632970c3570fea1b1c3b387711d861cb4837864d07214b7e28c86968c4316241e345cf8b9e1884340521586a2485296ec69708b53ee61178fb917d14b6e27e849b0a394b661ad818288e718dc239509787061b1a0eec1dd03b6151484b44718a1211c28abc4eb22ad3d9684e8f6497eb007c5fa4ec1825e3b02805c38320152f262778bc8a5af0d1c00085b9066a) (ReplayFast.packedGroup 6 0x90c148881c848718e41ac830b22ce090c701482d852220b25f8c2f9070e446c5f88c0f0b720e2463a8ce70a1e4bcc85c4c0f8aae1544320838717e2170c6074ce78c2e20c263ac6170fb1313e25191bc98270d645d44c0f9bce185c31c883097e30a444174ba9845e459a17cc25b05f1169e18d926c8987154477042f985f206a40d58369069a130c00085b90d02154477082f9035206ac1b48ce685f3363c5f8836517520be42a881a7034a0c842d391151d1a3e3a2d3c54b0aae18ac2a885a70b8620f440081af181d2fc65d482f9035206ac1a681a5049e304a5d4cd8f063a363c5d4854b034e002c0d480110aae06ac63a834d0bea49ac31580fb04fe471488d8c4f04da2fc263ac54b0aae0e54315911b18ea0c843f64c75834e069463a4d8f8aa2152c6c785a3034e069483c4d8f9b1e06940d3820903ca15442a585a49b1f0be42e1880119e3471c9364ba985f22ea46c7836500ca33c42a581a70aae06943158c5f0fda093c7074cf1834e069488d9115049e33c40f88dfe9b1f0e745d4c2f9035206ac6c7834d034a069c5d48c13049e4a4a6c7c3951b1e06940d38c589b2342fc30b90b49b1f0e546fa88010b861fb262fd21f18bd353606f827e85f3000417c8eec981f069c0d285d99c1607cc6fd42f985f2158e0f285510a96069c0d285a51f1d0be61b2854b0aae06942ec82f90fe620043f6862b0c2e303a17cc365064215540d3800b0352155c0d2801524da4a142b182f9016e03ec6d78d8f1b3e379413f8d4d059609b440e4c0f981e36422ecc5d9252701943f645d980ca0d941a787f3100213b42ec86e30f32185c33945d9900213b42aa854b034a06142ec90fc80cb069c0d28064a50b155417c8557034a34e46d78d8f21fa158c40482cb1bc949ae0058011002a02dc2fa525d835206ac1b39295255a0d32928c5d506de4a5291bc38906d23bb290fc1fd03ce33f27ffc4f11ffd367697c8ccf999e36740f58d8ca41b118c6e25203860e4742900c2b5060e44228eec07f1be94746389925ca313154400883caa267141c8a287130f3d446e4048617103544563f98617100143f6128824d1b1d42fe41e8619111142d630a8836a0cb1894832509b8c722422466d2fd119a170446b4baf893e2eba84cc53f117d41e611282090fd93f7e006800501713f0e1c4917e9dcf0514185863b06fa3b9a7dccfdf03190846108909e9dbb00340028edc9f5304d47624f9d83320f247cac3bb217d3e066da8dab0c9e36b27bec5130a711db61c5876c9ec714141dd841e9e6f0e2c06f81929dbb144c13380db03293b269068f531d513ae621e8153091532ee7568b388adb08d413f8f170ada0972638c35518e132460db82350b723aba644c07f02ed318675f8f84986b0de436341d3803e07ac01f8edd03a530ce0f8848e981b01646064c2784a2029a15cc08b005a3b22034c05b0791006e01d801b00d1043e08782f105721b540a34c2389b614723add1690eb611a260ec511206514e627884230a71305e2d8808f07cd30061e5854d07cd2eee3478eb88af315e46de4a4d81fe3ba2334ca2b148a03444aa466780560ec22c6cbbb0f1915de7f8848883b3132426781d90aed158633386651f85150652380a5161d114e22985c30b82290a229cb150b8a29321e6c58b044616a212dc33f186a096c19b83cc85f315842ec425b84b63cdc61342f5807e150212dc25b18c217f4616425b85ea30d4334825b19750bd617c858d183a305c31c82f908a60bd22c6cc33180217f42c68c2c85f330d433482f904b630cc3278c228cd319a43328c8b191215ac2ec4c8b80960d2419b825d08163242644cc8b0bfe322479bcc350b52199419086909e5b17942f38ad69e07179c2f28ac09e0346248758b0c9a5f0d542708d2f03093bde131825f01163d8a73ac34106660b92702c0ab1c0915b62b691de99a3334466d81f11b39334610581f319a10c9e19383909c53047c7534e1388da36ea3fac7f50eca3adc8a34d978e5a35de1aa901e8ea718dc87e44118a0e10b426d851b0eca3adc3a98683082211ba6b8c37717f535b68d2827125a534fe8dc8be89a6b14545ec4b3986aa2ce268cc68f183d33ee2708cd299d314045f44ce799260d32669c38325e933061c38efc997b127c8de4cb98a02147a395c51b1efa1caa65bd21f0ecd082610481fb03fe079c7094cb587063ee2659c503235d32be270851e995705ac0af848c99471d9c3fa4c9f8bfa39d264ec501235d32461a48c90993707f40f381ff19f51026204841699330dfc7c04bd981be2f6264bd2851d99324e8e880009923012c12f4c8f870a4b4a0c0c11f012e0602642c35f04a20612640c04b06920cdc12f4c7f8776105a1f9c3f3072131ee68c876698f30dbc7a04c759c1e079c714444789ce18642234c7183061b6c3948b3898db0c6c1cf4c6986f20d44935914e98cf0ad4185925098cb18e418881cd1c29318e31b8f2d1785317e6fd81f119dd316e1c192d298b34454669457f8dc615fa62ac511090d314e75b924e98a31cd46b84c4d8a221222622c3892131310633286908ea30e1c3a84c1b8aba4c02607c24d19cd303613e80e8980f0e2c8d84bf98a060df46744bf78d1e373a5ecc38b1d8d2c7e58f91688b8f171c5e54bd78342068c35e4bbb9d6e402a5dcc4ed1aee40825dbc38b032d)) (q (ReplayFast.packedGroup 6 0x19ac38980610c7e1b9c197836b04fe1f640608309103a0a2a05cc2ad071e069405c835505a2155418291d105621eda2aac5510a96069c0d282b124e21eb2184c35524050b4615887ce84eb019440882750fda20dc14987af100a019440887ed09860d543ea81a706322ea45d542758aaa17b40328811063e20341848809203e1c9c75b82d100ca204480f87271d6e3afc15a85550bde09d440245ef834e130c40d42d180ca20443d78e4105a20e2c89387d48bdb15442ab8641243620322aac06510220c3c40640618aaa152c0d481a504ba018494a45a580461bd47c645638b3a2162145c7db2536214a121c563065e16943d485ed098617bc1458371065e06a40d2824324a2097404b829b0ffd17be2aa85510f52130c2f785a5034e06a40d28821107636846a7824304ba03f46e545ed8f52158c42e85ed24a230b460745ed865e158c42e87cd0516069c2aa85510bda0a0c06087d706e20cbc0d381a9034a0d543f88bc70722025c393825d1d7e3adc40d428b98560a2a3ebc7df1d7a21ca3e6c5550aa217b40d38011002a03bc3e6826f9b4209ba3e6c5a50352069441287cd0fae3b34121879f24a2097494a871d1046025c2dc91e89873025c3f8485d8b4a1f7442e85550aa2069c2f6838d0506030475e4c2d8aa2152c0d381a505cf01fc1734c2b860a33c2607c2a70fd9206e3f987d48fff208c3f8c4eb0e051f362f288248f7f079c0ff8e248b4b15442a581a7034a1efc3e681e50b4a206c1c982088f9b19943e687bf0d1a0e1c1c98cf10fe21ffc3fb85e709c2326240dc6650f9b497403247bf8f7e437c0f285550aa217bc2a581a70aae069432085a50f9a18e47088e2b03da3a7a3e6c81f0bce45d23dfd0df0aaa15442f78ded0bce42ac3f847a9817202dc40d87a9181e1f342708385185a30ac2f092d309461efa615c369016e069c0d48c2b0bce0a043d84c2d8aaa15442ab83871f661ec43db86411db5303e34680b706d219942a881a90aae06ac3db86410c7232fc1a683870f6209a42aa85510bce17bc6f64889860e0ad47cc46b38a061acc63940b781e202dc05c48778a0246a2137cd4904de353a41ec2b1053a208220ac35b082920de89582ab054220421ecc3b907b10a2e18787f68173002c00a883701720a2a41dc5e7104120c62549042816f02dc418483783520694418828b06de0972418c1a9034a0da412e8064903705e43329236816f03c40058015016e02e692880b88c8f0344323481789c23aa23f2c8350fb318fc41d88310f8b35dc386d13f0e4d169e30985a68c7f18fc2a885570e1a1904254918918391c3631f88370fb21c3418284a906aa152c2ab86290fca2224276847907221c0c2dc8729012e1b6c7618183023e303c40b85c7054a21dc42687c48fcb152c2ab86290c7e20dc3ec870d063e0c141aa84e707221ca436d8183023e303c40d863f106e0c1494e870d86e246c438647d9860a152c2ab862b185a36441aa87d91112204c1b8837723621f923ecc3550fb220f493086dd0db60ca484547d986aa204c61c837106ee46c43ec4c2d89521444762815b231243fa41bc8370c7e12a42a585570c5615442a581a7034a49c42d285aa91030c541878830906f20dc197836b071e2202615c1a9035630ac616834c981f06ac0d2900c9103069c0d48243186e0a02426c4231ffd206e40d829f100120de0d581a5106d18fe2ab85510c7e0de44268b390e4e3adc440484d86f206941878857109a18dc88891330f3e203436d8d93049a11a2440d111109a3b5c44047c58f9e43343e24bf18d2242a25d4c7271d7e3adc3f9484b83ce07fc711483785ca04d48df482da1fa34e4127c251049d20761b983750e1a130c40f424f849e34c240cc4df20dd204e90283908fe7476c91d8ecc8fa7127c61147b39d864612386c37706e61f6a370c511094a14ca2fbc4df0a39169e08f8ec48987069c0d4838b1a990c261a8835310110be6280868885cf168c11342d181e2069c0d48e41054a0a0440485e110260d4428583791e26453a145c28b05620a9c3d7428b8f760aa4408424384862014153882084870a4414d881080cb019418e82f90aae15443208243070e069c14582d1052231943f642d1834e06943f88639062238540f38e02851701942d382f9065e06ac0d284c305cd090e03282f9101a090c3fb91c70b4d090e1c3828b103d019617c8387071201943ea87d705161f4c1908cf080cb019412182d1101a0a3c3db42d185f20194121837105a21ecc3d782b51be6481a168c29d04870be41c38805103a0e1c40f85510a96069c2ab81a50c8218e46c981af0fe20c8493840658a1e090c17c838706e217dc402881d103e0d6415a80650fe206bc18482d10e1a3adc85b881e8bef01942fb86e11031019603f80648dc30be41b886e110120a2c3f946e18a1e1b822fbc2f906e2143c373818f070e15542a881a70bee3682414c5eb01a2458a40cc80d05161fda370c2b51be643dc3f644d98dc242ca121c61305f20e1c1b8832f0aa2152c0d381a517e201c41218809101a201440c85010c3243dc40b87ed09ee19f41c9927084872fc42ab82f90aa219043098071070e0dc4197882d048619f426c84f70a0220a441888370c72127c363482986b218644148ba91095090e1c3861300e220b41c982430522207a121c501034a) (ReplayFast.packedGroup 6 0x3b72128c00b1ded093e0058e04849b002c5ff42418016099a10bc00b1951084e00583a08403002c3794155801605520ffc00b1ea10746005861e839f002c89841b580163f920d8c00b0c39069e00585588033002c00c406b80923fd201bc03705bd019613b81f103fa355a005c065001601aa0cec63b003901ae2a8855700d62102032c19d00c9002e153800a833b09040054141871a3232044c5c108f101b63df8d9480d7190402bc6390039013e31b801c808313543c68eb7229100fe21a84a5091500ee79f9036807313e43404025845200a41124023821a010c34d401f8086020c365401d803e338c01c8de1003a08646d2401d804a007401c8de11fe6376400f8ce30076056439a848d1ae6008c6c9907f1b6a07bc827403b8072378400f8ce3043e00ea012c01f00d6338a00fc01d007237847f9801f1b2641fc6ec8db51f1219646f7401f8072378400f8dc320fa009200fc1fd003a00e46f08ff31bb20f4c0208057003e008c6d2803f1ae601b435c86b71eda3e44399857b1bd602246a9804f1b99022613e85f11836379a01fc0231b4a007401c8de11fe637647bc8db5007e0bd202bc01d00723784022c035207d00fe2af801f17ea0b2c10081b48077008c6c94039803a3e246f786571b6a00747c48def02d219546ec40258046369200ecdcd003a37840128d93051200e2012c0251aa60074022803b1bce338c0118da51bc200fc6e183d5008237345f685fd1a7a37ac04580fd181900fe0118da51bc2015c2cb827d1f9500ee2ff8de0804b00946c9801d1bc200fc671803b0bfe379c2058d3d17da02242fe83d5000a37ac23b8dc2807f00ac044803f1a7902260ff855b01ea020c12685a50bfe0fa43bf8de6807f102c01cc5ff1bcd009600e8de11ede17fc6f384031b9900766b280391aa600946e1901719c6007407b907d1b4a008c0f88d93006e3da4843805f088235cc086814117ce36d435c821d0da2409c93a40258072354c6b28dcd210234f4010803f1b4a013c7b780251b25013e01f8da5210234f404180f50aca0fa42018de7184e1b1437b85fb1bd61e3c0f282130366364a01fd0811a7a15942c180231b260a247b78de707d2094436181e50f1e17ec6f540399aca00fc027805919c600e46d2403f9aca00fc6c9857d1b4a16a410f8ce3007300746e690811a7a03e45fe8038807f35940118da51b9a420483d8d3d1b86009612680250432338c0fe80f90082475c10b81b11b69008e01f8ce30046370c035d017205e378402bc5fd1bd500fe01f80231b86079c02b8de100d6123c3c88deb213a354a035c01f0df63db48f18c1b1a7a102c6f34057804640446e140398efa37aa011c1e7009a00e4011805719c60f4c6e68dd9210234f43be8deb091e17ec37d8de71eda073c7ba8dee80af373401c8565009a079c61d90811bce34f40d986f10df2123c6188dea804700e42c1804d03ce06b402b8ce31b9a008c61d90811bce098469e824f0366232c37886f9053a074202bc0390b06013400f8dcd00ae34f40d380f908aa157414c82691bce17c46f54057a10200e60268de10ab600e40228ce3034e015c6e640459bc20dd46e640399bc2160c0f381ad03960f541e88ce31b9a3764011806b005600e48f1804f0de2354c37c804480d737840d681cb1a7a015c1ea83d119c637640118027080a3f7c01c40579a7a156c2c1804d03ce0dd4671801f00d61be40ce83c31aa609a407e808b01d2015c6b9808900d901ae00f855b0d6e1bc403582a91f190dd62ff8c3b1bcd0bd67c48dee8047160c0f3810101fe34f46a9824d0046011436186fb07d23db482087411bc10a6617a8fa105310b7e16f906c85ef043417b8146869f0c1c638434386aa02da184c50708e50b9e253906485a314048a342c58252111a15dc4ef0dc10a6601f8c328517129460e427f8a2a3ae213ac4f90b9d09ae02d8f6484870ffc60b42038b9a30f2044c1e7011106ae28390c283530d0c15d41a7804630120d2c04b040502e689d8764816f0fcc28e401798c21d9200ac36f0baa439a008c58d1e09002e13a81a9035600440058367252a16e400080150486018200ac015105e02e414e87ce802b06a40d2836704ba025c94a85b91ead002e00882750352069400a929504c23abc1a7836f012e1f94005828b10d5002e3f280970c7e005c14c8375052602dc059800b060a069c8ee8800834f025c0d381a508d21b6437187991dca0b14165871b04d6361a05bc7cf09da0c543814017851620ba00ac01104ea005405b8243002d02de2dc8001035206ac0308017802e0a6c41e87b080c319945d1401780c20dac3f2829b034a20bc184881e802b004441085510a96069c0d2883d052e1eec17387f8802309d40088017002a06a40d287bb016e21ac13f82611d5e025c41a828b89da3ce4234427f8f7616e405b886b034e06a40d285db04ba0cbc14085e10e261de42b18600802f005c13a40b986ce018200ac4c30fba005405c886a802b06a40d580148173069c0d287130f3e1b9c3f94017834e30dc66040158cca0dbc94a85b90002090c1a6401184ea02e4156827f05160c3c40e8c2d03520694400836f24a2097461c87fc8017002c0088017002a1c0c3f884e110f50a2e40e81a9034a215c3fb836f24a2477418f825d1092220461c427f834a06a405c84c3034e))) (q (q (ReplayFast.packedGroup 6 0x1d1e60586f500391d063cd927a8d4f12ac2b9405780ae2cba2a1c6a70a851cce2cf91fa8e0f3aa47a9922a8df30bd455546f789462b1237ac63914b119063208975018e26ea106c20d19fd1bce1b085ee8de318e43ba46eb8c722d02370c3610a0217ba368c5c10b8629ea366c50b057d1b2e92789ba8747047400c424587460912011c3a30045007e1d1801e8d8b0e8c3ad46c387464962001c3a300051aa61d186a88d370e8c34d45438746150a353c3a30d4d1a7e1d1869e8d47167433046418186031456b463f8bc20afa30fcf2d1bd9187602b8b52888f111c6af461180ae2d521d0c50109be0e8207acd2f01ea4a622fbc3872385076e8bb81db00ba40f22f8ceb720cd158e1c5876d032e052410b440f8bd6436216cd0cf1e6244f2132c50d0bd203443758f8481230244285893081ab4a443cb409181aa22942b1893b01223f0c48a8355120e24c42f281a5861e0afa048c93d012224541198906812324f42b1893b0bee24c41b3809111ca3ad43cf85f0812324c406a88a5071217941b3851323ce2f7c1b1817904d2402c2f98e3318d61e7c6f6809301221b6c76191691dca408460a811f0c26185c2dc892911ee3eec278840f034a099416c853102ed17de49e88d31de61e3475b89310be33b5c48345efa19e3cbc3e943a1874217ec95a45e38bca4ad22bdc6db1d8615ea2e7c7270eca1e341c885f70cb220622e6c0eb1aa9035606a88e51daa24c22bdc3a306c613b48b48185182a0434010907285f70e1475f8eb705f61c6a119c35721723ab480f40d5846623dc2bd891501aa0c1c48342338af6245411982a711a508ce2bd891504660ab445e457b8b9a24f486f868d0af624ea2e6c3870f920d8c80088d322da23dc2c68ebf24621116926844523b5163627686d90f1a321481040578c86015a2bdc4e1226a24c22b1c4e10ac6128c48f4563a37a241a224cc7b179908ce1b58235036e3bfc4838c09012e16e47ab893d0baa24a4119905f122908ce27583850fe2237c95740d584d20ddc15682a7117a234c11a890701aa23dc0db8eff012e0dac60485b90fe211e449485d512790356287837706a20ad415f8bab1f72178c2f2872702863afc38d91db010e03543668232888b0e8c30b80431e0a386c3cb810d024a3aac0a384691fba1b52200c0c123650e9e6cb8770874b15bc1d743a38746140427083a7074a470467643a3874610041d1885507461114434830f0c7232ec8a24445874611244468bcf0fd20e142224449874618dc44284490e923c9a2adc0c1084115661aa81450a123ee22aac3770e0513962d88f4089ab192c33744b986a2407a013c08b02de3ff4013801888ab129c8b544478d5e1e8c80544458746156444244018a1622121e1c0db01ae00621d1c3c30c6e0e8c2a843eb88463ec21e1c3a307d621941e187e71f86223c2bd84ed074e0e94382879f2172213a1e1c3a309aa220a1d1c4a907d60e8c421837f0ab2217a1d1c3c30802111c28884c30b3a0e8c250888b0b1a158a200c51109860f0c223887087870f0c2888ddb0a6e42a429d8401075e3e0c43c856f1ace110c6f843c38d1a144422284f1041e14d4211859d074612841e187d1110e2f3c07687ea878714441e187c70f8616342d385e522f61eaa1e1c555074e0e942768c0b07861c1c25c879f0e8e1e5c3718be9089240842348827102a16e404b88b4888b1a34436887d088a16741d1886d094221e42ad85a70a1e0e1422a879f02762f0c319803e87470e8c27245638fd613544434555979e15522adcbcf0fc1130e279868d0a6d11161f584450d1a13ac42d444589da13ac43e43eb87d6156c261844509e6462c2e682b10f8511161f58563088a173a2b1c38f0d220fac2ad90a90ac5156e1bc84c30ab6220a2b1c4c310fd0ffe30c83fe888b128422243eb87d6124c254856310dd0fae1f5886d041e1444437819d108d083e278820f0a69169e76186db22d2169c772403f8a2200fa2f6c3ab0031176e3128f0a8b9f130c44345cd87d6108c26188748b4b096c26b44c38a160e8c1d284c28b2f0f1c1e48545000a0eca2adc49d0ab5155628785548b1b46cc0a78fe9086a15f6244859305dd15ee28588828aa3190c00e43eb89d60faa272cdd1202236ea1f5c3a5074e1394287870b0e7a0f0c3cf83eb1d99139627584e506f21f8c1d383a50af513962a8838f09ca13ac857829b074e0e9441383790af7142c2254447874a111a272c7c30a1613922b1c3790ab50676321819c8ab70e9c1d1855a8abf18dc90c91108ab718dc88885072431156677c87490891155e1c190d28aab142c3f144498a160e8c1d284488aa30e9480d84eb1765152e2f290d287d70e942fd83ea89ab143c1d183a509a913961d183a50f861ef4261c4c3249d135676584c38bca436a22ac3a7074a1152247c357175511ce75f86ed0e4e1e945d58653228911567f6818c8897431477c44498bca105a223c5c1177111161d3861509ca111426a43ff889212c422541d385fe074a1f9c6130cc507d671d8d2903ea3892017c02f00310f0e1d283a70e0909160d082450d450e861b18610871b13cc3404375880633e217ac4df21aa44f216fc37906ae4b8426f83910ca6196486592ba859707c40fe8dfc857308ec04a429981663cd2144cf031bd909de89a8a128017002c15c42678016) (ReplayFast.packedGroup 6 0xd8416c456d9e9a073c1b7879b0ad91fce75b8ebf249a1fcc09d8f9a90f3178c4af46b78d361ada438c0d901ba0062432d13514fd21068de89929027128c28d46838a0246e4341407b80f6089a3fbc38325051ef68de896a83df38640f78e2c8f5717042e289668ea314642128dce8e8300d44384677800a19da207c383081d1b4e1bf87bc8ab30df42ac40ad856202b2359c36b2281193627f925a833b117c0ce4641808e1902317c355102517361bb8fb88823125420845b786ee0b6a1a1c4e1068507461b681d10cf916462e08eea8b03178c54c4567a26a2ad226cc10d003d08e611b823907cd000e369800284a308bc12843db8b3a0f6a142c1cf1dfd09461af82b509b102ee1c185eb1efd02d62f388e0815b0a741548a2e808f20740239101008e207428c80bb22da2f3c1c3823506ce1a3c7df80ad0cca16dc45a8f9704a20a142b381510f36132c05a4567870e08d41b388b519021d0414240bb903a011c8b68bcf06ce3c843fb838706ce3ef43a886b50f36477c2b680bb070e08d41b388b519023f3c93d42718b12121a072cbdb1d05011e40e8bcf04e203942b380eb0a3216a42158d4b1b9216840234567915a22e476a889089bb137466944918bce316a138c271103a0d9c4328397071203aa138c81d01ca31142708519085617cc2488dcb04e2352a248c895226a23821e2cdcb0bfa37220f3cf6f178a097a0e9c58103a5039640e80e52202079a105c20b03fa3832110cfeb17c1079e40e80e50442307c15781e6844317cc0728ded103a0d9c1ce8389073e173407b8ce5044217f46f142ed8ad20bb2108c583078902d611a87fb058202d4268834c81cf0c8411440e58a32207407280e7015a2f3c1088cc100b23eb47df88b48423146440e80e501ce02b48b68bcf046a09f43478fbf0b6e22d41908fad00ee159a05ac7e1092102b67de87510b2245b411a83670d1e1ad47df879b1e1616dc45a825f0c5e02d419081d5015a084425381ff0fa205ca073c81d01ca19348b68bcf070e08d41b385191e4221040738f9710ba0a143d586b290830d9c7908fbd0ea2164484f84291bf11fde0738faf10b919de00481b90fed172e33b85cb19e91ace1c3823500c21a3a326c00117ba16e405d426d8c3227120f3c4e10d65039628c842b103a079c07583890a2a21e4072864c83cf146421581e683e7152447741e7903a21e443f8bcf18ae3e2c6a58d9904da21040f781e703e636a46c58dc9063a49da420c4e110f51ace43d86b3108121fe28c842b1bf121f68de8aa690f7279c764894281cb2f3c0724879903a0d9c432839707120cec19c80eb0a321a3c21585f3204a36a46a58dcb04e2179454c830b154d21d673a8efe90e708dc04a48718efe3e24340486f80a2015487f47cd836e1f32436c5770fd9159e11482230ace30c2435cd5101ee3382434cfc508b92196190881c90bf146421548578186215a106c02b258d07d60fa820d1a0607e470b485d846a0d9c88588b4847f151411f425789a2095a42dc23521c6020401490d690b3216464f8e6c90b317ec2ff8e6e90af031456d485582f62792429cccd04c1213e0db8cad1dfd21267a381e30919211e1c383671f7a1d44423879b0d6a3fdc7d14847870e08d49118fbd001e1eaa421ccf703e6343a420ccd31285095e2678257069919ce8ae8672802f005c75442e789ee0b9a41ec435090e017c7f3483b894625ba41bc5890919209e4139260883313fc1ef8418906b0c541bc80b6905f13842f148278db61d9c3e944e58db61ca482540d5a19a127c06a421389ca084a412c69b0d7d03d627080f4904704a46384821a10e098240fcb5d24c22be240ec519103710ac3d8457d829e14542be8fd2902b128c486481180561dfa406c1ff08b920260bd9216900b00ac01a816e8fc71f8c056801883d33dbc2b281e89003140c94b47ff8186031456a45b58b6a1ff604983e68ff3127c55b47f78582153c7fd47f186f21d9477887708fdb12f483547eb893e244a3f4c49f11451f8e3f180188fcf137c26d8938841b08340fa47e586f20e0c96a47e39f5638c23f0cf59213a3bf2009c013087a33d2143c31f036e01dc14347d182a21f423efc49f16dd1f760a8848900aa05ba3edc0ed16c91f668de8b32842f0cec8f38faa82a714541c58ec7032e054c10b47d7893e267a1bdc31106f51f560a891068fa3052c00c47cf8c3244f431c830b21911f2602d80188f7b18e47db913c8c831eb402b91010f7a14643d6861108b610a432047bd8f5a015c8808057071202443d6861108b613843e491790f7a32e23d6c0570f9e18441b48f210c861eb404847cf80ae184434680910f9e0a7457147cf8c86138400e8cd30de11ef63b287671d6e1b6c20a87bc8f9b39d488282ea8f93334c56747c7836e3bfc130867519591f0e28792248c83024432080eb1ab516162c282828f7f128430c86628f7b44f457947bb828e1b5c00147b78a0246aa3d8c6971b9d0b3e16786628e8f17442e581a68c231d1c30847a9a41235da3a3c0910f52190c3a347af8c722cba3d4c09100ae0d9c32187a91e421eb600e82af0f1d1eae3cd82c08f530244321801d053a1bc202bc0910562015a36ec2b506161b723c8c2af0552276214ac6f1052a1e3e31c89fe8ef349e482390490b1633023adc35b03091d2627885290b49)) (q (ReplayFast.packedGroup 6 0xd7c15e8ca70c262f1c28792471ee50af615982bd196a2ab462489ea82ff18d43f9831d01e2079403f835f09d217cc31f8bc7214e229431c8fd719be492400e8be5028604f436c847b0d661ae408f817e8c6b069431a89a306d20a444bb8f210546254231ac6350cfa0da41c38f2111a60a8c4fa48d386b20a8c88e8a008cfb06940e58b03166216bc5b9850d06b213e434b893b1d9644743cf832f0e1e19f43098bf28c6b18d445ec2a31ee518d63f983210c6a17cc5e3830b114b429c6d8430d861a28e2442c31117d91fce0d28291157517465f087f2834b17441538a7d110a069406f8f37029a05241278be6834b0a9c52d835512ca143c81181a4910b0a9c14d8a38905706bc4a847f385222b423ddc36d23fd1a8e24e86a28d7b048c3dd46b38196032456c463f852220aa31ac291153d17461c783e9039516462be91b28adb1c3c35e822d114913a632191f3003911ee0b6847b02ed06ae2f581aa861b3b54541410f9d6e1c6c5e18635021d072e0e58b6b061a26d4274872505362b42274c2a714f90c360e58b6b1686445c5cc82a714fa0d5414d8ad109d20c1c1868b1317fa2872274c50f057e17945ca417f814205fa0e5c1cb0ada2e041b18c150f1a3adc27489a318ee4a1c55d8c0716fa25c459844e9839615b45c083630b8213a48478c968adb072c2b685d10d661c944e484e90b2218fc3c64725846a2212359c6b309d216443c68eb7249e0a9c54146b3854e2a422e8c1cb0ba213a42c8878d1d6e493c14d8ad88ba30a6c573456d839615b42e886b30e4a22f41568a008e4b0ab451446b38d660a1618f82848d671acc2e083790b5e11e2359c26901e22d5c6049117164a2ff45d2456d839615b22e8c6950bba320c6f44285850a04b4359456d86aa13ac287837901e20a6c573882b0b8216447ab8c970f1a1e5c05185e51d7e3aac92688d3031d072e0e587250fe62e8c2b685d1134519ee05481cf0fa201cc0ba45d18a1e08d41b78a0f0d2e167c59883111806184c33e867b09ee17448fc4ba3941e0a5c55d47f3941e0a8c534472583961c943f9856d13462cc41be836f00fe1a5c31c8bc30f3e1e8438787190eae2ea45be8bfd160616bc1ad82b517fe0c0c5bc813b09ee129c33e8d4102dd1fce0e58abb0706179c3f989a30be62dcc59886970c72436475180c12366190a3f9c1cb15760e0c4f28b728e4b29a42e287f315762e8c2758c0d1346301c5be8b73166217941f887251ddd30362758ba314d21714598863917861e7c38e8c868fe70a4453441cb83961fca5e2c42d218a3bba3f9c7f317ba33242b6826901e2301415689508c3b030457541cb981a18740e5856d132a35dc393863f9d6e493c4de461d982e18fc603861d033a2f1260bc0f104d20a9c602830f14b5303e0e78102981b1a5c14d85f323ee2b62605c63912760ad4139c27306013016287835506f22ce415f87290bca2f5c60247f3854e0ab44ed45f18be21fca604c50f06aa0c1c78e835506f212e418382b50e5230140d086bc980b143c1aa84eb06f22ce438185cd18e21c9c051810d1d7e007c0c74bfd9c020a120e5c355046a143c5fe81cb16912ff61aa924f0bca1e7c15f86db17fa16ba31fc2a712c9072e0e5830f0c7d2ffe1ad924497533b9c2388ba8910b3cdc1c580df0292053444281cf21452ff6826892897eb01cc00c456d9e6e0e2c06f8149029a15b2452c36f11490a1611a8284850f04a41434bed8b3e47f25f3c2ad020601fc4ed48898d3e47b2143c61911110a16143828497c32f84148893d15b12f865418265147121d60db831f10e92f76156829b13d52f1e1488aac978b0a9c52d4bb9894e40ca5d9c33b06720c7c8124ba996f21cbc58146b98d3e1ae48ea46b782861adc5f34ba3814a29a22acc30f0ab1068e0d081a30e352d4e1858eba8f0f141c31b87871da6433a3aac5e5192d156e28386370eaa1e1a184c3bb0bd60c24237813b096e156c7f04aeb87be152a162c74f05892b8e28291989427179c64b43ed89c60f7c1f649e58bce0f7c4f2466d836e0c6c759875d0cda4ada4f3c50507be31fa2bfd0b3085a15fa4f2c0d121a50cae31c830b12760ad48744279865609e2193c4ef08b9072e28783770c720c3c5f2914501821e843d382830e321cb40e583270601213e0db8eff109e2bac73a40cda0ea0332477c8ef078d250e7d29144927b13ac2e280a5179642941f8493b86b6459a0c0c7c703021f32498c68d21bd24a627592ae819b49348ed8bc3021a033431c87ba922b24541dc84168f5318e43d4491f803a3c246eb864f1bbd2456244848d08761fec91749078cea16aa47bc36f0d02492c90548ef80d2237a472cd8b1a26081473748df8b1e3d6414148d389b245a22abc3df0aad0bb6429834105d91b1608686c4919704ec01f48bd89d20d5c77d85909173137c77546e986fa18ec37448b584760062056c0ad23d5229612f90bb0d01223e2a68c7c911b0d0419982e88ce33b0c1ab8671016e16e418292c2911706dc8a6488792e218f48a1440987be17942048f2689ab25c426a488581be48b479b458d8c86013a26ad07512d50bee31b9096848f16341ab8efb05f6091c81042df86ae0de428092e105be173c3948eb71d86135495d48838bca3f5a386c70d203d1116782878d1d7e1112440ccb70a4121fe1c2880090f7) (ReplayFast.packedGroup 6 0x16b41bb86708b5b19ac28c869909be0d8c0c28183012e047c43a87328acf140c26f851d0ece3b0c50c86db0cd61aac4018357234a16dc0c2804309f3020c2bd44d5821e135424d86410159135628184df0a3a1d9475f80ad0c82306402384f91541043e26f82df12d9034e168810f063a135428180d3155e1eec89e86390f4a3f6439f813b0fa644b457040d381a61eec24f82e709c244d456a40d389c23ac41b891bd01a64b4a26ac9790ace16b44ba84e125b61d9475b84d48b5b0b9c4b984db0f79159e4bc849b093e25d4173897289f313e402b414786be4b3404c818300421af2087c10f028e126c37b414785a2043c0a385030ace0ddc270851d0ee21cb43fa8d771555159e55c80b90ec513e607a855911b509160a286e8828f25b44ba849b15261d8a087c2d115be043c0a384a31591051e55e83770a060d0c1878aae821f043c1738b94821f13e428182e71bee14743b8872d0ece1b6c3b28ebf08be043c2b391a50a460ab40218ea7255e35dc08f810d012e0084041814710ea1b543f7869e821f140c6fb851d0ece1b6c3b28ebf0ec20ddc8d28523054e010c1aa83431d4e4abc5198a35021e0434093809b191e16b412247619566112451744f98a3213e45cc85030ec21dc439688f6973313842b34b958946127c56148f79aee23da56fc96d12f20b9c4b9849f0a422a4e3b8872d1aee25aa53ed13515311aae55e84df0d56286451748f791ee2a824ffc41315c51cce39989e291ef0a9c51642d185a233ec47b8a93179e2a7431b849b15321794270868291ef33cc47b49eba37a2796069868291ef2a8489e87a50e7e138455a85d11561238e8438cac91bf153c92b48d989c2126c05d460f8b1a1eb2160c60f0581234e8d68afc8f9b0dac18f87cc917b46bc53f48b9a0c23162452c9d124b6284243ec29713fd20ae24d8e1c90471ebc2f38ea28f5f18dc3d7481389c20bea3fac4e10e29174627f88128b031b6c8b4811f198d0b4614d82d109c2160217dc49b05f50b46168829b09c20de43dd814f074217442498079026221f40b684ff060a0d0a3ddc6430de200723bbc49b23790e862e881310ba2053c03c816e85a30a6c16888d9054a1ddc51542d185361eec1d0838f09c21fd416880568feb138417388e3093e46f446d43a185361eec1d088e88fe7321445c47bb85361ddc152837909c21b0431c8a2c85a30b4496d4777871e011c02b84fd09c21ae43fa42d18eca3adc16846b9871e1dda01ec03d0d711dde24d805689f313e42ea87ba8e2b4b6c93387648cff11b46e246778c7a25c43ac867e8c370e0488643a380f205941d142d7a1ca186c09482d68c7f032c021857a83d707ac6778e0b03f237ea102c331023907b6004800502ad07ae0f581ed040a33f20f5ce2303d6349223dcd0f1a1a0f44682430d806a0eca179c82b12c90b8600391cc857b02bc621422997ba2e8a0e5c23909ad071e1a882be82ff05d4170816e806f072c0e3817f002a0cec2ea80b304c23c2c82c8f23006d071e0bf81cb06de071c60f90ab22020e741cf833b063a0bcc3f941c782fe072c0e3916d063a3ac419c833b07122ecc5d88229211a3aba114c5b90cee1c544bb41c782fe0dbc0e582bd015e102c1148235070e3c8412f81c70597151435a8c7c8453102c0bf80af0152025c1b782cb061a467c120903d032e030407d917709761a048368228861b0c343bb837f214e18e4342879f0db6143c23d859f0622300c309868109ee18fc54f90b115bd18fe287837f244a18fa186cb43132a2ab41328b48859705fc19092631e460dc485382cb0c721a143d087a30e321abc18689b5137a26244bb850b083a0c2c605430da14e17cc411830d1b61208e28790a70c721a143d08719065618fe58989e516310b2e4ca863f1d9908a65e7864323e617cc8538229059634aa3f9c715132a1dde4de8951131225dc28592248e2b429c23d8ecd0b3e1dda359c05d02e919f627b88f68c7f1e7c36d8af516860d6c2758184857b05fc1b781cb25ae18fc0bf836f039619f482c8263064208b415e867712ee2ab454f850f127519f60e582bd214e05fc1b7867d15a225dc56c8aad153e143c1c290d912760304116810304ba01fc939467d8cfa19de33b829708f711ec114467d80fe10940854677852e25420e5c17f25ba072a31fc235070e3c8442e825d00c2002433b82c10f36330231acbff0e2a1efa2e8d1b31c020f0a2e4c02320e1071603f81c483570d6411781aa8b0b237c1e5455789ce208a272c4e524c111ee4f580d114410c4e1c3911c861b2a7c1858aac8453429c4f58a1d0aae28820ebc22f045107462879166834b0e140a2863d1f6e3bba0bfc1a502fe074415e8a6883a3075c0e8817f07123acc2748d351179075e0bf81d70fe507460bf81d1057b2f3c27441d182fe06940e58b0303a2037c69a8bd91e6e2df427d813b029a05245988b730c7a093c15a837f0bca1a2c85187a106263ca2114c50b1275075e69a84e883a3069455d869720a905fe0bf81a514d2075c8b681d083af05fc52581a514d225940eb83872396296a0ebc17f03a30c344b2417f82fe18d40d289a322da0a444bb417f8c6a06940bf916d03a20a8c50741d1863e01fc8b681cb09f2069434b87bb0b922cc40e8863903ae2f9411480c10b0905fe31a87f3063a05fc28785d109f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabc4eb41518a06126c24f91ab150d03de0368b990ce20a845cf406d81ee32cc27091bd00d903de2708c9d173204b2036c2af139d014e029806d01ee45b440a40f781ee0544103c5032355054607b8151026a014c5cc8207063a331c3098e350ec1081e8d6899c81ef014c07b916d09c21c1a07bc053173213844ac8967063a03dc3b38ea912bd05468b6815083ef124c8da85f10db1075624f883a82a3054427080530a063b24355415180da014c5cc8081a2da1f5a036c06d00a62e64040815122da138422082c312321ee4399837d11f9054627088a911360c7407b8ca2810301b42708053173202041b2831d02a2140c28e87670ee223dc28184e10db611a476183631782408415981d504921c8c1be88a483ab43344684151973201b437040818de6140c44d406d80da014c5cc916d010104b68de895681ef3b0c77286130b01020627080810a0603dc8d7850308820b0c407873306fa07da040cc9d12b101b6029806d0a06020407b8387063a0d9428c8baf073503de8d78a6a810301b428184e10a3a1d9c761805301ee0204096831d06ca140c270851d0ece2f041a084e106fa473c0608387205904b628184e10a3a1d9c76191af219a295a040d1af219a2992036cb9922da2502029c38f01ee14640ea8493040e04b428186b9123a04d414f83ab07522f54040815100aa014c0b88cab0d2622ec803806c853f0ddc249829f118222ac2e388b6848b184c66341d5840e1384096850303aa14743b386db1d860c6446087f31155081e07a812d871e0aaa07bc0f7063a091409682e706a611543f5862d01ee0c74122812d05ce0d4c22a820706fa138417485ac88ab03dc18e835309c218b428191bb03ed0d4e3168503048a04b417380f7060a0ddc247849310021b941a984550721200607a862c891f0ddc2818342825b04b424980f7063a0c143168503091e04d40b7813b0fce205409a816f027613843838bf9235a2caa383ca4f0e0e298a3f3c3550b99123e3168503025a03dc18e830509c2123c103837d0de60ba4355448f8a06124c1aa90d108ab1734394813b0db638a40b741d58a0614743b8872d03aa123c95c412d848a03dc18e851908aa18b428180f7063a0c14270851d0ece1dc4761872d21a204b4505462d81ee0c74155cb991281091607b831d1732015c24d831d00ae13f4182862d055609140fb462d863a2502258c44d07f50aae27e8377068509161be8145048a12c416d429f8a060aac14f85f1251e173c46b42e9818a2002103c49f165904b609685030a3a1d943b38ebf1d86075435586f317f648ac1928b2d219e2cca0eac50306ee02dc155928e825b4a343f38d7105d103de5cc80f702ea05dc0968131040e22e40a881d51ff615142c58c950c59081e07b8ee31732081a5d7d2410d25081e1038b9f09c232e43b28eb7178618e424f89fc973f127c4a645959e7e16547fd48bb916222cc11988c09173055c5ec805d117103de5cc849301ee2ebc10385190b5210ac95542078a02081c61187651d6e2e7c8d788ba975f0b9c09a924b0c4a05b417581ed22dd22ee89e89ce81ef146407b8365070e43ea07bc493173203da452cbaf1209081e45d91af13ad03de28c869919ca36dc4a082070a06138445291a501ee0a9c4554bd98c5a444c02e81571ff6002483446f38de624625cccb9917b222d679b814d0292037c1c5807900fe22d25eccb991e6e05340a48519178f037c08481031767093c2124b9997320e2c8d88ba98b1a015a5d1c9d11aee273a5cfd13d11612e661c58eb0900700746b7846d1b71137e26f83631005205e40b8b2a972b3aa44dc4adf847603641f280ab01292a4e509878e8b2b16542464a7da13e0a0a537ca130c211b8637088a883ab22e4889407580ea07540314a35a47e1d9a105c20b23e928ce2f28b6e9427117c2c648b5916a488a4bac35f09c2060a4b4c773050511a623492cd11ad217e42f8bf6927308ec718490b98323afc3b290dc91ef24e465e890a91b71d9c97b48758212041c039824e9077128c538482589aa0632401c87703051fd603c8bf48fdf265c62789ae8017002c0ba47df8b5216746f146e191261b84451476191521d844b3476399f602e23b0d1ad137d1cce1b18503239e0b6c28e8f3d09a91bce46486f312251bde06880c312691ba62518a6e8dcb127c46846c5870235b235ec4a316c51aae5ba8b6f0de6298a338c49f12c119ae3cf900a8b6f170c1b08a128b5b0b9c3ef457b89462662174c4df09b62e7a05cc4e101720b4453e8968838b01fc897410f86fa140c26f851d05b6473c3b381430db615ec041846881a713841bb85030eca1d9c75f86db01a5035641291d281a7148c0c78ea7255e049c091801e8173043c18e836501a6137c16885ad0a0602e406a8135038a3ac419c837105ca0ba43dd81bf0c263804253867b02e2416409d85b90dca06320e2c31d026a0d9475887bb0672129c0e28ee281ab140c18e83651d620ce41b18bc10bde1e7c8938aa881730b4406985ad09be035432080b925b5035616880d30b5a140c26f80d50882496c40183630a3e1d943b38ebf0db628b41be8bf909aa063a06ad25b01aa28d22d6c4df12d620ec8de4567912a20ec8d744d580861b140c1410f85a2034c26a810f09be159c25182df1561159e078850309be14743b386db0ace) (ReplayFast.packedGroup 6 0x1dd40eb434f817e0a94270863d093627aa188c66509ea05e428c838f0d2e0d3c18882138a2a46c40a784a7086a12247e98f71065e164c109434f88be1eea188cab9105e2b5a174c4350b210a9679b8adf029a05242f64251a01608163d9879e816b179405a4173898a081205dc0bb14a902fe1288bcf02e602fc17484e100a60a9452382fb94fe3aa43b8872d0972295a05fc251179e02fc0b988d1054e244a128c17304a2140417d8b9d093622f217dc4e1235a3aa454387651d6e25c452b42e994ca46b45b74251817e06aa0ebc49b07e506ae2c6809082e702fc0d58501104e05cc0298bcf11da234c51f417380a6075c0b98a49235a2c5a0b9c50100a612548d78a4502e628f20ebc411012106ae05f84db035604a418a8c7083570d5402981ab054a1c3451e41ab86aa014c38688ea817f0ba416880bf03562f3c1288b4d150e2e740eb8adc84a302fc270825108121002128c0bf05d206ac27082fb073506ae16881ab04a20d4c55b425185a20944183834e84a314048d883710672053c8d984e118e20d0c08f8493230609440b741ab85a20c440d58ab686230c44543828d15b90c46188834f94ae0a34554431192e23ab425c42e9817e014c60388b501be140427082e90206025c28f8f3d0eb50ba65788777163902fe05f82d1058b498436d88da84a301e41e140bf89b6140405f831104a20b148d49260817f3cdc0a4814d180e140406f88b509b6014c17480bf069e115423492610db61d9c5e6446980a61124524434f89b611545888b4102520d3a22ac4db25e21d9c36d92b10205102624d84fd0a361d943b38eb70e8a25c42048b448803126c27e8b3f237225c2162cbcf00a632f457942518a02094424a82c484a310b424a850100a60b4479b813b0a361d9c33b91c115de0f7c57640bf88aa02fc0298469091e014c23484f904a2298c5338401145d09463f290b30db23adc17c85231656094455a45238bd61fe227ccb65165229840eb8ab2891f140428d85230ece2acc27c8a2e817f014c2348c0716d2299c5b880a521661b7c39d80be88d30b446038b0088ab11a40298455092a13f424785238a3602ec3b38b6514c613e636d90b2891f2acc517857f156911a6029845509fa3cdc09d867716522cac2bf8a4e88ab2bf40b98ae888031004207441191d605cc47943f38bca1a0a1d3cb5518262a3a162c51b058a1d9a1cdc311179e0e6c554877715b90e6e24f83618de227aa1a9cb6f06a619aa0d5ca6516de2ddc0d58b2c86a729943fb8b2c862322d479b80df029a0524174c24f02050b665ad8ed7164d0aae0f692cb1eba02f2150cf31219909264a382d91299091634790aa82e718e4208408195be21d406e824f22960062029c2c30ec60c44040835500a62e6438684e1054102060298081173245b44ac82ab04922692087c78d0f2e3afc755835280a7014c153805305860204188835506ee05cc281844109c2043c1d38523048a0ddc28182e90b9d0c4604082aba2da0aaa029c4e122da0204029846902e6140c188882b0a390c463b386db0eca3afc281844105860d7c0c2818301420264188837d054627e2188c18f031a010c086812b0d9e1a6c41f814510c5014e0b982c3010245b41738053054e0c42122c1350db61b8c394879921a22064182824486230d541bb850309c20e9c291810f0a060ddc2208311053f1c9c14f872886230ab45d1429f8db60ba2087c2ad13b9014e040805322da0b9c0b980f10a0604d4220810f053e0d8450c878d0f2e3aac39f82c322da13842818ebf06220d4e174818c86230df440b42e99d7e063c0d184d4853f138421a84a716662844224859f0a3e0c445b6876920321ab435e83f2821f293c535880f0632043a0b9c08100a645b407881350a320c7c03f835308aa0ba415383770a0613841d38523027605cc249851d0ee21cb414f839a85d31384281846905d2147424981730276123c50c878d1d7e06341be92db165d123e96d8b7e85d31d9c1748ec314322dfc0a28b3288d3293c4858a6688ab45b461f435380a601fc18f8081026a129c0b9813b06a50e9e75f872706aa173c1cdcd7714b90d4e8b6808105ce0ba42818cae8633128c52f42e98a061d943b38ebf1d86148c0c6837d16663bcc527405380a6146442f42aba5be1cba029c08100a60b9c39790dd0f59014e040876500a60c7c3128135111a2ec419c8ed085430b7c4cb41d582ee05b42499062828f1b44547412d919203b45314081973202040a384e10ce204b20a3c08103aa02040a3850309c214743b386db1d4e4abc01087651d7e148c08680f504d20e9c4058150828f0204270916d259102061538b99054202041508b9909c246f48b6898c81a703d41bb835f09c2140c28e91a525a60b6c3b287670fe2010c36d8bd7028e27fc06942a1854e0a84270916d226a2dba150c49f09c20e148de87150a06138428e87670db60d7c8e782db00862f5c0a3429f86ee0d8c281851d234a0b6c3b380430db62f5c27c8184849319344ce40f789aa4932036c5030a3a1d9c1b185ef17ae1cca029c05300da0b9c307872e80db01b45cc80f70fd2138424f81f7a26a24ba07bc06d1732138444c84e10a06147407b87670db61d9475f8975259a02848de8269120a1ed40918151a26a493400f91da81ef46f4463406d80da03dc0a8849f03ee)) (q (ReplayFast.packedGroup 6 0x46b44dc4123893e048c26d88808247010c0248053020a0b1444b410da26a246a005c00b02ed03264d384dd12dd010e06481230086043425182911585049e270850303aa05d408f813b1ff225d2069c5c31432137c2db80d31ead048e02180490192128c4d540c9893e010a05fc2a3129902de2818a350a39010e05b80030086146434790ab0092014c05f835f0192092450c81af0f3a1e3416b8eb7227a264a07aced10f09010e05b80530092000c270804310820da430c87cf025203d40eb899081eb1d943b38eb70e1e33a48b8896b1e42251a021c97b0c72010a064c9c50f9e265a05fc98b130a21ec4bd40b781e20412021c3f31305000e02184e10006030443f4043816e012428084e1133a147c3b28eb7008502de00181230a0603041bb818f09c246941aa850308e5005e67480b88007012400180170a0202dc09691ef2356244205bc959133a46b444d40178006138409180f5054e0672001c017017e02dc00180c914c228bc1328a628193140c22482911565005e05f80b70006032451784e1002e298a064c0c9017e000c2518291156103261f480bf016e000c07881270a06138428e87670db6014c4078a3f145e1d6c96c83810042473c16d80c90b91049e07880b7020b140c270851d0922041205fc0bf00060c6408680b681a7008409080d30f19043613484e10a0603c428f81058eca3afc92687670db613841af8975259a028408240bf800602fc05b4105821a034a05fc4e10a0614743b386db0eca09a40788053017e0d6c3ad92d900420484069cebf070a068c0a840bfa26a2bf205bc003009215ec001804909c2140428e87651d6e2674021ced71319008e0be80be8007048c00182a709c244d437440038046034c27080430a0614743b386db06ee0b6c8d2844100a61464153800306a202dc75392af0592025c2128d8b020a01fc0e0404380a6012410982a70a421dc439684b912ad008e069812309c20fa422085030a3a1dc439687670db60ddc16d91a5054e000c25c8ea7255e049404191d30d7e202c01140038086014c4038ea7255e0084086812b0106000a091c4e1054e012443c40d381a608c427080490246049c4cf4123893e1384029822f0246049e55b801716dd048e281851d0ece1b6c02992610172005c57e40d3846243e4118812300a61384024822f0a0614743b386db15fe1d6c96c812101e22994050809901a6207c2ce825103ca2cb443085030a3a1da4356876b0e721d9475f830b18322fe43308b7702761adc31983d90919048e11884e100a6012411785030a3a1d9c36d87651d7e09a40789261147e20cc4ba92cd0246049c0a842518b523742118c23101a6138412882a7058a0bea128c25100a60a9c24f8a4684a30d5427083770a060d0c16d851d060a04ec3b386db2062060a118c2310092094427082a5058a2e52128c053093e2612118c0490462012427082a505f1075e27f851a81a70124029849303ae138406982f70a0614743b386db04a10bde4be82c5133d09461288a6524c228fa128cbcb12ea2d9c0948afa81a7075c270849304a2140c1bb851d0ee21cb490a849309c2140c28e87670db646941bb82db00861d9402983550686060c0c286c5021a00842a0808301a6201c5218a450d3e30d41ef86d515c60bda128c049046213842498250845f13844be822f0db6328a17cc51d09fe0b144dc42a58ece1b6c930828d854e2582128c3510a0220d2118c053042508be930899e83af075c28c87b084270a9c4aa41d78926012429087710e5a1d9c36d87651d6e075c1099261133e28cc76641d78926012429087651d6e014c0eb897d1d962bf20ebc5190d2e01246aa805303ae02e4146866883af146434b849304d2075c20290a30fbd084e25c9261054e295a102c13902f63f320ebc04900a625fc5848af901a6290205fc4f509ae0f942f64049817e01241c48a13179e1eb47a286108337129c21a8515029e12247f4859302f219947b883e3036215f41fd819b065e00e20d0cc69119106762f188ce817f012440e40bb861618ec3514049817e0ba428c80490176081452c8291155502ee024825109c213f431b849b13ca0a4405d404983ae02fc174819d09c214041bf87c504a20b4415a82a505f20c2c31c913d1276084c3cf87a10f461e9409d86db0e321abc39f903d0602030402481a1146e103c54041a183420d6c0528231045e061c3618ad70e6e17446c4841885f329ec6098ace854b299c6098ab884a31464102421386160ad436942059e6e05240a688b5178d075e05f82a505a2075c17482050df20bd41288b46840b02fc17481d7054a0b443dd820520e9075e05f82a505a2075c10982f905d214041d342e9894e0ba217cc0bf054a0b440eb821308be190c27e85190d1e0a6c2f9839b2156076c1a988d91695084e5578adb09c244f43d2873f0ba22b220ebc1d7017e0a9416885190be60d3c40985010706084c5e783691e5a304417c879f10fa1fdc91289d884271a5c109839a86a713844b8879f0fee18f42f38e27039a275424d83528737190c34b882286a713f42f4872a869f02fc15285f305a214641c7869718d2187c109c66509ea05e4109431186623b020ebc0bf054a146418881d7069e2f3c1b48a3718220a8c4f4434f8cca13d40bc8ab90d2e084a0ebc0bf054a117c270834f154e) (ReplayFast.packedGroup 6 0x14c0e342759e5a0afa029cc6900a5071e2ab8b8a80a70c540788275038e3cb42f285e700a630145c941c78a1e0c540e342758b3a0c544e086cb218e1efa095c7a9180a2d02043c003006e1c94043812b04ea13cc796827682570c541bc86370a0e444409587a10d5a1a8c14d8ac2810f000c392803709e612ac13383c917d6190c0c480f1010e3cb413a827784ee0a6c56b42778b3a0c541bc83511df21e7c3d1877b0536180455585b9056a15b213ac29b158909b603f8d2a810f0c542f9837906a218dc28391110f421e8c38c86ad0d5e0a6c15686a315462afc7818ac1056a459c909841d1cc6021c2c186b084a3094452483790c6e141c88887a10eae09b4523842d093211bc52283bb148109b6001837922221e8c357803709e612ac52285e504da290c2118fb112aa156451e426d948a279c520425184da09d4272825084eb000c01b8423095615cc27d8351062a31a478e8a8084db000c01b826d215e0de418a82750c6e44443d086ad05361a8c5184275853628da136c37904da258c31b9111062a1e8435686a312b509b6078826d062a31a45408265180909b66348a7a84a331a454342498492261430a898a8493185c136423199c2377c6eb8be31b45039611780e517b638dc3298e9a845f184c3a18bdb1d0a196471c4213880a42420edc0eb03b5081e1038a230c2e27ca103c6150c3227da101c003221d07de00188e7114e484449941db8be610a400188e7114e191c49941d796b62ac42238b5883ab2c6c58a918f164106962f281a4838b144c2b141b194d617145b641afa3b219ba0cec30b2205038600180e08327000c8f941238b861704530404780062dca00bc5e70245000e00b8003008e190c0278003002e1902091c5e515690486950889a818f22a4063897881eb215c07a40c7818e030c4df40f58dee23a2069c29d05520abc4e540cd87920bf402d81928197118438240c99eee0f2405cc05b020501b625b841680a702cc2ea836f1e2d012676186db06c640840c385b9012e4162021c14f02dd007e30e91b2802f000c00b801f0e4a010c270874d0d92263c31c86c08087005c001801f0e4a010c2709135070a3c54360404389c226642f189a8803f1404001801709c2007c0698053226a01b40248015160e010c59b406d89c201b431c92ee80db2a8c26e8b3480a7034c2808003019225fc4c781d7002a010e116893a803f000c00f8367002e14645e78c1f182206bc2f98f030c861a3c0ed85a901b60f242cc804301663efc01c820304c206c484340438a3210947378e790b3e2a4a00fc0170a321a5c2f98288802f000c00b8519003e0d9c2fb8003046a0e1c8b685010e4a138428c84a3008646f428d897b0ece1d3c0ce80531325010e28084e101e9007e2808003002e1c9427084a3237a146c3b287670ee23adc761872d003e071402183851d9601b2021c4e103aa000a00fc5190d2e000c11a80150ea1005e00b80f10946010c05c850109c20e1416d91cf0a3a1d943b386db003d02e625184e10245010e251850109c22f3c69f84a306c1005e28084e101e2128c021851d0eca1d9c36d8017070a0b6c8e7801f803e124405c401f9d6e2f0c7668ebf0a0213841ad82c50eb64b640d180830042048406680cb003d005e280851d0ee21cb43b28eb703ee412c00b41f7892225b2021c4a30a02138400180430a3a46f43b8872d2096334c55041d783ae25fa024c0d3009225fc05c8ed5160d012687084e10e2a075c0fb82f5108a01220fbcac91daa2e220ebc9af05ea263a0eac1d5134a3d2c4be41d585be1fba065c413019e032c38586a908d6180c21941c589463c1427081c480db01b45a541c5a0961f620d7c36707120e5c81e814d0292057c607419d82520ffa030d02d0205014e11a8015070e0d9c790910122da13dc33e85b90cea00040308847016e036406e805303fe49fc28b415187724a9a011c0230bd904ae24c8752824f06fc5ea411b89420f6a03ac0dd00e9043e18f81c4821b141c8c9410581722a7a069c2c30ec502de08d82c080b3117c7ce40538cca172a009c17b0025010e39282d08007010c00184e123de4bbc31c8a54809349542224043800601244ad84e112be17443b28eb7227a255a001c0030086016428191ab09c20432021c0590a0646ac0824003808601fc001832100b214641a2837109c20d7c09381d50926047c05b404381e20164029812b09c20d7c021810513e2034c50d404380b204ac021844100a614640a8810f035e1a3c5ea8d94821f0d7c2708503161a28641c2810e82a304ac28c85a90d1e16846f1412d81fe40b2095c00300b2010c029836909ee16a48aa84e106be04ac151827709c2140c25180b70a3a1da4356859d1b1a0b24167412b81e204142709135160d0416251810480b30164024812b09c221dc28091b524b622a2095c00300920164096812b06d2128c29087651d6e14045f48f210acd04b63db889c80b304ac00183212156010c02985190d1e0d141b4838717a20162095c0490546251c4a5863906fe138425186c680b301fc11582230b163d5402c81030b4609d496541238a0234fc3de404380860124091896109c22192091c04302460b1428180530fa61d9475b913d1479048e024804300a60b144aa40438092010c091812b040e01240218123025613840fb412b9146))) (q (q (ReplayFast.packedGroup 6 0x2b6c1878fc31569021e2f286430de239e200fc01f215e062413b8087159e2f3c8d982871565021e2f290af154a01b477787a10eae42f455f401f80da42bc271801f154e142c1ef8087155610b404d87e50895026e55586fd1f8604ec2ad8aae810f2f3c8d987e50182152a00fd0af00da007c04d8ab5010e2b5c25483a115320c1c15a8ac10b3a18d2043d0af003e01b404d8ab506fe18f413a87a10d5a021c560409b8dfa2f3c7e1813b15ae156c56d401f86fe026c00f861d17bd026e1ef850b0bca0dfc03684e315d603048d98bc500da42bc04d8ac4803f17941bf806d215e028c00f8ab881470f7c28584e3178901b685780a3077a2b5485780a3077a2aa41bf806d15ba12a48d9825101822bac56643bd84ce42bc25582e90792190c1de8aa715561dd47ca43bd8b3a17cc1368ad70c72127474285a900fe166435180bb060a3b8c54c426d8b3a18e42f28e631d123a5c1e9826d0b51028e13390af0a262a8c561837f0c721a9c25582e90846190c5628abf0be60f247818ac11cc6141c88884eb1d120f7c065879e81370d541ef84eb18a61cf41f691210146026c2de85bf1df21794285879f0f461c145eb86af085e10c420b83bd077e150a143c0c1215e144c0c4817906f209dc92785e50f3e1e8c38786af0b462b4c33284f3157e3d8c8698acf07ba135c5528435159a12a41d08287152d168e0c48277249e1e8c35785e5018242bc2d18acf1ec62afa2d1d0af154a12a417483a1159a480454b418f8b82063a2ccd0c712e1160e0a5812f2305002e07d800a80db18dc0364581a13e1acc7fd457f8a8a48ca27cc7ab12ba170c4db432d919a2f4c27c85c508390c5e18b83210b52324a18bc387066a0e5a160cf0b0c26118416083eb062e0cb431c846e824b00dc18482c309da0492068c31508d6034408245218afa148418782c50a3115f607084fa89b318dc7ca41a387b60a9c1f940f78f3e1e945f286db1d861bb486680f6831f0d8c8788b1f1eae1e340108ebf0346063426c818e8af708fc82345678b820d3a1d1c15f0745000e00190a68453000c11442f380060bca01bc003006d158e0018bba8aaf000c84c45418006426a10dc003043514fe00187828a47000c6414521800616ba28fc0031e35147600188508a37000c3e545198006242228bc00311cd140e0018a388a03000c4bb44ff80062b9a27ec003173513ee001891689f3000c49544f580062ab2274c00315e913860018b4289bf000c59d44dd80062cc226dc00316ad12de00189368947000c4e1449f80062d3a24dc00316f112560018a8c8923000c5c7448f80062df223cc003135911ce00189b488df000c4ca446b80062622234c0031345118600188a688ab000c5b5444980062d82222c003149511060018b128867000c47c442980062c0a210c0031649107600188d48833000c52d441380062a42208c00312c9103e0018a828813000c534440180062a221ffc00314490fee00189f487e7000c4ed43eb800625421f2c00314010f6e0018a0e87b3000c51443a7800628721cdc003117d0e060018b4886c3000c5104353800624ca1a8c003127d0d3e0018ad0868b000c56c434380062aea18cc00313790c560018b188613000c4e442fb80062e4217cc003170d0bde001892085eb000c58542df80062b1a16dc00314e90b5e1c2850f0b4e1e7c3738bc3031a18cc46542d183e63bd2167d29f1dc10b2609a862508b901b62f283bb093a01b2052c0031702029416484a916fd0b260018b81059226948578abd014a124c5b185070c6e41d43d087a316ea1d5c357830885932dd45b183bb014a124c0d8c3850bca18dc03640a596c602945bf849d014a06c2036c5050d161e843d187570d5e01b423741b196ea17945bf86910c6e3a2c3b98e90814b000c5c0851116c606c45bd86910a6e128405241b180062fc45c041518f4a1bb43d186af0a1a03442f5861b02a21082052c003170213c4277908d212233e41308003170213c45b68a6b036202946a142c7865e415a162c0030a7d0b0691a926300063caa152c00309d104960018977132a26245a989c8814f000c0208b7d00062cc401b8b0306fe000c9348b80810b13b41ab8b390e0618bc23c87270e5216ec2e086db22d20494163871b010a029c35f829b0d390a7e31f818c8533000c91c428983da0ec213bcacb215e26c213ad0751df225c4553425189e20faa0eac87102050106153804082571cd4709801c80a70ddc276835516720a7c2e6404180a601040018c6925022e9409590af05362b92095c379138e1ea409540418006014c1bc81d5164620e45928a4b0c6e141c88880410f3e1e9436d86ed04a22624392829b0209075602981d504ee261c857827483ab1a441bc850705320a247be8bc903a90a661aa837922221e7c5eb87a50dda3b0c36d85070c6e0104878902104a216e414c8f7d17922c3a14cc98112aa108c14c853884a30d8c276837904a10a264c5855915ed09464128be482572e845aa405384a2014c0018037025616344c382778f522bca095c2670e4a0f24321812b04eb0a6c54e412b8be60de431b91110f421ab409585e51cc60eec14d8a9482572c1c5778087861e1a8a029c087000600dc02984ab17d60d4418a8c6904ee143c13a826901e204aa13bc31506a23c7c4dd41c780fe448a029c31518d2) (ReplayFast.packedGroup 6 0x1a1c3d086ad19e610cc05d82f681f712a410740df8c4a4a92065c4fb0a82032c06ec50b06a501061c78040817b1a6406f40b7a46a08d41c3916d016e02f481640b780c2096c8b68387046a0b2c81c8367005a42bc07d831701ba1f841a680b702c607540b781170c1a31540ab41d590aa0b7484a825c82c7036411a85310a4e14b408584d7016616d444783e681f708d4911922d02124a2c298816e817b01e407d885c805b0e1c01682351e4645fc1b3916d059612ac277825b0b52324c1a68847086e182406c80dd101900b605e8fd5070e00b4199839704760d048bf90af22da12ac790827502c601cc1d1416397aa042413d88ef0b5209dc321801d1f1e1e3c4f88a1b18c6252a05ec02d047608f41a4834709de018485784230a6214a41f384d7087210d43fa80bd03da04cc0b740bd817a0752016c02d02c6018412d85290a6242bc1c3916d02d204b40b78177245a0e5418b80dd069a0e3408b82d902ad05a61908c8882c700b42778061070e45fc18b916d09561a9c13a845d0992237c2b786090c560d343cd8395191231f2016c02d02c62b7c1c390e303fd058e01684230212037456f81fe805b0e1c016816301ba438c0814163805a0e1c097813310e2428c911402d870e45fc857802d259602f406c86232446417c19084ab00fe05d435a879b055618ac16f4061870e44041cf839d06620ccc190816302d20ef4097813310e2488c9658060877b0e1c1cf839d0662058c7c18169873e0e1c1ce833102c60ccc1908169215e0ef485481ed05960eca0b4c39f070e0e74198816306660c840b4812d02de12ac1dec2cb075d05a61cf8387073a0cc40b1853b095605ac848810a82c7108c29c80810a7613140b1816902390e367b383ca870713cc01b432b890a3b2a188c31125ce287a188c5c30b82274a17cc01f06110b7e16f83b285db2e142e28a7685bf00d476242d9894a0a2c30690fe857b213c3e383508437007c2be41bf86d60af40df82ed04b9063e1b1821b0a1e13ac2e083630eaa063a143cd8b2582411467b427788f634341eb83d31c8509d625e905c84db44a442642679fc63c2a128c46308ca361210dc50f250d07d63218a930039037e2d480de839715bc1c641b98bce179456541a3959209945c44193800645420b9c041141a25245038a0913c60f7c27586ee829b0d1c0e54039a2520ec476f8038821f1fb48c540df8436378a06dc499085a157a065c379128502c61b184ed0c2e06ba055c5110952130a053c0370d1d00ce019850305361022019c291054e0d0a00fc01f006e00cc05380ab0be61c9445a8f3722da05340a481630d2a043c79d81e103ea068a055c0a7003e33cc06580b0814f00cc00f80a7116a01fc03c816102ce05ac1148389207a0e5c0cb81730785029e00f80ab016217cc60380a68163007c06d80030716037c79b86230212040c12080b10849036e00f80370d2a37b2055c01f002a0e245e780cd01561094085810901be000c2f98e471a260f547378031207d02ae00f8033006e036c05880ab0482064c81e40db803e00cc01b810301b6064e1e18bcf07121a3c25683110739036e00f8bcf00660eac256406d9cc217fc72d40338066053c8d9859101b6035c21e8805003100ce00f806d006e1a3c019410f81be428c5d9928881470a5c14883f2806742ac019406d803e029c00f80370d2a01b405180cb02ee3b8c0ba81110262053412083c3049e38c47c488e2819722d403f82288147007c01b869500da005421280a300fe3e9c17e81748147007c21280370d2a028c10d8e728147007c21280370d2a3cec2bd8e7b1cee000c392852280db0c7c019c21b0c86064c2d48e9e803f06e405180330196028c00f90af0bce17cc087806d0956190c3d78f7b1d2d032e051801f215e13c4211918b0bce17cc32187af1cf100ce254803280db42bc2f980a3003e179c13383c9002a190c0368b710c6e1274744406d8c861364321826d165d005613b81b904ee028c00a814f16be007c2f3813b215e17cc17e8b5b0c8601b45ae84ab04a2032a00ac2770a260654060819706e20cec051801f053609d45ad8aeb16b23df400a869080f714ec7e08534806742bc13391b3029e0e842c880d7109210f400c87f5008605d4019832300f641ec168848c84ef09dc16f82870e4a0b6a143c4df006e0bec17c827fa4523bca13bc03705f609dc17c900b0f3e3b0c7798d1905b509de14d844883730a6c00f410f8146007c2ce859f021e0a6c502410f8b3a42bc78185f31bda09dc133807f0b3642bc289827f03c6190c08782270952053c174804303721a8409c427f84ee028c348836f00fe449413390af0b3a3c0c2f9801f050e14c416c91b1236609fc19d80fd1e9e0f0a16cc3c90536032e5af82d916b62d6428286370f3e13ac1ef8e6301963a22143c59d0536463473c4277803e028c2ce827585360a4452f40a3979e007c1c185e70712028c7598bdf01823f0c931828704ee1a143d087a305221c6435782751ec6142c52c832b14910a1e31b82910de909de1c1829114e629dc9348a4084eb2a0454292691489028e5e790af0be616a400f86430bce013c6ee859d0b3e285a04dc0310215021e67c882080db18dc08687591e4d007e85785f300da007c27884232316021c5538ac115ae25c431e879f0f423b0c35690cd0d46)) (q (ReplayFast.packedGroup 6 0xdc1c181370846023408080ff03523ddc80a85110a9a004c014825d046e1fd20d4c0150b3a06a409b80370a62023403f91fa835300dc09b808d0706072c288853706de108c07f81010cca01fc03c80730b5206a40a6848904c6057c48341cb811a01fc10b864303ad046661d8f40822b045408c816e811b00dc09b836f0846079c1c1836f03961a0401b8137084608d4046825502061dfc00f81d4839700dc09b842307060dbc12085130a523d041218235011a095408181d50395090e21181e6848309041c18037026e108c1b78665029a079a120c037026e108c33284c5099a134422b83a4847b0bf40b7423b8be6005c3d78e88845f090c1f380930205085e01b813708460dbc8bf833b03cd083e2ba801483ef09bc3dd41db8be60f120ebc01d03ea0ab43d7413783ae04dc01b836f00f2072a0ebc137006e099c5f541d5815e075209bc137021507565f782e0826f04dc1b7838308161a0209bc56f021602cc05783b281bf04dc06f41cb8efe072c1d941d1806e03720ddc38309e603720d4c4cd087a21cc00c40299eee12a40148f770a223fc496b81a9009614d20d4c4bf0fda21cc3e8404b80963dbc84381a387ea3dc20cec3bb0029066615482af07e5034606884fe8303167400a41438c6e0242092c2770029045e02f878a81f7024c3e44015822e00540ce814313320494486844901f6301c0eb4143802a0674092890d01da2d6a092c11701e2067400a812503022662092c015033a1124254850f033a00542248511024a18e48d38bc301821e8c3d291370d5e1bb45ac924d02762d6c13285e507be2454558413d894a14443fd8142817703c40654015827a454c08b8015015604f485485df1e0237c200ac13d002a06ec17b4015827a005423c8125006e0bec8a9925505e9005609e81bb002a02ea09ec13d02931a3401b80ca827b049409e8bcf03ee052417d85130dfa005409d89710f421d5c0868b8d232e1a9a0a4c13d179e07dc092836309da068c28986fd02760dfc8889269035e156c0ed879f1d8640840d4814921d643c43538199160906a653881d503a1052618e83650c261bf40a4838901c62f7c2898bcf02f2096c9318d7d0b52090410b822f01260d3429684ab035107de00a861083b71dbc88841d583321a9a0d1cbcf024a076c92f8490827b068c0ea82fb170a13c40cc813c83ab068c3478125022e1444254820f134e449c16b879f23222e0a0d1c1d50345076e00882da83ab171c1b181250d1e07544ad85d3182a22743c680b71d6e45620d1c12505f626bc31c8bc30f3e1b6c5e58a7703b6248c05b81a283b743bc20a8ac922da2c320eac3850ba6063a0e8c2ed0b82170c53641cd8a1a0ddc14f8c20833b0674092830f06aa48f478c419d833a00541aa89a90bca1b341878124836b073474e81b51d4907360e686490caa3a420e6ce9f0c963a1a0dac64f1d1d06763d48124830b143c1c28ebf1d6e49343439139027618cc01f8056830300544864163a10e4b420a1c28b107a11da092c143164e058c00a8125131d050e0a18b3502c6137c0788015131e0604364868d031e2cf20c0c4df02c601845518143166a00540c0414389be050c0b1c163164e137c0c28b3d0d1a23fc0ce9101053a2a8a0cec8ff055229420c2c36311fe06148b98b34830b06144c784ed02c62c9c47f86c9166e311c76a86e715461b6c80091a114a1061626f80fb8a2603ec08b4181931e099459b4163856223fa092c4df024a2cd40a1c4f1084604f2092c125166d04f68c58116824b0d54092837918de23fc75e82ad01824a244fd412589be04942118b3701da23fa092cb3506f22cdc2138ebd1df203043cf86db12520ab404b90a313f5046e1d992ff0761045e87a855081ef3b7c2b781b508ae0f8c1d940dd858a020a068cf050f1a3adc27a8ed70689004600880ca81870d9c3bc4011806e1a3c061808306ce00dc60f90c1073e0c7400881050a0213d492a84fe80230e7c18e803701a2004426d40d186ce0e741b8839f063a430460f80372156034418484210f860f62068d0ab01ba11ac27680d081bb495409240d18c722d4c89383fb062a03443d087a3039a17ac38c870904f20dea008c4e900220e02061c0f1183e030a062c0c501c1032e04180e1018603165e782a48187030c2378083058a11ac1ad856301c2031436c8781082a11cc15482c10821031631c837f06160ad475b8717033a1c6c34283010a0208b48c340c38106030c07683808187469c04180c3018a0d1404180e1018a0b141c391cb0629020e28d80dd08c214640b182c3010613b41b1854101ee449a041c1630196045c06e83510e5e12dc230851906fa1504287868717ca1e7c3d087a50db61c7c35686ed249a04f40a1808306be107422d916d03b5020e273851b030a060c0108083110a222408d82f682c7032c06e843306b610cc28c84610a820c4c0fb41178d2e146406e8461022e2eb41a883690a82143c88b829717d2179c5f2809107361e7c3d08fd706421b6c38c81d108660b9c25b84e702c60d7c0c0841c82c7139c5f487a10d5a1e7c36d82970736060c0c2809702c60bdc20e859d196a0bc48fe41d186fa0d6c15a830b04e607420b1c31b0579045e06e84610a2e0e1c8e5916d0865037605d80cb89f60d5429080ca8177146405d8bcf012102ee06e837f0c72) (ReplayFast.packedGroup 6 0x3460688104819b033415482b1043600445e78cf3033208542228f2106d2104c0588418819b0e2c8d8828f019a498c146428f871646c4321801d0c6e0852066c38b23620a34078838b236245fc30881c50a2603342d4828f046a40e41b380951fb604940f380310756100c410428f855e0aa42d489d5030206746de428d81e22ea2127c31507020c1c023421581e2015c3d690ab0f21054e1fc83e681d3022c7d6815301d1077e2888f70838f01fc2d440a7814e10aa0d8c005076906167bb80690211046608c818509c206c41b5830f06e60d5c1c887291d6a1c4c1a781b705260e9a0d8c373174211020c2c119071e13f4009881a823304641aa901f14a505960c2872682bf18dc30841198e4e3adc9278a78817f0a84888408982761bf2024c08912c204644cf8049017e2712024c119133e02244b0815f06ce264c1908f211e4625cc19c84ed1db22d4c3cf898511160122044c08911460a3c08c899f094625cc1c381b122fe27120afc94d01120abc45140bf8112228c251868d22020a744b940898112258405f815f130a264c15a8165138a02244b085c30232267c1ac824922b60c2c38886ad05a6197c08f849302d1059604489610232267c132829112e5022625180130112267c05b8973138a13b40af898516a6264a0afc15f02ca27140e3899f20be264c4b98ed90f3e3b0c148896109da19b20e3c08902cb057c25181650232267a0b2c68d18d9057e4a68165133e057c4e28265052e25ca0afc15f12c206c64c9827f13710596146815f8946004c0af8973016e02244cf415f852e253208cc28d0112004c15888a2811327141bc82a712c20ac415688a3129a04644d985c10112264c7ab8305060e025c42789848233128c21181c681eb00dc17c40cb858a06740d840bd89de1a341b481190a75025604a831d02ca014c0af86fd02d616a405e85110156032c10b80f503be3744164898515e22c8414b912706c62a6c3cf83871d8630547798b0f148e44dc1b3885a83bf014c04a85a9017a032c10b816b02be1bf40b280ab063a03d40ef82150492185c2878b51244a2b8415782a311f602dc545421580a602542d480bd0196085c055831d02ca057c07a85df1bbd077e09482c91ad103d67628fc5007d032e0b5815f00a6025405e80ab063a059437e830501ea14440c081df0a1e300c4f780cb1405077e4a280cb12a503d63098ec5040d032e78286170f261ab432e86630c6618e41648fe713f902f60c0809502d6014c05e86431eee16a40af81cb01ea108c73880cb0f1d03d62d48f77039613c411b8611012217543c840cb8846032c73840bd8c8606040298095017a16a40af816b059600743c780cb852e0a8c37880b70de902f604a85a900a605ac05e86110c860b140c086371d0902f634690ec812b014c0af816b02ca02547f080bd01963ba204ac5a9012a014c0af816b02ca096c0c08c251ac237440ef80f5058a253c15689a083bf06040ef899f055a25320efc4430f12377a0edc89b055e25220c4c09f133502562d4802b00a605ac0b2809504ea0b6c127821502d6057c1788f7702ca014c04a827505b6093c02b812b03123c1c0ed82f112d1025617d802b149a30ec178805302d60594039824f0202199c1d98f6f04c220b416c85450ade133421c87f5058602540ef92a51f1e01044e842fb82d60bc40af8f7705eb015c321812a85e316a4029851102be05ac0b2810f05ba43cc01582f11876093c2029051042a21bc3ee83b5210e10ec2a282fb05ea1a4217dc82d1f1e274415888aa85ef3e3c4e542f58e8e0982178c02b02350bb687982dd897a1fb47f88c4c85b700ac1d882d989de182a165cf770395043e28882750aee043a161c8710571093e029816b00e601e40af8165226e13142118fd10406093c95183228407108c29d9137098a13c4426867508ba44a20e8c1811ba103d628880f521fd07061648dd0823b0474459829711b90476157829d13c5032e0b2816b02be014c05e8513032e0e2c9108fe0817b144c0cb83391fc201e407f83c304ea0472029c2a50176020c05e831d0022070401b807300a6057c0b581650b2a16a40e880cb11be3f1480a848c83a3177c29f884b0bb1032e21a845d097621b205ec0bb010600dc05e406780223c14222405382d6019c191830507b60f941b9855700e6032c1f581d107b20b0c94e80530a1a0d82065c1d107421a4c10183ff0c860d841e4819d1cc9019e065803707b213b418e83fb0c2e00441f983e5259e1e3475b806724a60faa033cbcf12e20ffa00ac06700290b262508014858b127400a42c1892e005215ec3d500290a7e1e9801484f70f4400a427987ae005210bc5a10029008e25380228397085c0e54277861e48f20a6c3490299043e254810e84e716e419640db86f2036a043d091010d06f627b82c8824f06f409342678aca3e4a132c931006d06ee0dd92bc80b301642b9426386c61352057c0af0cf503de1ae867281eb144401f8ec50b260f2c00280f6818f03d40634251883e12d420d4243855a0a9c14d89ca8483170450342378f5a015c8c08610804710d441e8fe70296008a10bc2511afe11b4742412b825631420ebc4ab1ef5075611a8367070e0d320e5cd791c9a119c72e41a987f23dc209ec79b027904de7b792a92056189c1d9808d80563b8a009c36f0cca)))) (q (q (q (ReplayFast.packedGroup 6 0x2404069890f06fe2f3c0488fc324d224b2069c355120209dc49240bf9af6119c732405980b223241aa88cf04ee231a05ec355057d02260b2904a80b3016404880bd11ae02241b4917d010502f602c8091017a23445e78893118e0a8489340bd8106016404880bd112613bc2528fb104b6034c21340bd85ae020a044c0830a220cf419f8371070e0e244618893118e143c31c80890d1a1a1c46b879f1d86433446884ef094a10d426b83dd02a2233a044c083215223441c48893070e230c767879f1d86022486688d6811302ac041405981be232402c88d1011202f446383870712230c44984710eae1e8476c408981061a3446b80bf064a0e143c38089112502f60d791791189016606f88c9035e231402c889322721e7c7618083063a12ac09a817102ee02f402888d71dca184c07c40598c6e037c46480830712144c7e191e701c612ac5e4820d00b2233a06fc0df11ae141c11988c681bf231c0d088c506da19940418373061e18ec2ac889302f2144c8a487a10e321d5c134838b038a065c09d8303021a0acc468834d024e037a134c38f015906860d081af84d20d6c13988d709da06bc463427381063f0c4638c67112509a604186130c2e01c446b425d8f52295212bc0c1012e3312123c8b1115e4954460423b88aa091c27040ff81fe29f2118c38506f211a2029c07f00a5083613985dd1bcd0116041804509564aa2022cf6f008a08341718035076e1594017420d85d608340bb404584620b8c1868045005d08c60418f6f05d605dc22782da84370ab408e4029a02a15140808029049508562fd8e4684230e1c1cb877d1e1901360268210814f14c4053420588fa1d2a0f1c52f0b49057e0af8b970b8a2a12006c30d08b2151408c800d079507663bf81a883ab0b1467541c98cea332a0d4c1a9039209ec15e8d1a8393341c13c8e4e8077144479f803b189906a66908e7f053e39620d1c643002e1ebc11d8d2b053e398a0afc5c30b8229e20a9c66703fe0b6a0a5c643003a36745494123857a335a08cc54707520f9a07dc123014903c666c827b19a903768488667021500de01b808281a7144c0bc81a31fa9030e1979004809f046422a404b9a3e34a413d8d0a807f3ac41b28339256e0b9409a82ce805f07cc07240258176030c01780c5007e0c8401281d90039009616883210c861f540f181f323e203c483b8025076a06a47d481c8807f02ec017832123e20e7c346803f003a190c90e8605201214447ea875f0b0e012c112403f817600bc190839f0d1a030c06280f10c66013c01f80d3066e0d9414985de81a70c843ea8511073e1a341cb833f05264a7c90785710c5210ec1e58486809f03c40af403f86420e7c34687d5059e3da4145402f818602ec062821b003a00fc055802f009e03ec92181d8809f02ec055802701e20c7404a85df01ba075201fc0bb0436013c0a9402f8186034c05d84ef06ce086c07882150a2200fc21a814b040a0e5c19d833d067e135c011802e840b030c07880bb043608547ea802701d600fc04a815b198a08142b790348437030c05d80c501e2034c32181f3201e02ac64981a91e86086c2d5831d072603746f8421b81a60d9c01380f11d620e5c06e809503ab03ac43541a98c8602ac28884ef21523f5421a81a909a632043a4901c8353190c21a8fd5215213bc055851109ae075419c833b0726160c01781a907ee0b1a017c367203a416412f808f1fbe00ba0eac643086a144427784d71faa02ac0f98eb11f8e0fd416f40c3818603140ea85ab03b20b4400e41d99e2236cc3298dd683ab02ec061838722fe3ac406288df2012285407dc01d1f02194c3288dd081f33b149598326819b1ad41da40c381760e1c8bf8eb104d20314190809501f20d9c11a80c3042a144412b80cd0bbe03ec0b7803b19a2081c1188d6281f70d9c11a838704ae056c245916503b20c5c0ea40cd81f20d9c05d83871d6245fc1908215012a03140788fd5019a056c10d80fa819b08d40b7922d20b6033412e40f981760e1c8bf8eb101e20a3407c82050ac2237c804828f052714447ea8023084d0a3e05d917f04290816762821481f30a34190809501760e1c8bf8eb10bbe0814062802701e2338443580f91ffa3eb469d428d8642025405d838722fe3ac4078815b043603ec2ef8ce110d603e47e48d3a81f7056c190809501760e1c8bf8eb1018a04bc09982150a2200fc0f981d91f8e30bc07d886a84370c8404a80bb070e45fc0628205042a14447ea803f21fe07cc2c9903505de331210ac0f114dd081619080bb22fe3ac406e4199802a339206ec2af040d03160628199002203c406e8205094e0aa422284010dba1062102c2a5033312a4062858d02a703c43d68611073e190c8bf8321003a0e1c14a40e186420382074c08f02a50386843822a819b00c484140c581c212a414640b1863e0252013c0c5019a03c405880ad020a009c0cc8056804f144c0bc84a92362053c8d9922110ce0cbc19d833f01d20c7c07d813902de009c7cf40fb89de10d487f80fb09ad03a68d8833f067646cc0a784a90a26489c4188175003203a40498eff05ba0ba410241998162117c146410581e20ac408e40b1818a03340788bcf19e63f0c3088105053a0aa451d8a2d016228aa082c0c501e23f0c5e7861119e60334931829d055e277c4f680b113c1) (ReplayFast.packedGroup 6 0x3ea039d1b301ae053c402402d805a0c74348402d801617740d4804101f6007c10b82a3028e01cc321802d0512072a039c6430396005e80982ab0205002e00b8079001601cc2f0840b10b1002e03985e100fe025403c800b00520864141812d03ed01ce0e3801700e600a409683c9018601fc04a8073005204b404480130d6a092c0f0820903e9022603f809500f2002c00b80b900e617cc044869081b33b7c0724079802e041c03c80d900e600a409683c90be6071c0618f2d058a060473340c39cde39a413d8e4680f300a403980d1002e041c077807901fe08d401680c2826f07fc11d40ff80e600a42628152818707fc1018168802f01fc2d4807f012a00a404b839f020201e452680bb00e604b406884cb0992131c00b80551eb604dc07f92eb0186092c939825904aa21cc0a040c38412030c009885306d605ca07fc0bb00aa03fa09bc5690c8a06d200bc07f012a00a404b839f020201e452680bb00e604b41e484c7098a0ecc09b81530d6a010415c85f9002e377413d806c8187090c4e8829113c5022671f81e10185000e044800283c7078c001403b8076000a127c6790005054e0a9800284930bb40014245a5da000a11dc2d90005077e0ef800281f303e4001413d827a000a0ebc1d70005043e08780028407080c001423584da000a05bc0b70005046e08d800284670b7c001402d805a000a030c061000508c67e18002815702ac001422f84ea000a03dc07b000508b6879800284531a9c001421d85ae000a106c749000507ee2618002839b42b400141c58576000a0dbc28b000506be3b68002835b1bf4001407180e2000a0d2d17f000506865e48002832747940014191a316000a0c7cbd30005061e854800282db43b400141699fa2000a0aacfd50005054629e8002828b3ec4001412d8a22000a094c527000503de292800281eb12ac00140f38952000a069c4ef0005034628980028177108c00140b98a76000a059c5370005028e29a8002814314cc00140998a56000a04bc529000502162798002810713c40014029800644dc03f809500f200a40428da7010636aa042c003226e02146e38c3b2082374c2ff8dd0810b000c0149137010a025c61d90411b7e17fc6de4097820201e403f809504f630ec8208f6f0766363441682610ade04dc0fd89cd1bbd021604280028053405c001913700f201fc0398029010b1a9c06e402980062934080902f1eb240542c28055005209bc416826105ed020e13d903f1b59019e0b8816f00fe025202ac0f3002608fa029c5b1045d013e2589128808f000c211810b0212049489b805b0a2210343c58858807b0af468a4037800613241a584d3099e13041cc81e30a6d00ce2c780118796015405c4003817600dc00186a502a2000c05d8083002200dc0298387007a104c2088f61083211141b180670c2e0df415a830b0f1a447c38d91091d7e1c5c08f822d08023b9c24a8f5f094e05a4019813b232a48b201ec003007a011c15183fa808f02ec0418011008e01fc1908bd1045500f61af80030176020c0a88011008e00dc027846f0a3a136c2768ef30b860a8c30b878d0f261e5c1f28ebf0e223aac03f8321045606b41c0850d010a061c16a80970142026419482b7214603040c08191027600f40b687311a49021605d8083008e0c8403f822b006e136c30b801102a2047c094816902da127c25381ed0302467493e8e92809f000c02380bb01060ad4185804f09da170c30b80f7035a021403f83210455021615a830b09da185c2e180f70022054492a82f2809f000c04280470176020c01b82a307b2013c8cd4085800600445e84053800602ec01b8245017600dc06880110145013e05d803706420f62023c5a9008e42ac0014047817600dc34740338176020c0b8805302dd000e07a804706ae054405d8083006e1a5402780330be6000c114829b0a0213b464b85b90bfe159c9748193036e087428f8e3c809f011c15382ad009e02ec07a81510106021418c83eb08220a14932846a810b011c15382ad02aa03d405d808301660d842078285049e021418a40b386ae3b2c3cf87a517ae1bb405d81cc809f02ec07a804702aa0544041846f07023b2c15682a707ca106414282cd09d1011e07a81510176020c26e804708d20d8c276804f091e051441483430bca09fc069832b192e063c22a80c10b7208d405981070206428c163812c809f03d42768363008e137476b92650f3e10a476190cf0cde126c30984a7086a04d480c804e831f05442088419222e125207ac0bb006e03d4041404f817600dc041804f01eb03d405287a909b5013e0a8818f009e08ec239418f82aa02ec0a890f10f1a3adc0c7829882ab054411840d78a2a035c1e1815518b905967f7809b8056026a0a8c0bb003e020a093c01f004e244a086cff302d9038e47d82490c2a1ffa06fcf830766046422c4039805600e2069c363182a1e5439d85c109d64482022c045113e143c06f87c101a624b4276890121721e7c3d286db1d861bb486691a704c64932069c90101be23c4069890f01061a343978927008a227c31c8bc30f421d5c23880ab0121037e06f890f01c6139449340e38106011444f80df0112243a06fc045113e037c0488901056a0c2c0d2892481bf020c022889f015624b492a8900808b034c48780df11e20c7402240df8106)) (q (ReplayFast.packedGroup 6 0x19fc6ba40bb832a065c1c59220816f179c3dd403d807a39c204dc00101360ed2057c0f50002026c894805280df03d400080dc80a70004029885901360332029c00102c9003609481650216026c22683fd207d001666e8005001a36fc14f8dd2801b029c6f44005801a0604057806f1eb2001471081f1016e30a40298e6c816f3d6471080831852004473f8e6d07ea02a46f380b705fa08dc2338d82816f30a422f812d09ae11fc6c182ff00d61bfc36b90030c9635ac7c48e92800b00340c080af185218847b480051fde077c1fa8154801b06040578c29000f165c096800d0236001c00283cb180215141d78457046502be6528565049901be0c08d210aca1624057806f076502be2b28bb5185218847b48005076a077c1fa8d10815b120c05485930e9600341e58005023502a604183f5040900360068f82812b0f2404a83c6814b03cc07a8193079202562a281b080a7026407b83f5012a01dc23a800f87920f1c007843e807b00f472440338066342413d8d2680670a7c13c8e5c806339c413c8d148023002c008401f9cd6345c14f8e4a80230004085801f002204943be840b006200046e34031800200c414f8d130bf63442018c001042a391200fc0d301064242008c001014604b40c240018062004400083b9005e0322000c0a5002202ec8208000802f10d402040118066007c2a285650ad6004400b80a70111007e01980310206029405d830d0766001c002801f0ffa30048b0854d00a6029c3188089815202b40574053a57e3b8400b401f806202ec1d980050bea0c340528089012a05bc00f8052812b034c07b844d00ed00ce0528033012a16a400040958efa00c408180bb012a09f47b78226812b02ec6ac8f6f07664bec0028094814b02ec05283ae815f17f475040a9815a3a52052c0a50152378c2fe86b5014a02a405683751d4102b62ff85fb1d3102a62a28630814b1ad42a280bb014e01540088f7b0cce005a019c031006502567aa8226802300c40084089825a034c21a807783c6135c1cc80b2806302ec81a90911ede00c4205854701a603a404480f7089a01dc1cc84d680ef0cd41a380771895022605d8089020201f408080310176420404481d9206a336c04785fb0d6a3a02047c29f1b79022681a854701d215142058f6f21220f2c2cb812d030e10d40f18335068e01de12f92ca800302ec07a800080ab01dc02a80a7102236e466b82bd03ae372203bc59701e601567b7877f0ad6102c0448005012a023c03b80550796000204ac149072a214c2ee408f884e023a049cd1d1d0a0af472a408f99f2034c0b4822f039102262a9881102ed021e14d88ac80fb03c413c82bd1b7501e66ee8dd504f2337a03bc0550c6101d67bd83af0cce0ec42a2806f024901b601783b901e600e40158245036e096c02e406786420252014c12d01e600a403380b880c704b40a78f8680bb04b43e8848100b900e6079802b076a3b7c133802f077207cc65580e4805f04b4079802900c601f403b8201007201d41908267076a3b7c0174039825a03cc014803900c601f403b820100ea099c3339129076a151480a80830322084c12d83f5101201e40758549210e01b43fd827d1956089203cc0190fc624e4056407582aa061c21a842700e70fd4106406d80da17f42fd8e58807303cc5e7814f23621644124832f086a00e43484067845a020c2134063825a03cc014806310de4142031c067025a03cc0148063012a369a033c267025a03cc01480631b7a196c133812d01e600a4031802b1c9a3b7c32b8e5280c700ac829405d810605f47874041825a18c41688270805b091c44840138c620b4441b4001801604947b7801304560c7c190825b000206a40168f83061a056c031812f048a010407d8261039e01d46ac81a2805b002c092801304b60004033801f1ede089c02e802d00a707b40ab83b1022a08ea016c11b0062040c8508017835217e42ff85fb1cb60a7c6914001801616e43bf83750aa6014c0008009000a201400f80f902ae04b422b4013801600b40098073046209940c780ab002e154c0334073805a002c7b7812500e607640d48805006a01541ba81770646424c173814a80e7002c01681250b72018c0bb832324960e940dd4063810a19947c18f890e8200d4228824f066a025c06f84d70126023c081402d80163dbc01681771f060c342a98ee30a8a06a403183110b0207a2031c00b02ea05dc08882610eba02bc79280410b0202948898240805b002c7b78125005a021c031809700e601e40ec81a9100a0eb40188721047e424c2eb810310a616cc1978281003e0b8203cc08701a6322c7b785b904c240d4054856f023201e4033845108b2053419a81e680f316e40ad8d01064501ce005812500c6025c016808701a6322c7b780b7072a007c2f981e7068e08e40a68459086a019c32181ed22be07643bf85f900e617042f982c50302289c7968c9b1c1101ce0dc82c503021bac74b4063805a018c0058087039a131406981d9035204cc0188ccb037e0f02031c00b005a021c0e684c51ede04942dc82610eba03f481a8031015215bc35a823b026e3d340ad8063205206d2016c00b1ede17740d483110416002c2ee81a9062200b403984f900f20c741c9845302be0a8c1ad8ecb0f3e0a5c7618f0514ba447451d4079801617740d48311055a) (ReplayFast.packedGroup 6 0x88402640058012001c002801f002239ac73982791a2d0046310812d038a02840418f7a800b096c6ba80150032328468f8e87057a395c0088e9101e20fd420184051eb200146a28e1f03f201ac37d87011eda1aec0d9801b1c0e357484381df00d1004668f82bd1cae3284008825b0152109a00cc015003200a40258279053e397a014c02904b602b2014cbbd04f232c200cc015002235d400c8467004a04b42468fe7210e0dd410980051eb200a43278d28805309e47068d471c4a157412981d2803334b413c8e9e802b005400880290026009400c82d11d2100a600a80111aea119400980258002015a00ac011004a004c000805705a20052012c19f0022159481f840302a2404400982d1002a08da00cc46d08c6360200bcbab06ee062a006c1e50435002e008800781ea001c2b2809b01e6035a003c0a5001a029c003800b19c90036006800782c2001a005cde3057a3712004c009077200bc7bb4009800e0024000800b084e01b417a400b800e043c00582d10051002e0008009000e043c0958056800f03cc0048007014e05ac07a8f931fc635bc7bb82670002015c00586450039002e2368578801302bc0054007800e002400b80f50c8a3e4a00bc001000e039402b8f771bb637142328d74802b02fc72b4009800e3ddc00080e50185001e0798248800300241cf8009000e03d400b80a7210e0254000816101920f343184001802e001c07a80a7012a00043d680151f2619144014015802e001c07a8009014e025408680c8801b02940644009800e002404c831d000203d40068071031e069484491b70ad20cf40d38607004a109a006c001002e29ba004c3210b52019c18e8009002e006400680151526077488c80b711c9005619085a900ce000400b800d02862a4c00a8842801b001c19085a900ce00aa000c009000e005c000800d0642019c03785a90212448c5ea91770c860a1c549802b814a00f2006c0070002096c07a839f23e200ac03f800c805700ac00080170b5200b432180311526085c0f740318b520604738402d801249ba015c0010012001c07a801702ce05740858109035a022c01585a9239200048898a930c86025401e402b8002001c0b391f1073e096c07a800d801a0382004c387034a0022012c0f707ee01da004c007004a029c855838722f24404004802b005a05ac1cf402d800e03d400b802d03263d242a281c3029500b62ef80a7005a377c6e082bd19c900b647d8199040d00ae1c386310b521df42c58f0d1e41009600380f5004a45b42ef4025802e190c004861122da009431b8e7c804b001c07a8009018a23ea004c025000e03d400080610102096c094817b0012013c0294025800e03d4012806100aa014a012c017004900a67bb820e800f001c00b800b004b00940d54007805200b400b800701ce416c0a54007806a00b400381250002005c3218032800f005c26584c9005a00ac04b80072076100c044402b806e0c8479f831d20b6005c01680b90056016c08487ad11de40ec05b864303aa39a45498030805700ec402816f006e02e41ca8393019a0c8479f831d099613240168017079e1e2c2a7854511be044c1a6802b1f5615fc42c402b819a00dc18e832120b6005c068802d025e00aa01dc0cd006e0c8479f831d20b6005c06884bb098a00b40ad81ed00be045c0ab83cf0a8a237c22e802b876e011c3218f97050600740158a92806f0344016801702ee05d41cf8111012e055c02f8124806b00b400b80111e92024c0774033806600940a1402da02216a400b832100220064318877d0b16084405b80250286398c695829f1d1100663218017805200642d4832101e60104318858b087a005c01c822323c205da015c06518be038c0634019815600ac016802f077203cc09680d3003210d45dc824502b221a2016c0390057009401a800100560c74190905b015603cc5e7802d0b3e00dc21a803b199d00de2ef88fb1c1607f46924035804a00ac18e832120b602ac0798bcf025a08a411785df007600dc47d8034806f03cc008403583d600b2015c02b003200fa015c03701e605d40bb8111005604b401a813300f900d601a8138807f03cc0bb8175026200ac01b805d01b100de079817705c616aa015c4c1006e0642014ceb106720c741b28163003303ec01f825b011a0eac07a8011026a034c04780b102e200ac02882010052025c1fa840509ae115c21c888d003238c4348905f19e603aa014c0f501f6023c046806d1eee00a410740fb811a03d492581bd080608ba047c13501ea05dc18e8691007d01f602e802280e701f466d808f1ba100fe01480f5026a034c1168073016208f401f407381a603d411680291dc63ddc01fcddb1bc609ec6e2402981ea004409a80731dc600ac01f80291eee087c39782eb0c223dac00e920d1bb501ce18f85a8807f023409a80f51dc605c4015821f00a20bac1008625089e00fc039816881f31a44059408d81ea004421380d301ea00440b68055249604d40b4822f063a02348d140f18022109a077c05703f61842074c001084d03960008dce81bf12bc2aa40dd89da0d8c2848637070a318c799913917ca1e7c3d286db17ae1bb4131818c8127190c31b80338066024a015c01102ee00ac717404381e6010a06bc0c50355030e02b80c3003903360a480b8819336e40918dc88187))) (q (q (ReplayFast.packedGroup 5 0x194c01f81b7091a2dbc09d803906aa00540228016802300740f28dd51b76366c2f386370021002e22d8001001600845ba400b81060374116800a804b00ac531400b80160092001c1890005011612b80028087002c0ed4027804e000a020c0ed0005007e00f8808807f002c3d6403d8016015a01dc447000500de20a8002806b174c0014033a2ae000a018cbbf000500ae04e80028053027c00140238552000a010c2b10005004e14e8002801f007c059400d803e028a002c01f0106028c12d807308fe4212001c001000603a400f800700f5000e00f8007000a0e3c04180f90006002c006819b0355000e005800d000a0e3c00788a10026000c47982a70041004e00588a1126a087404891171205003e00680130016001492787a70e5a1e8c3bd85e5001e060430085b92496412c44b400f801e008c00240218bb60082011c00b071e032c02b82e70f5223aa007c00b000a0e3c001400d801e0034011806d00160014014892f09ca23ca014c0050016493c3d3872d0f3e1b6c28585e506aa02f4182802911ea12e448240298016139c9308183112e047c7da88828047003400f8023000e020c051802b001600141aa80290f52240a014c0050bca220c366813b060a00a2015c00b000a0a6c1568895080e2242011c005054e008600580588027007c0038005071e020c07c400d8016007c0078007000a0e3c603806d029e004c02180bb0d4204e418f800c8027053c014400f8016008c04885070bca0674002924f0f461abc20b83e10966004c3cf838f001e00ac1f4835517ae0084018804880430d54927879f0db6033c1538883255e060c09f802101a9008e005800f0122228489c800b114202443d286ed1832240a007c00b012200140118379016a17cc28386890f461abc007829b11c1003e00f800b0122141c12d8179000e020c0ce841707ba135c00782c51ca1008e00f800b012200142838bb7035e04ec0608013125e0b0421688871205004e0ce924f0bca1e8c3578250800b002c00089110bca001400580070356053c031818100263772002c00b0002244428588fd06fe179434487a50dda226c090924d00ae04ec00380050d22199401189130302004c0e04023803e001c0368023027a0b4403c4009801205fa018c50701b5006e000801a805f021463c4029800e00a2016c0850ad900ae1c2800b06f2226a00fc001003d00a60048174803f002c0968ba88037002c074801b010a001c0228145003d006e00580450036007e3ed899a80372db41b18b2906fe006c3cf8ec30d22433c0d0812680373be45b2400d820a002c0068087023900660b788050271005606f87e68023) (ReplayFast.packedGroup 3 0x1420280e8800b002c074808304b6001c00780091a6e0b14002803d202201b4699829f19850026004802b004a002412e400b800e003404180d300e900260048021003600a4000800b006a2dd401785b900221c741f7401180021e7c5e186391655002e010800116560004004801b006a2dd401484eb0c72445c5e1803f0f3e1e8436d86ad0eb600cc57e811f05ce1f345b7888514110026003800b0002310400881d1000b020c00682c5007e01b4039840507ea00140ef826b00622e9a002c083001a01b41fa801f00e6060461280ad000a247c00480188023002c00085a90efa0b448088631003a162c00882c50592)) (q (ReplayFast.packedGroup 2 0xc31c80211319000e00280010042001c001899b09d62674021893d00763c9c4ac896d0f3e1b6c38e803707e232444be400780020014005802103022674021898d1e4e17941bf879f0f46004c0038ec30ef625b4203860112fa16e4782835b06160ad401689a4800f0014010802312b1001602080010016) (ReplayFast.packedGroup 0 0x138001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26617 : (runProg 6 (evenMask 217) (s26617,get4 s26617 0) p26617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h63 h64 h76 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R Z5358 u91 91),Z1003,Z1003⟩,⟨(R u98 Z1961 98),Z6252,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z7516,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4626 u103 103),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1196 u88 88),(R Z5482 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2231,(R Z6600 u64 64),Z2231,Z2231⟩,⟨Z3209,Z7819,Z3209,Z3209⟩⟩,⟨⟨Z392,(R Z4840 u91 91),Z392,Z392⟩,⟨Z1382,Z5602,Z1382,Z1382⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6833,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3505⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5238,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),Z5745,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),(R Z7382 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4378,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R Z5392 u103 103),Z1035,Z1035⟩,⟨Z2003,(R (R Z6322 u16 16) u80 80),Z2003,Z2003⟩,⟨Z2989,Z7618,Z2989,Z2989⟩⟩,⟨⟨(R u14 Z264 14),(R Z4776 u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u24 Z1213 24),(R Z5521 u91 91),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u60 Z2256 60),(R Z6650 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3320,(R Z7845 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u14 Z465 14),(R Z4863 u100 100),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u76 Z1456 76),Z5636,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6869,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5262,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5830 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2648 60),(R (R Z7419 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4470 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R Z5433 u100 100),Z1095,Z1095⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z7769 u40 40),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z300,Z4797,Z300,Z300⟩,⟨(R Z1304 u91 91),(R (R Z5543 u100 100) u103 103),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2316 109),(R Z6712 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3373⟩,⟨⟨Z528,Z5193,Z528,Z528⟩,⟨(R u93 Z1493 93),(R Z5674 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R (R Z7015 u40 40) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3675⟩,⟨⟨Z930,Z5292,Z930,Z930⟩,⟨Z1788,Z6034,Z1788,Z1788⟩,⟨(R u56 Z2748 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4013⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4525,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z5455,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2191,Z6516,Z2191,Z2191⟩,⟨(R (R u60 Z3077 60) u64 64),Z7787,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z340,(R Z4818 u103 103),Z340,Z340⟩,⟨Z1349,Z5570,Z1349,Z1349⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6790 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3456⟩,⟨⟨(R u76 Z600 76),Z5215,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1509 29),(R Z5712 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3741⟩,⟨⟨(R Z986 u91 91),(R Z5328 u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u45 Z1886 45),Z6118,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2787,(R (R Z7477 u16 16) u80 80),Z2787,Z2787⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),(R Z5365 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u98 Z1967 98),Z6270,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2928 113),Z7553,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z218 u13 13),Z4666,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1200,Z5489,Z1200,Z1200⟩,⟨Z2237,(R Z6608 u40 40),Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7828,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4844 u91 91),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1415,(R Z5610 u100 100),Z1415,Z1415⟩,⟨(R u45 Z2395 45),Z6854,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3540⟩,⟨⟨Z724,Z5242,Z724,Z724⟩,⟨(R u93 Z1582 93),(R (R Z5766 u100 100) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4394,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),Z5410,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6330 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z2993 u124 124),(R Z7631 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z276,Z4782,Z276,Z276⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5525 u91 91),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u76 Z2275 76),Z6662,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3327⟩,⟨⟨(R u14 Z478 14),Z4870,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1473 29),(R Z5654 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2469,(R Z6873 u64 64),Z2469,Z2469⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5269 u100 100) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1755 98),Z5974,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4478 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1105,Z5437,Z1105,Z1105⟩,⟨(R Z2160 u34 34),Z6426,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u60 Z3054 60),(R Z7774 u40 40),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z314,Z4802,Z314,Z314⟩,⟨Z1321,(R Z5549 u100 100),Z1321,Z1321⟩,⟨(R u109 Z2320 109),Z6735,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3384⟩,⟨⟨(R u76 Z539 76),Z5197,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1497 93),(R (R Z5682 u91 91) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3684⟩,⟨⟨Z934,Z5305,Z934,Z934⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6058,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2768,(R (R (R Z7462 u16 16) u40 40) u80 80),Z2768,Z2768⟩,Z4025⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4535,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1148,Z5459,Z1148,Z1148⟩,⟨Z2203,(R Z6532 u64 64),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7799 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z349 u103 103),Z4824,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1356,(R Z5587 u91 91),Z1356,Z1356⟩,⟨(R u45 Z2337 45),Z6795,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3463⟩,⟨⟨(R u76 Z607 76),Z5222,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1530 93),Z5719,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),Z7272,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩,⟨⟨Z991,Z5334,Z991,Z991⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u56 Z2797 56),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z5371,Z1018,Z1018⟩,⟨Z1989,Z6286,Z1989,Z1989⟩,⟨Z2942,(R Z7566 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z232 65),Z4768,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5501,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2241,(R Z6618 u40 40),Z2241,Z2241⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7832 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4851 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1422 60),Z5619,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2409 109),(R Z6858 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩,⟨⟨(R Z750 u13 13),(R (R Z5250 u91 91) u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5781 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4422 u91 91),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u29 Z1050 29),(R Z5421 u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z2090 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2998 u124 124),Z7712,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z286,(R Z4787 u91 91),Z286,Z286⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5532 u100 100),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u45 Z2298 45),(R Z6670 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3337⟩,⟨⟨(R u76 Z499 76),(R Z4877 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1485 93),(R Z5658 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2478,(R (R Z6932 u16 16) u80 80),Z2478,Z2478⟩,Z3642⟩,⟨⟨Z904,(R Z5277 u103 103),Z904,Z904⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),(R Z5998 u40 40),(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨(R u113 Z2713 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4493 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1111 24),(R (R Z5444 u91 91) u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u98 Z2171 98),Z6440,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u60 Z3061 60),Z7778,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z320,Z4806,Z320,Z320⟩,⟨Z1329,Z5554,Z1329,Z1329⟩,⟨(R u109 Z2324 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3413⟩,⟨⟨(R u76 Z547 76),Z5203,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),(R Z5691 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3710⟩,⟨⟨Z959,Z5316,Z959,Z959⟩,⟨Z1826,Z6078,Z1826,Z1826⟩,⟨Z2778,(R (R Z7468 u16 16) u80 80),Z2778,Z2778⟩,Z4043⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4583 u100 100),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1158 24),(R Z5466 u100 100),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7806 u40 40),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z353,Z4829,Z353,Z353⟩,⟨Z1363,(R Z5591 u91 91),Z1363,Z1363⟩,⟨(R u109 Z2357 109),(R Z6805 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3488⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z5227 u103 103),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1553,(R Z5726 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨(R u24 Z995 24),(R Z5342 u100 100),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1948 u40 40),Z6158,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4350,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1025,(R Z5377 u100 100),Z1025,Z1025⟩,⟨(R Z1999 u40 40),(R (R Z6306 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z2962 60),(R Z7606 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4772 u91 91),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u24 Z1209 24),(R Z5513 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u60 Z2245 60),(R (R Z6628 u40 40) u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7839 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1431 60),(R Z5627 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2435,Z6863,Z2435,Z2435⟩,Z3575⟩,⟨⟨(R Z774 u80 80),(R Z5258 u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1654 u88 88),Z5802,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2626,(R (R (R Z7415 u16 16) u40 40) u80 80),Z2626,Z2626⟩,Z3879⟩⟩,⟨⟨⟨Z88,Z4449,Z88,Z88⟩,⟨(R u93 Z1077 93),Z5426,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),Z6366,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7721,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4791 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1278,Z5536,Z1278,Z1278⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6696,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3352⟩,⟨⟨(R Z510 u78 78),Z4887,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z5666 u91 91) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2485 u80 80),(R (R Z6941 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3654⟩,⟨⟨Z921,(R Z5285 u103 103),Z921,Z921⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨Z2734,(R (R (R Z7453 u16 16) u40 40) u80 80),Z2734,Z2734⟩,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4514 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R Z5448 u91 91),Z1139,Z1139⟩,⟨(R u98 Z2180 98),(R Z6504 u40 40),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u60 Z3068 60),Z7782,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z329,Z4813,Z329,Z329⟩,⟨Z1335,(R Z5561 u103 103),Z1335,Z1335⟩,⟨Z2329,(R (R Z6786 u16 16) u80 80),Z2329,Z2329⟩,Z3451⟩,⟨⟨(R u76 Z593 76),Z5211,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1505 29),(R Z5708 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7148 u40 40),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3722⟩,⟨⟨Z972,Z5321,Z972,Z972⟩,⟨(R Z1843 u40 40),Z6096,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2782 u120 120),(R (R Z7472 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4202⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4595,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1174,(R Z5473 u103 103),Z1174,Z1174⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨Z3205,(R Z7813 u40 40),Z3205,Z3205⟩⟩,⟨⟨(R u24 Z365 24),Z4833,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1374,(R Z5598 u100 100),Z1374,Z1374⟩,⟨(R u109 Z2363 109),Z6811,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5233,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5733,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2579 49),Z7364,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3827⟩,⟨⟨Z999,(R Z5352 u91 91),Z999,Z999⟩,⟨Z1954,Z6224,Z1954,Z1954⟩,⟨(R u56 Z2841 56),Z7495,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4313,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z5361 u91 91),Z1004,Z1004⟩,⟨(R u98 Z1962 98),Z6258,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u49 Z2907 49),Z7520,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4627 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R Z5483 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2232,(R Z6602 u40 40),Z2232,Z2232⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7820,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4841 u91 91) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨(R u45 Z2386 45),(R Z6838 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3517⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5239 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5754 u100 100),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2591 49),Z7383,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4386,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z5401,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2071,(R (R Z6324 u16 16) u80 80),Z2071,Z2071⟩,⟨Z2990,Z7620,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z265 14),Z4777,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5522 u91 91) u100 100),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u60 Z2259 60),(R Z6652 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3321,(R Z7851 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u14 Z466 14),(R Z4866 u100 100),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5638,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6870,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5263,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5845,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7420 u16 16) u80 80),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4471 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1096 24),Z5434,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2152,Z6414,Z2152,Z2152⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z7770 u40 40),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z308,Z4799,Z308,Z308⟩,⟨Z1307,(R Z5544 u100 100),Z1307,Z1307⟩,⟨(R u109 Z2317 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3375⟩,⟨⟨Z529,Z5194,Z529,Z529⟩,⟨(R u93 Z1494 93),(R Z5675 u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),Z7017,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3677⟩,⟨⟨Z931,Z5293,Z931,Z931⟩,⟨Z1789,(R (R Z6042 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u56 Z2749 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R Z4019 u103 103)⟩⟩,⟨⟨⟨Z139,Z4529,Z139,Z139⟩,⟨(R Z1145 u88 88),(R Z5456 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z7792,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z343,Z4819,Z343,Z343⟩,⟨Z1353,Z5572,Z1353,Z1353⟩,⟨(R u45 Z2334 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3458⟩,⟨⟨(R u76 Z601 76),Z5216,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5715 u100 100),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2550 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩,⟨⟨(R Z988 u91 91),Z5329,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z1905 109),Z6126,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩,(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4321 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),Z5366,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1968 98),Z6278,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2933 113),Z7554,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4667,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),Z5492,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2238,(R Z6612 u40 40),Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7829 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4847 u91 91),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u60 Z1417 60),(R Z5612 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6855 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3555⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5245,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R Z5768 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4401,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1041 u88 88),Z5418,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R Z6334 u16 16) u80 80),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R Z2994 u124 124),(R Z7632 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z277,Z4784,Z277,Z277⟩,⟨(R u24 Z1218 24),(R Z5526 u91 91),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u76 Z2281 76),Z6664,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3331⟩,⟨⟨(R Z483 u12 12),Z4871,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5655 u91 91) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2472,Z6879,Z2472,Z2472⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5270 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1756 98),Z5978,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z7437 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4486 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1106 24),Z5438,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2162 u34 34),Z6434,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u60 Z3055 60),(R (R Z7775 u40 40) u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z315,(R Z4803 u100 100),Z315,Z315⟩,⟨Z1322,(R Z5551 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2321 109),Z6766,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3385⟩,⟨⟨(R u76 Z542 76),(R Z5198 u100 100),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),(R (R Z5685 u91 91) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩,⟨⟨Z936,Z5313,Z936,Z936⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6066,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2769,(R (R (R Z7464 u16 16) u40 40) u80 80),Z2769,Z2769⟩,Z4029⟩⟩,⟨⟨⟨Z164,Z4546,Z164,Z164⟩,⟨(R u24 Z1149 24),Z5462,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2205,(R Z6570 u40 40),Z2205,Z2205⟩,⟨Z3158,(R (R Z7802 u40 40) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z350 u103 103),(R Z4826 u91 91),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1357,(R (R Z5588 u91 91) u100 100),Z1357,Z1357⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6799,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3464⟩,⟨⟨(R u76 Z611 76),(R Z5223 u91 91),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1531 93),Z5720,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7278,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3761⟩,⟨⟨Z992,Z5335,Z992,Z992⟩,⟨(R (R Z1945 u34 34) u40 40),Z6146,(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u63 Z2807 63),(R (R Z7484 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4338 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z5374 u100 100) u103 103),Z1019,Z1019⟩,⟨Z1993,(R (R Z6294 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2946,Z7582,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),Z4769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1206 24),Z5510,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2242,(R Z6620 u40 40),Z2242,Z2242⟩,⟨(R (R Z3313 u124 124) u127 127),Z7834,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4852,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,Z5620,Z1424,Z1424⟩,⟨(R u109 Z2412 109),(R Z6859 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3569⟩,⟨⟨(R Z771 u80 80),(R Z5251 u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1639,(R Z5790 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2615 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4425,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,Z5422,Z1065,Z1065⟩,⟨Z2107,(R (R Z6344 u16 16) u80 80),Z2107,Z2107⟩,⟨Z2999,Z7715,Z2999,Z2999⟩⟩,⟨⟨Z289,Z4788,Z289,Z289⟩,⟨Z1254,Z5533,Z1254,Z1254⟩,⟨(R u45 Z2299 45),Z6676,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩,⟨⟨(R u76 Z500 76),(R Z4878 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1486 93),(R Z5661 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2482,(R (R Z6937 u16 16) u80 80),Z2482,Z2482⟩,Z3645⟩,⟨⟨Z906,Z5278,Z906,Z906⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),Z6008,(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R u113 Z2714 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4494 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z5445 u91 91),Z1114,Z1114⟩,⟨(R u98 Z2176 98),Z6444,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u60 Z3062 60),Z7779,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z321,Z4807,Z321,Z321⟩,⟨Z1330,Z5557,Z1330,Z1330⟩,⟨(R u109 Z2325 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩,⟨⟨Z551,Z5206,Z551,Z551⟩,⟨(R u29 Z1502 29),(R Z5693 u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩,⟨⟨Z960,Z5318,Z960,Z960⟩,⟨Z1827,Z6086,Z1827,Z1827⟩,⟨Z2779,(R (R Z7469 u16 16) u80 80),Z2779,Z2779⟩,Z4190⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4590 u103 103),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1160,(R Z5467 u100 100),Z1160,Z1160⟩,⟨Z2214,Z6578,Z2214,Z2214⟩,⟨(R Z3183 u61 61),(R (R Z7807 u40 40) u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z354,(R Z4830 u103 103),Z354,Z354⟩,⟨Z1368,(R Z5592 u91 91),Z1368,Z1368⟩,⟨(R u109 Z2358 109),Z6807,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3489⟩,⟨⟨(R u76 Z615 76),Z5228,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1554 29),(R Z5727 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7305 u16 16) u80 80),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3773⟩,⟨⟨(R u24 Z996 24),Z5345,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1950 u34 34) u40 40),Z6162,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,(R Z5380 u100 100),Z1029,Z1029⟩,⟨(R Z2000 u40 40),(R (R Z6308 u16 16) u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2965,(R (R Z7611 u40 40) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z256 14),Z4773,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5514,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u60 Z2248 60),Z6632,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,Z7840,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4860 u100 100) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1450,(R Z5630 u103 103),Z1450,Z1450⟩,⟨(R (R Z2456 u40 40) u64 64),Z6864,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3589⟩,⟨⟨Z776,Z5259,Z776,Z776⟩,⟨(R Z1655 u80 80),Z5809,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R (R Z7416 u16 16) u80 80),Z2628,Z2628⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4450,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),Z5429,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),Z6368,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3009 60),(R Z7722 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4792,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1286 93),Z5537,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),(R Z6700 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨(R u93 Z1490 93),(R (R Z5667 u91 91) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2486 u80 80),(R (R Z6943 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3656⟩,⟨⟨Z922,(R Z5286 u103 103),Z922,Z922⟩,⟨Z1770,Z6024,Z1770,Z1770⟩,⟨(R u56 Z2736 56),(R (R Z7454 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4519,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R Z5449 u91 91),Z1140,Z1140⟩,⟨(R u98 Z2182 98),Z6508,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u60 Z3072 60),Z7783,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z331,(R Z4814 u91 91),Z331,Z331⟩,⟨Z1344,(R Z5564 u103 103),Z1344,Z1344⟩,⟨(R u45 Z2330 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩,⟨⟨(R u76 Z594 76),(R Z5212 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5709 u100 100) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z7151 u40 40) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩,⟨⟨(R Z983 u91 91),Z5322,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R Z1844 u34 34) u40 40),Z6106,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R Z2783 u120 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨Z179,Z4602,Z179,Z179⟩,⟨Z1186,Z5475,Z1186,Z1186⟩,⟨Z2225,Z6592,Z2225,Z2225⟩,⟨Z3206,(R (R Z7814 u40 40) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z380,Z4836,Z380,Z380⟩,⟨Z1376,Z5599,Z1376,Z1376⟩,⟨Z2382,Z6812,Z2382,Z2382⟩,Z3500⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5235 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5736,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R Z7369 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3829⟩,⟨⟨(R u24 Z1000 24),(R (R Z5353 u91 91) u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u98 Z1956 98),Z6238,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7498,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,(R Z4274 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4314,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5363 u100 100),Z1005,Z1005⟩,⟨(R u98 Z1963 98),(R Z6262 u40 40),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2921 113),Z7546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4631 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1198 u88 88),(R Z5486 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,(R Z6604 u40 40),Z2235,Z2235⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7821,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4842 u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1413,(R Z5608 u100 100),Z1413,Z1413⟩,⟨(R u45 Z2393 45),(R Z6848 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3521⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5240,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5759 u100 100),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2602 113),Z7386,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4390 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),Z5403,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z6326 u16 16) u80 80),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2991,(R Z7622 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u14 Z267 14),Z4778,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u24 Z1215 24),(R Z5523 u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2269,Z6656,Z2269,Z2269⟩,⟨Z3323,(R Z7852 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z476 14),(R Z4868 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1468 29),Z5645,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2466,Z6871,Z2466,Z2466⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5266,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5855,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7421 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4473 u91 91) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1098 24),(R Z5435 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2157 u34 34),Z6416,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3049 u91 91) u124 124),(R Z7771 u40 40),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z309,Z4800,Z309,Z309⟩,⟨Z1311,(R Z5545 u100 100),Z1311,Z1311⟩,⟨(R u109 Z2318 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3378⟩,⟨⟨Z531,Z5195,Z531,Z531⟩,⟨(R u93 Z1495 93),(R (R Z5680 u91 91) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R Z7021 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩,⟨⟨Z932,Z5296,Z932,Z932⟩,⟨Z1791,Z6046,Z1791,Z1791⟩,⟨(R u56 Z2750 56),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4022⟩⟩,⟨⟨⟨Z141,Z4531,Z141,Z141⟩,⟨Z1146,Z5457,Z1146,Z1146⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7796 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z347,Z4820,Z347,Z347⟩,⟨Z1354,Z5575,Z1354,Z1354⟩,⟨(R u45 Z2335 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3460⟩,⟨⟨(R u76 Z605 76),Z5217,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1527 93),(R Z5717 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z7200 u16 16) u80 80),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3758⟩,⟨⟨Z989,(R Z5330 u100 100),Z989,Z989⟩,⟨(R u109 Z1906 109),Z6134,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R (R Z7480 u16 16) u80 80),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4322 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,Z5367,Z1009,Z1009⟩,⟨(R u98 Z1969 98),Z6280,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2934 113),(R Z7556 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4675,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),Z5494,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2239,(R Z6614 u40 40),Z2239,Z2239⟩,⟨Z3306,Z7830,Z3306,Z3306⟩⟩,⟨⟨(R u1 Z408 1),(R Z4849 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R Z5615 u100 100),Z1418,Z1418⟩,⟨(R u45 Z2397 45),(R Z6856 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3563⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5247 u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5772 u100 100),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2612 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4402,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z5419 u91 91),Z1042,Z1042⟩,⟨(R u45 Z2084 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),(R Z7706 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z283,Z4785,Z283,Z283⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5527 u91 91),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6666,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3333⟩,⟨⟨(R u76 Z488 76),Z4874,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5656 u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2473,(R Z6883 u64 64),Z2473,Z2473⟩,Z3619⟩,⟨⟨Z883,(R Z5272 u100 100),Z883,Z883⟩,⟨(R u98 Z1758 98),Z5980,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2694 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4490 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1107 24),Z5441,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z2164 98),Z6436,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u60 Z3056 60),Z7776,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z317,Z4804,Z317,Z317⟩,⟨Z1323,Z5552,Z1323,Z1323⟩,⟨(R u109 Z2322 109),Z6770,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3388⟩,⟨⟨(R u76 Z543 76),Z5201,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1499 93),(R Z5687 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3706⟩,⟨⟨Z941,Z5314,Z941,Z941⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6070 u40 40),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2770,(R (R (R Z7466 u16 16) u40 40) u80 80),Z2770,Z2770⟩,Z4030⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4555 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1154 24),(R Z5464 u100 100),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2209,(R Z6572 u40 40),Z2209,Z2209⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7803 u40 40),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4827,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1358,(R Z5589 u91 91),Z1358,Z1358⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6800,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3465⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5224,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1533 93),Z5723,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩,⟨⟨Z993,Z5338,Z993,Z993⟩,⟨(R (R Z1946 u34 34) u40 40),Z6154,(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4339 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5375 u100 100),Z1023,Z1023⟩,⟨Z1996,(R (R Z6298 u16 16) u80 80),Z1996,Z1996⟩,⟨(R u60 Z2958 60),Z7586,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z244,Z4770,Z244,Z244⟩,⟨(R u24 Z1207 24),(R Z5511 u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2243,(R Z6622 u40 40),Z2243,Z2243⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7836 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4853,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1426 60),Z5623,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2421 109),(R Z6861 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3570⟩,⟨⟨(R Z772 u80 80),(R Z5253 u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1645,(R Z5791 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2616 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4426,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1070 93),Z5424,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7716,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z292,(R Z4789 u100 100),Z292,Z292⟩,⟨(R u29 Z1255 29),(R Z5534 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2303 45),Z6680,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3341⟩,⟨⟨(R u76 Z501 76),(R Z4881 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1487 93),(R (R Z5663 u91 91) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2483 u80 80),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3649⟩,⟨⟨Z907,Z5280,Z907,Z907⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6012,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2719 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4001 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4495 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R (R Z5446 u91 91) u103 103),Z1128,Z1128⟩,⟨(R u98 Z2177 98),Z6500,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u60 Z3066 60),Z7780,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z323,Z4808,Z323,Z323⟩,⟨Z1332,(R Z5559 u103 103),Z1332,Z1332⟩,⟨(R u109 Z2326 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3424⟩,⟨⟨Z556,Z5209,Z556,Z556⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5696 u91 91),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3718⟩,⟨⟨Z968,(R Z5319 u103 103),Z968,Z968⟩,⟨Z1828,Z6090,Z1828,Z1828⟩,⟨Z2780,(R (R Z7470 u16 16) u80 80),Z2780,Z2780⟩,Z4194⟩⟩,⟨⟨⟨Z173,(R Z4591 u103 103),Z173,Z173⟩,⟨Z1161,(R Z5468 u100 100),Z1161,Z1161⟩,⟨Z2217,Z6584,Z2217,Z2217⟩,⟨Z3195,(R Z7808 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z356 24),Z4831,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1369,(R Z5593 u91 91),Z1369,Z1369⟩,⟨(R u109 Z2360 109),Z6809,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3491⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5229,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5730 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3823⟩,⟨⟨Z997,Z5347,Z997,Z997⟩,⟨(R u98 Z1951 98),(R Z6202 u40 40),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7490,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4265 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4370,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z5385,Z1030,Z1030⟩,⟨(R Z2001 u40 40),(R (R Z6316 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2978,Z7612,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z261 14),(R Z4774 u100 100),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5515,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u60 Z2250 60),Z6640,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3318,(R Z7841 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z455,(R Z4861 u100 100),Z455,Z455⟩,⟨(R u76 Z1451 76),Z5632,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6867,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5817 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7417 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z5431 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),Z6378,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3018 63),(R Z7729 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z298 u78 78),Z4793,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1287 93),Z5540,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3366⟩,⟨⟨Z524,Z4892,Z524,Z524⟩,⟨(R u93 Z1491 93),(R (R Z5670 u91 91) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2487 u80 80),(R (R Z6944 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3671⟩,⟨⟨Z923,(R Z5287 u103 103),Z923,Z923⟩,⟨Z1771,(R Z6026 u64 64),Z1771,Z1771⟩,⟨(R u56 Z2737 56),(R (R Z7455 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4522 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R Z5452 u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2185,Z6510,Z2185,Z2185⟩,⟨(R (R u60 Z3074 60) u64 64),Z7785,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z332,Z4815,Z332,Z332⟩,⟨Z1347,Z5566,Z1347,Z1347⟩,⟨(R u45 Z2331 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3454⟩,⟨⟨(R u76 Z595 76),Z5213,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1507 29),(R Z5710 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R Z7157 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩,⟨⟨(R Z984 u91 91),Z5325,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1871,(R (R Z6110 u16 16) u80 80),Z1871,Z1871⟩,⟨(R Z2784 u120 120),(R (R Z7475 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4210⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4615,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1193,Z5476,Z1193,Z1193⟩,⟨Z2229,Z6594,Z2229,Z2229⟩,⟨Z3207,(R Z7815 u40 40),Z3207,Z3207⟩⟩,⟨⟨Z383,(R Z4838 u91 91),Z383,Z383⟩,⟨Z1377,(R Z5600 u103 103),Z1377,Z1377⟩,⟨(R u45 Z2383 45),Z6815,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3501⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5236,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5738,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),(R (R Z7376 u40 40) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩,⟨⟨(R u24 Z1001 24),(R Z5356 u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u98 Z1957 98),Z6242,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7499,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4317,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),Z5364,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1966,Z6266,Z1966,Z1966⟩,⟨(R u113 Z2927 113),(R Z7551 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4643 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1199 u88 88),Z5488,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,(R Z6606 u40 40),Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7822 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4843 u91 91),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1414,(R (R Z5609 u100 100) u103 103),Z1414,Z1414⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6851,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3524⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5241,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1581 93),(R (R Z5763 u100 100) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4391 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),Z5406,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z6328 u16 16) u80 80),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z2992,Z7628,Z2992,Z2992⟩⟩,⟨⟨Z270,Z4779,Z270,Z270⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5524 u91 91) u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u76 Z2272 76),Z6658,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3325⟩,⟨⟨(R u14 Z477 14),Z4869,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1469 29),(R (R Z5653 u91 91) u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2467,Z6872,Z2467,Z2467⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5268 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7435 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4475 u91 91) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1099 24),Z5436,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2159,(R Z6418 u40 40),Z2159,Z2159⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7772 u40 40),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z310,(R Z4801 u91 91),Z310,Z310⟩,⟨Z1317,(R Z5546 u100 100),Z1317,Z1317⟩,⟨(R u109 Z2319 109),Z6734,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3382⟩,⟨⟨(R Z536 u12 12),(R Z5196 u91 91),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z5681 u91 91) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R Z7026 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3682⟩,⟨⟨Z933,Z5301,Z933,Z933⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6050,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2754,(R (R (R Z7461 u16 16) u40 40) u80 80),Z2754,Z2754⟩,Z4023⟩⟩,⟨⟨⟨Z160,Z4534,Z160,Z160⟩,⟨(R Z1147 u88 88),Z5458,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7797 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z348 u103 103),Z4821,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1355,Z5579,Z1355,Z1355⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6793,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3462⟩,⟨⟨(R u76 Z606 76),Z5220,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1528 93),Z5718,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩,⟨⟨(R u24 Z990 24),(R Z5332 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6138 u40 40),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7481 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,Z5368,Z1017,Z1017⟩,⟨Z1974,Z6284,Z1974,Z1974⟩,⟨(R u113 Z2939 113),(R Z7565 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4687,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1204 24),Z5497,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2240,(R Z6616 u40 40),Z2240,Z2240⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7831 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4850,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1420 60),Z5618,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6857 u40 40),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3564⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5248 u91 91) u100 100),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1606,(R Z5774 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4414,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5420,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2089 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2996 u124 124),(R (R Z7711 u40 40) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z285,Z4786,Z285,Z285⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5530 u91 91),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u45 Z2297 45),Z6668,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3335⟩,⟨⟨(R u76 Z489 76),(R Z4876 u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1484 93),(R Z5657 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2475,(R (R Z6886 u16 16) u80 80),Z2475,Z2475⟩,Z3620⟩,⟨⟨Z894,(R Z5275 u100 100),Z894,Z894⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z5996,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨(R u113 Z2708 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4491 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1108 24),(R Z5443 u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z2170 98),Z6438,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u60 Z3060 60),Z7777,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z318,(R Z4805 u103 103),Z318,Z318⟩,⟨Z1327,Z5553,Z1327,Z1327⟩,⟨(R u109 Z2323 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3412⟩,⟨⟨(R u76 Z545 76),Z5202,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,(R Z5688 u91 91),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨Z957,(R Z5315 u91 91),Z957,Z957⟩,⟨(R (R Z1817 u97 97) u103 103),Z6074,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2777,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z2777,Z2777⟩,Z4042⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4567 u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1155 24),(R (R Z5465 u100 100) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2210,Z6574,Z2210,Z2210⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7804 u40 40),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4828 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,(R (R Z5590 u91 91) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2356 109),Z6803,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3467⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5225 u100 100),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1535 93),(R Z5725 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3763⟩,⟨⟨(R u24 Z994 24),(R Z5340 u91 91),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1947 u34 34) u40 40),Z6156,(R (R Z1947 u34 34) u40 40),(R (R Z1947 u34 34) u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7486 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4342,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,(R Z5376 u100 100),Z1024,Z1024⟩,⟨(R Z1998 u40 40),(R (R Z6300 u16 16) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z2959 60),(R Z7587 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z247,Z4771,Z247,Z247⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5512,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2244,(R Z6624 u40 40),Z2244,Z2244⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7838,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1428 60),(R Z5626 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6862 u40 40) u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3572⟩,⟨⟨(R Z773 u80 80),(R Z5256 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5794 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4442,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1076 93),Z5425,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),Z6350,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7720,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z294 u78 78),Z4790,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1260 29),Z5535,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2306 45),Z6692,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨Z505,Z4884,Z505,Z505⟩,⟨(R u93 Z1488 93),(R (R (R Z5664 u91 91) u100 100) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2484 u80 80),(R (R Z6939 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3651⟩,⟨⟨Z920,Z5283,Z920,Z920⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6016,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2731,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2731,Z2731⟩,(R Z4002 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4506 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R Z5447 u91 91),Z1131,Z1131⟩,⟨(R u98 Z2179 98),(R Z6502 u40 40),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u60 Z3067 60),(R Z7781 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z328,Z4811,Z328,Z328⟩,⟨Z1333,(R Z5560 u103 103),Z1333,Z1333⟩,⟨(R u109 Z2328 109),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3427⟩,⟨⟨(R Z564 u91 91),(R Z5210 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1504 29),(R Z5700 u91 91),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),Z7082,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩,⟨⟨Z969,Z5320,Z969,Z969⟩,⟨Z1838,Z6092,Z1838,Z1838⟩,⟨(R Z2781 u120 120),(R (R Z7471 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4198⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4594,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,(R Z5471 u100 100),Z1167,Z1167⟩,⟨Z2223,Z6586,Z2223,Z2223⟩,⟨Z3198,(R (R Z7811 u40 40) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u24 Z359 24),Z4832,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1370,(R Z5596 u91 91),Z1370,Z1370⟩,⟨(R u109 Z2361 109),(R Z6810 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3495⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5230,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1556 29),Z5732,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),Z7323,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3826⟩,⟨⟨Z998,Z5350,Z998,Z998⟩,⟨Z1953,Z6220,Z1953,Z1953⟩,⟨(R (R Z2839 u103 103) u127 127),Z7494,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4266 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4374 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,Z5388,Z1031,Z1031⟩,⟨(R Z2002 u40 40),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2979,(R Z7617 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z262 14),Z4775,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u24 Z1212 24),Z5516,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u60 Z2254 60),Z6648,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,(R Z7842 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z459,(R Z4862 u100 100),Z459,Z459⟩,⟨(R u76 Z1453 76),Z5633,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6868 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3594⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5261,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5821 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7418 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4469 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,Z5432,Z1091,Z1091⟩,⟨(R Z2133 u97 97),Z6386,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7730,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z299 u78 78),Z4794,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1299 93),(R Z5542 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2315 109),(R Z6710 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3372⟩,⟨⟨Z525,Z4896,Z525,Z525⟩,⟨(R u93 Z1492 93),(R Z5673 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R Z6951 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩,⟨⟨Z926,(R Z5290 u103 103),Z926,Z926⟩,⟨Z1772,Z6030,Z1772,Z1772⟩,⟨(R u56 Z2746 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4523 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R Z5454 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,Z6512,Z2189,Z2189⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7786 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z334,(R Z4816 u100 100),Z334,Z334⟩,⟨Z1348,Z5567,Z1348,Z1348⟩,⟨(R u45 Z2332 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3455⟩,⟨⟨(R u76 Z599 76),(R Z5214 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5711 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2531 49),(R Z7172 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3739⟩,⟨⟨Z985,Z5327,Z985,Z985⟩,⟨(R u45 Z1873 45),Z6114,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2786 u120 120),(R (R Z7476 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4218⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4623 u103 103),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1195 u88 88),(R Z5481 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2230,Z6596,Z2230,Z2230⟩,⟨Z3208,Z7818,Z3208,Z3208⟩⟩,⟨⟨Z386,(R (R Z4839 u91 91) u100 100),Z386,Z386⟩,⟨Z1380,Z5601,Z1380,Z1380⟩,⟨(R u45 Z2384 45),(R Z6817 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3503⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5237 u100 100),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5741,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2589 49),Z7377,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3854⟩,⟨⟨(R u24 Z1002 24),(R Z5357 u91 91),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7500 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z4294⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26617 ok26617)
