import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s17221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11274879016) (lf 90117) (lf 90117)) (node (lf 1062952877763674252) (lf 8560118003799113007142) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 5973286937) (lf 3408215)) (node (node (lf 5167521805) (lf 105558351347776) (lf 5167521805) (lf 5167521805)) (lf 855785096216887446) (lf 1990887) (lf 117653516083224)) (node (node (lf 5704687637) (lf 6789149491433807593480) (lf 5704687637) (lf 5704687637)) (lf 12953575609) (lf 7449960527) (lf 117660831105096)) (node (node (lf 125906229502117) (lf 6789149498030877360148) (lf 125906229502117) (lf 125906229502117)) (lf 53331750363153) (lf 16913268928) (lf 963864884028997656))) (node (node (node (lf 7158066364012550996100) (lf 98967589650476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485289) (lf 118760544075846) (lf 3154485289) (lf 3154485289)) (lf 6510321741) (lf 3244397)) (node (node (lf 43432789811215) (lf 1135024762163740744) (lf 43432789811215) (lf 43432789811215)) (lf 3825541145) (lf 15638241445) (lf 954852741804097566)) (node (node (lf 118208171532423) (lf 9076770936559321677832) (lf 118208171532423) (lf 118208171532423)) (lf 1035945575395639430) (lf 8389566517) (lf 1135024764781297750)) (node (node (lf 11745419399) (lf 108862657576996) (lf 11745419399) (lf 11745419399)) (lf 12544200349672429731860) (lf 3277079) (lf 589848))) (node (node (node (lf 9597689991) (lf 98967723868206) (lf 9597689991) (lf 9597689991)) (node (lf 1466515) (lf 9076770976141740277840) (lf 1466515) (lf 1466515)) (lf 6510338127) (lf 3506557)) (node (node (lf 783713206245908614) (lf 117661971955796) (lf 783713206245908614) (lf 783713206245908614)) (lf 1548349) (lf 16040911015) (lf 963864884028997667)) (node (node (lf 156136825323532) (lf 8707836057283482812428) (lf 156136825323532) (lf 156136825323532)) (lf 13758980235) (lf 974935) (lf 7084324422609508073488)) (node (node (lf 7046766629) (lf 1704016) (lf 7046766629) (lf 7046766629)) (lf 65426915254295) (lf 3195173) (lf 94568603549726))) (node (node (node (lf 756683911430455428) (lf 105565196386356) (lf 756683911430455428) (lf 756683911430455428)) (lf 134702322458773) (lf 1585320401457348688) (lf 107212048023568)) (node (node (lf 114358941221000) (lf 82472499068936) (lf 114358941221000) (lf 114358941221000)) (lf 16980091053) (lf 68726792478797) (lf 1008905283517022260)) (node (node (lf 352291) (lf 8560036925811680657422) (lf 352291) (lf 352291)) (lf 61028331806735) (lf 1711436585662906428) (lf 116557896908816)) (node (node (lf 1044936279962452104) (lf 130856380121176) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 9076798002144061571222) (lf 3440961) (lf 8265105202209998159902)))) (node (node (node (node (lf 1204357) (lf 9298113868637915480104) (lf 1204357) (lf 1204357)) (node (lf 3154436111) (lf 127554489745446) (lf 3154436111) (lf 3154436111)) (lf 15034163412) (lf 3359067)) (node (node (lf 112711552835723) (lf 963875879145553984) (lf 112711552835723) (lf 112711552835723)) (lf 1107989974287171734) (lf 1925315) (lf 1335320)) (node (node (lf 116558232961156) (lf 9002758780282980319240) (lf 116558232961156) (lf 116558232961156)) (lf 581699) (lf 16040935654) (lf 1597512)) (node (node (lf 8412490009117514285188) (lf 9002839851673342902292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 123159329734800) (lf 3260675) (lf 95662746484760))) (node (node (node (lf 2483200005) (lf 7896125292435443646508) (lf 2483200005) (lf 2483200005)) (node (lf 3154452497) (lf 134153707094086) (lf 3154452497) (lf 3154452497)) (lf 761941) (lf 3482023)) (node (node (lf 43433863667727) (lf 13690847308) (lf 43433863667727) (lf 43433863667727)) (lf 106115288703145) (lf 1892455) (lf 774711505823563816)) (node (node (lf 13745439023113) (lf 101164465455116) (lf 13745439023113) (lf 13745439023113)) (lf 44535120453641) (lf 139104664576181) (lf 16912449603)) (node (node (lf 2751782949) (lf 130852890460196) (lf 2751782949) (lf 2751782949)) (lf 119311307530389) (lf 3391773) (lf 117653516173336))) (node (node (node (lf 10134610055) (lf 1008901980485648430) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 9003083094431732973676) (lf 64325255864341) (lf 64325255864341)) (lf 778327) (lf 3408255)) (node (node (lf 1140973577) (lf 9298167937122211463254) (lf 1140973577) (lf 1140973577)) (lf 8389140541) (lf 7047028777) (lf 1135014320024813612)) (node (node (lf 1302559) (lf 9003074034455920082956) (lf 1302559) (lf 1302559)) (lf 59928820162573) (lf 135805928259798) (lf 783705504831881232)) (node (node (lf 7046897705) (lf 1949806) (lf 7046897705) (lf 7046897705)) (lf 103366625961301253300994070) (lf 3211559) (lf 7896017198347805163550))) (node (node (node (lf 92368641532036) (lf 1135006070465953844) (lf 92368641532036) (lf 92368641532036)) (lf 9002839869819446395028) (lf 15101321425) (lf 89620801110040)) (node (node (lf 14161191059) (lf 1114120) (lf 14161191059) (lf 14161191059)) (lf 532543) (lf 13429720636300764741676) (lf 13087703092)) (node (node (lf 1400995) (lf 130851414065166) (lf 1400995) (lf 1400995)) (lf 100949364644900102929465358) (lf 16980484317) (lf 783713199668314136)) (node (node (lf 15772000427) (lf 6789149506826970382372) (lf 15772000427) (lf 15772000427)) (lf 48934106603545) (lf 3293511) (lf 9298167906335885885470)))) (node (node (node (node (lf 1204359) (lf 9298167911833444024360) (lf 1204359) (lf 1204359)) (node (lf 131404458746023) (lf 8560262118987189125158) (lf 131404458746023) (lf 131404458746023)) (lf 1558297154291384394) (lf 3375457)) (node (node (lf 112711552835717) (lf 117660629778496) (lf 112711552835717) (lf 112711552835717)) (lf 35737953542169) (lf 8929278100447367282850) (lf 138551552344088)) (node (node (lf 1237015) (lf 118756383326216) (lf 1237015) (lf 1237015)) (lf 1663171) (lf 7986913395) (lf 116559171977294)) (node (node (lf 56627600613383) (lf 108861718052886) (lf 56627600613383) (lf 56627600613383)) (lf 102158438002440724053245970) (lf 3449251) (lf 918833285130780696))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (node (lf 4362444817) (lf 134154378182736) (lf 4362444817) (lf 4362444817)) (lf 15101305045) (lf 3449251)) (node (node (lf 87420906365063) (lf 123158993305676) (lf 87420906365063) (lf 87420906365063)) (lf 1414164371881738282) (lf 7449927719) (lf 107213658587176)) (node (node (lf 48932092846101) (lf 118756651761676) (lf 48932092846101) (lf 48932092846101)) (lf 57730333810761) (lf 1135041812513980628) (lf 79170071887888)) (node (node (lf 3825541159) (lf 118758396592166) (lf 3825541159) (lf 3825541159)) (lf 990910679573217428) (lf 3522845) (lf 14227767320))) (node (node (node (lf 1122313) (lf 11677581358) (lf 1122313) (lf 1122313)) (lf 93091568025198314593337364) (lf 778271) (lf 3539327)) (node (node (lf 5435957257) (lf 8707493781512778776584) (lf 5435957257) (lf 5435957257)) (lf 499757) (lf 15638249640) (lf 11678277678)) (node (node (lf 105014031999119) (lf 1163278) (lf 105014031999119) (lf 105014031999119)) (lf 130306155323533) (lf 7986683961) (lf 7084360451406527102992)) (node (node (lf 101716168335497) (lf 118760544075846) (lf 101716168335497) (lf 101716168335497)) (lf 119311441748167) (lf 3211569) (lf 105563719991326))) (node (node (node (lf 13624254603) (lf 1135006070466002996) (lf 13624254603) (lf 13624254603)) (lf 12416606359) (lf 1013431976714764496) (lf 107214463729688)) (node (node (lf 1677893651) (lf 127552476479496) (lf 1677893651) (lf 1677893651)) (lf 1581247) (lf 130307497500845) (lf 12886237248)) (node (node (lf 88255274414894044227608610) (lf 8781713106670514438158) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 53331750412365) (lf 210014103650366) (lf 963857187447488536)) (node (node (lf 3020201997) (lf 8560118002699601379364) (lf 3020201997) (lf 3020201997)) (lf 5973401673) (lf 3277139) (lf 95668786282536)))) (node (node (node (node (lf 1335435) (lf 7895990184446622285868) (lf 1335435) (lf 1335435)) (node (lf 1071952929991475342) (lf 8781623057767711047736) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1827019) (lf 3539297)) (node (node (lf 918828891447050372) (lf 13690830920) (lf 918828891447050372) (lf 918828891447050372)) (lf 3825639449) (lf 7315693605) (lf 864780749256523806)) (node (node (lf 10671546515) (lf 134149546344456) (lf 10671546515) (lf 10671546515)) (lf 127008023044231) (lf 16443662547) (lf 14228414548)) (node (node (lf 11745435815) (lf 135249997512726) (lf 11745435815) (lf 11745435815)) (lf 1744981) (lf 3383707) (lf 963875879145439256))) (node (node (node (lf 1543626759) (lf 123156845821996) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 134155988795496) (lf 1466419) (lf 1466419)) (lf 16980353237) (lf 3391869)) (node (node (lf 96217938911367) (lf 14362001486) (lf 96217938911367) (lf 96217938911367)) (lf 1564851) (lf 15638257863) (lf 810742501865848876)) (node (node (lf 84628054252196339615170568) (lf 118756651761676) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1663051) (lf 9298262528114529304756) (lf 711647910793822224)) (node (node (lf 57728185999399) (lf 114361557975096) (lf 57728185999399) (lf 57728185999399)) (lf 1098999269854716052) (lf 3473695) (lf 15033171992))) (node (node (node (lf 40134926016521) (lf 9298122879135705120814) (lf 40134926016521) (lf 40134926016521)) (lf 103916265447589) (lf 1843297) (lf 756694357259911184)) (node (node (lf 114908697043081) (lf 6124958618387998687240) (lf 114908697043081) (lf 114908697043081)) (lf 12953559213) (lf 16040960235) (lf 107214463893556)) (node (node (lf 122058542669966) (lf 6125057700878335901710) (lf 122058542669966) (lf 122058542669966)) (lf 1062970472097464460) (lf 1693418338862694456) (lf 1008885487811231760)) (node (node (lf 128105521160329) (lf 118761215164496) (lf 128105521160329) (lf 128105521160329)) (lf 135804116164759) (lf 3359035) (lf 8265060166213724373022))) (node (node (node (lf 1155085) (lf 9298122882434240004148) (lf 1155085) (lf 1155085)) (lf 12416508055) (lf 1990885) (lf 13086818328)) (node (node (lf 3556974613) (lf 90169080578056) (lf 3556974613) (lf 3556974613)) (lf 1564831) (lf 1067481769849749676) (lf 13086867528)) (node (node (lf 95119098552453) (lf 1212436) (lf 95119098552453) (lf 95119098552453)) (lf 53331750412305) (lf 2064576) (lf 963862685005709336)) (node (node (lf 130303739076749) (lf 129753378816036) (lf 130303739076749) (lf 130303739076749)) (lf 5973385289) (lf 3424597) (lf 98967321215016))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265060171711282511912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 108862791794726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123709622509781) (lf 3424599)) (node (node (lf 5167751181) (lf 963875879145504832) (lf 5167751181) (lf 5167751181)) (lf 1107989974287270054) (lf 1892547) (lf 123156241842200)) (node (node (lf 83418980840614172431630340) (lf 91268592222216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12953559225) (lf 7449927759) (lf 123158389325896)) (node (node (lf 125905692565637) (lf 101165002326036) (lf 125905692565637) (lf 125905692565637)) (lf 123709085556881) (lf 3195139) (lf 11543085080))) (node (node (node (lf 2483101701) (lf 864785691287486508) (lf 2483101701) (lf 2483101701)) (node (lf 4362461229) (lf 127556637229126) (lf 4362461229) (lf 4362461229)) (lf 8389402717) (lf 3162479)) (node (node (lf 43433863553039) (lf 1135030259721961544) (lf 43433863553039) (lf 43433863553039)) (lf 12953526453) (lf 16443613413) (lf 10603749406)) (node (node (lf 14429708439) (lf 78074720927756) (lf 14429708439) (lf 14429708439)) (lf 1035945575395639430) (lf 7852433461) (lf 15033172035)) (node (node (lf 15503581351) (lf 114360215797796) (lf 15503581351) (lf 15503581351)) (lf 102762974726248130400632852) (lf 3408153) (lf 13690830872))) (node (node (node (lf 10134560903) (lf 864786790799114286) (lf 10134560903) (lf 10134560903)) (node (lf 1990835) (lf 9076843038133824847960) (lf 1990835) (lf 1990835)) (lf 794719) (lf 3539325)) (node (node (lf 783713206178758790) (lf 123159530176596) (lf 783713206178758790) (lf 783713206178758790)) (lf 4362575925) (lf 16577781959) (lf 11544059948)) (node (node (lf 156136825651220) (lf 9002983962463372509196) (lf 156136825651220) (lf 156136825651220)) (lf 1053954476615417994) (lf 7986798679) (lf 774698305577123856)) (node (node (lf 31338833158153) (lf 1769560) (lf 31338833158153) (lf 31338833158153)) (lf 47834326425623) (lf 3227941) (lf 7895990176750040891422))) (node (node (node (lf 79174032212100) (lf 954862082686779444) (lf 79174032212100) (lf 79174032212100)) (lf 6936804533563976614036) (lf 1585320401457315920) (lf 10939924496)) (node (node (lf 1543675923) (lf 90169080578056) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 68726792429645) (lf 1008913530995081268)) (node (node (lf 417827) (lf 8781478919489890746382) (lf 417827) (lf 417827)) (lf 61028197556239) (lf 1711436585126035516) (lf 117657408552976)) (node (node (lf 3154485291) (lf 134154915053656) (lf 3154485291) (lf 3154485291)) (lf 9076798001593970114710) (lf 3506497) (lf 117658348077086)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 7674737338654227218470) (lf 7449468967) (lf 7449468967)) (lf 778333) (lf 3391835)) (node (node (lf 95117487743109) (lf 12885540928) (lf 95117487743109) (lf 95117487743109)) (lf 1107989973884518550) (lf 1925283) (lf 548888)) (node (node (lf 116560313360530) (lf 8560117987306438590472) (lf 116560313360530) (lf 116560313360530)) (lf 614467) (lf 131407344877742) (lf 13691805772)) (node (node (lf 8412526037914533249156) (lf 108861583835156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15034097808) (lf 3293443) (lf 963865983540641816))) (node (node (node (lf 9463472261) (lf 112161729380396) (lf 9463472261) (lf 9463472261)) (node (lf 4362461201) (lf 118761215164496) (lf 4362461201) (lf 4362461201)) (lf 8389369933) (lf 3252619)) (node (node (lf 81605370723237347941498886) (lf 1135019264605536332) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 105565532881064) (lf 7047274535) (lf 783718705078321192)) (node (node (lf 31337759301653) (lf 1146892) (lf 31337759301653) (lf 31337759301653)) (lf 57730333745223) (lf 139104664461525) (lf 16913031292)) (node (node (lf 31338833174565) (lf 134151425392676) (lf 31338833174565) (lf 31338833174565)) (lf 121510599237781) (lf 3440925) (lf 639000))) (node (node (node (lf 13355835527) (lf 11677532206) (lf 13355835527) (lf 13355835527)) (lf 64324987297813) (lf 6376054815) (lf 3441023)) (node (node (lf 5435957263) (lf 138552827412566) (lf 5435957263) (lf 5435957263)) (lf 4094074925) (lf 15638249700) (lf 864786796906020910)) (node (node (lf 1288081174635470870) (lf 9003083041655174840332) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 12249052440094493458444) (lf 7986913385) (lf 7822203192758487072784)) (node (node (lf 7046766601) (lf 1998964) (lf 7046766601) (lf 7046766601)) (lf 103367511432038939215151126) (lf 3227943) (lf 8264952079822667284510))) (node (node (node (lf 1006739467) (lf 918833285265195060) (lf 1006739467) (lf 1006739467)) (lf 9002857884217955877012) (lf 15101305049) (lf 94568939094040)) (node (node (lf 14161207443) (lf 108860778528776) (lf 14161207443) (lf 14161207443)) (lf 4228243487) (lf 139104127639725) (lf 1135006073083625524)) (node (node (lf 1466531) (lf 7969885230639977381902) (lf 1466531) (lf 1466531)) (lf 100949364644899552838074382) (lf 1139544861982818492) (lf 810734797835190296)) (node (node (lf 11745452171) (lf 7969741127546529169444) (lf 11745452171) (lf 11745452171)) (lf 53332287348809) (lf 3293515) (lf 138549069316126)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 8781623047872106397734) (lf 131403384938639) (lf 131403384938639)) (lf 1810643) (lf 3408225)) (node (node (lf 774698310208405636) (lf 9298122889031309770816) (lf 774698310208405636) (lf 774698310208405636)) (lf 4362543157) (lf 1876069) (lf 756694358199435294)) (node (node (lf 17044108140563) (lf 127552476479496) (lf 17044108140563) (lf 17044108140563)) (lf 1728707) (lf 7852679251) (lf 117653516173379)) (node (node (lf 10847144907794660253730) (lf 114359276273686) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 14430150867) (lf 3482023) (lf 963869282075574296))) (node (node (node (lf 11074117765) (lf 8265105209906579554348) (lf 11074117765) (lf 11074117765)) (node (lf 4362412049) (lf 127557845188696) (lf 4362412049) (lf 4362412049)) (lf 15101305037) (lf 3187075)) (node (node (lf 96216999387271) (lf 138552156323916) (lf 96216999387271) (lf 96216999387271)) (lf 1564861) (lf 6912794663) (lf 963862690173468712)) (node (node (lf 48932092846089) (lf 90169349013516) (lf 48932092846089) (lf 48932092846089)) (lf 48933703852041) (lf 1135041812513980596) (lf 9663873040)) (node (node (lf 2751782921) (lf 127554489745446) (lf 2751782921) (lf 2751782921)) (lf 9003002018649834406036) (lf 3359007) (lf 1008923970718318616))) (node (node (node (lf 22541666164743) (lf 116559910174766) (lf 22541666164743) (lf 22541666164743)) (lf 93091568025198314593222676) (lf 15101321431) (lf 98966985793588)) (node (node (lf 79724190736521) (lf 9002641686692668473352) (lf 79724190736521) (lf 79724190736521)) (lf 8389107757) (lf 15638233256) (lf 11677491246)) (node (node (lf 104464276177038) (lf 114358739402766) (lf 104464276177038) (lf 104464276177038)) (lf 1062970472298815690) (lf 7852597305) (lf 98965710602256)) (node (node (lf 128105521160359) (lf 127556637229126) (lf 128105521160359) (lf 128105521160359)) (lf 122610110881991) (lf 3244337) (lf 954849988058873886))) (node (node (node (lf 11476787339) (lf 116560312827956) (lf 11476787339) (lf 11476787339)) (lf 16577405107) (lf 106994141370981130044981282) (lf 105557411520536)) (node (node (lf 3556941843) (lf 130851011411976) (lf 3556941843) (lf 3556941843)) (lf 12953575599) (lf 139104127393965) (lf 12885450816)) (node (node (lf 88255274378863047984037892) (lf 9003074035555431710734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535523155985) (lf 1720439936224313406) (lf 10603446296)) (node (node (lf 7315234853) (lf 8707691955289546227748) (lf 7315234853) (lf 7315234853)) (lf 5973401625) (lf 3293523) (lf 7084360464600666636328)))) (node (node (node (node (lf 1597579) (lf 95669054717996) (lf 1597579) (lf 1597579)) (node (lf 1071961176664260750) (lf 9002983986652628320312) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1728715) (lf 3228003)) (node (node (lf 918828891648401540) (lf 639048) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737953443865) (lf 7852564517) (lf 86866250981406)) (node (node (lf 118208171532435) (lf 135249057988616) (lf 118208171532435) (lf 118208171532435)) (lf 126458200121538) (lf 16443662515) (lf 14227767363)) (node (node (lf 11342766215) (lf 91270471270436) (lf 11342766215) (lf 11342766215)) (lf 64327135158293) (lf 3244303) (lf 12885426200))) (node (node (node (lf 2617368583) (lf 9298167914032467279916) (lf 2617368583) (lf 2617368583)) (node (lf 1482931) (lf 134156257230956) (lf 1482931) (lf 1482931)) (lf 16980353229) (lf 3416479)) (node (node (lf 711647915559436422) (lf 1135024762163740750) (lf 711647915559436422) (lf 711647915559436422)) (lf 1564843) (lf 15638257831) (lf 878300894926897196)) (node (node (lf 10330573028832560988168) (lf 129751768203276) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 5302231115) (lf 1135041811574325428) (lf 86871082516496)) (node (node (lf 57727112241161) (lf 118759604551736) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 3490079) (lf 1135030259721961496))) (node (node (node (lf 40134926082057) (lf 123156980039726) (lf 40134926082057) (lf 40134926082057)) (lf 103916265447573) (lf 12986944728738600517712) (lf 878297594512916496)) (node (node (lf 79724123619464) (lf 8559928836122088685576) (lf 79724123619464) (lf 79724123619464)) (lf 16980123837) (lf 15906726091) (lf 918841538447507508)) (node (node (lf 1335331) (lf 8560027918612425900046) (lf 1335331) (lf 1335331)) (lf 1062970472298815628) (lf 1693418338057388088) (lf 9664266256)) (node (node (lf 828755251310133384) (lf 127557308317776) (lf 828755251310133384) (lf 828755251310133384)) (lf 135804116066455) (lf 3350935) (lf 112160789856286))) (node (node (node (lf 3020005387) (lf 123157382692916) (lf 3020005387) (lf 3020005387)) (lf 16577405095) (lf 1876163) (lf 112163272884248)) (node (node (lf 5704458261) (lf 7969732104954111623176) (lf 5704458261) (lf 5704458261)) (lf 12819226783) (lf 1135037413930401964) (lf 116553870278723)) (node (node (lf 125905692598437) (lf 118757188632596) (lf 125905692598437) (lf 125905692598437)) (lf 53331750395977) (lf 16913268928) (lf 1008898681950502936)) (node (node (lf 846771849111306380) (lf 8560262117887677497380) (lf 846771849111306380) (lf 846771849111306380)) (lf 5973385241) (lf 3490133) (lf 9297969753449839362088))))) (node (node (node (node (node (lf 1106053) (lf 112161460944936) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 114360350015526) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14564376788) (lf 3490135)) (node (node (lf 95117487743115) (lf 12885491776) (lf 95117487743115) (lf 95117487743115)) (lf 1107989974287270038) (lf 1892515) (lf 123158389325848)) (node (node (lf 117110136283269) (lf 7969741112153366380552) (lf 117110136283269) (lf 117110136283269)) (lf 106115624304824) (lf 7449731119) (lf 1335368)) (node (node (lf 6641602578041397330052) (lf 7305739396888977145876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15034097868) (lf 3219847) (lf 1135001672419213336))) (node (node (node (lf 1409392645) (lf 105564659515436) (lf 1409392645) (lf 1409392645)) (node (lf 3154485265) (lf 129755660517446) (lf 3154485265) (lf 3154485265)) (lf 794717) (lf 3285391)) (node (node (lf 43432789794827) (lf 16912449608) (lf 43432789794827) (lf 43432789794827)) (lf 12416622761) (lf 15906676901) (lf 13087522846)) (node (node (lf 14429642887) (lf 6789041407241773760524) (lf 14429642887) (lf 14429642887)) (lf 48933703852103) (lf 68727329169461) (lf 15033983072)) (node (node (lf 8486285992611741450374) (lf 127554355527716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12544308436063486623764) (lf 3424537) (lf 1135019264605519896))) (node (node (node (lf 11208302727) (lf 7896071250339426730030) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 9003083083436616695896) (lf 1482805) (lf 1482805)) (lf 6510338079) (lf 3359103)) (node (node (lf 1187857) (lf 138552693194836) (lf 1187857) (lf 1187857)) (lf 4362575917) (lf 15503777959) (lf 13087637548)) (node (node (lf 156136825651212) (lf 8707908114877520871436) (lf 156136825651212) (lf 156136825651212)) (lf 1679437) (lf 16577880279) (lf 94567664025616)) (node (node (lf 57728185999397) (lf 1900648) (lf 57728185999397) (lf 57728185999397)) (lf 65426781003799) (lf 3309861) (lf 8264925058224903012382))) (node (node (node (lf 92368171745412) (lf 963869282075738164) (lf 92368171745412) (lf 92368171745412)) (lf 9002857885867424759972) (lf 1585320401323098192) (lf 9664225296)) (node (node (lf 5570207763) (lf 91268592222216) (lf 5570207763) (lf 5570207763)) (lf 4362592303) (lf 68726792429613) (lf 12080021539)) (node (node (lf 1351843) (lf 9002839848374808018958) (lf 1351843) (lf 1351843)) (lf 61028197523471) (lf 14020088509751603462204) (lf 123154966773776)) (node (node (lf 11745468587) (lf 130857453863016) (lf 11745468587) (lf 11745468587)) (lf 1777753) (lf 3522881) (lf 9298122870339612098590)))) (node (node (node (node (lf 1597573) (lf 9298122875837170237480) (lf 1597573) (lf 1597573)) (node (lf 7449468943) (lf 8781587019075087368230) (lf 7449468943) (lf 7449468943)) (lf 761939) (lf 3440987)) (node (node (lf 112709673787525) (lf 116561118134336) (lf 112709673787525) (lf 112709673787525)) (lf 1515577) (lf 1990851) (lf 1597464)) (node (node (lf 954862087049461892) (lf 108860778528776) (lf 954862087049461892) (lf 954862087049461892)) (lf 680003) (lf 16040935598) (lf 1135019267223158860)) (node (node (lf 8412526040113556504708) (lf 114359142055956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728595) (lf 3326211) (lf 11677319192))) (node (node (node (lf 10000343173) (lf 963864884029276204) (lf 10000343173) (lf 10000343173)) (node (lf 4362444841) (lf 127557308317776) (lf 4362444841) (lf 4362444841)) (lf 761933) (lf 3375481)) (node (node (lf 87420906365067) (lf 116561923440716) (lf 87420906365067) (lf 87420906365067)) (lf 516157) (lf 7986864231) (lf 810740302842593320)) (node (node (lf 31337759285257) (lf 108861046964236) (lf 31337759285257) (lf 31337759285257)) (lf 48933166964745) (lf 139104664461493) (lf 711647907975200784)) (node (node (lf 22542605918217) (lf 1359910) (lf 22542605918217) (lf 22542605918217)) (lf 134704738771093) (lf 3473693) (lf 138546787237912))) (node (node (node (lf 13355901063) (lf 112161863598126) (lf 13355901063) (lf 13355901063)) (lf 93089501971846011145191444) (lf 778319) (lf 3473791)) (node (node (lf 1140957193) (lf 138553498501216) (lf 1140957193) (lf 1140957193)) (lf 499765) (lf 128108541542568) (lf 107214061240366)) (node (node (lf 1288081174635470862) (lf 90169483231246) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 100344827939109294114947084) (lf 7986913369) (lf 95667175669776)) (node (node (lf 57728185999369) (lf 2015350) (lf 57728185999369) (lf 57728185999369)) (lf 103367511432038939215052822) (lf 3309863) (lf 98966650126366))) (node (node (node (lf 5033287691) (lf 112162266251316) (lf 5033287691) (lf 5033287691)) (lf 9002857885867424645268) (lf 15101305041) (lf 107213926793240)) (node (node (lf 945853788350218387) (lf 114358336749576) (lf 945853788350218387) (lf 945853788350218387)) (lf 516143) (lf 130307900154029) (lf 963875884313002048)) (node (node (lf 1351717) (lf 8781587005880947834894) (lf 1351717) (lf 1351717)) (lf 1712209) (lf 210014640652382) (lf 864777994168942616)) (node (node (lf 15772016811) (lf 8560036937906308562980) (lf 15772016811) (lf 15772016811)) (lf 6510288983) (lf 3457357) (lf 8264916056523206393896)))) (node (node (node (node (lf 1597575) (lf 783720897994670124) (lf 1597575) (lf 1597575)) (node (lf 855780147877691534) (lf 114361557975096) (lf 855780147877691534) (lf 855780147877691534)) (lf 1810635) (lf 3490145)) (node (node (lf 918813498284261508) (lf 123158187999296) (lf 918813498284261508) (lf 918813498284261508)) (lf 31339638497305) (lf 7047258149) (lf 878297595452440606)) (node (node (lf 47830836387863) (lf 129751499767816) (lf 47830836387863) (lf 47830836387863)) (lf 47834058006599) (lf 7986896979) (lf 639043)) (node (node (lf 88859811084653856798556166) (lf 118757322850326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14295916691) (lf 3514795) (lf 12080021528))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (node (lf 1369119578441187344) (lf 129756868477016) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 16980386013) (lf 3219847)) (node (node (lf 96217938927759) (lf 14227767374) (lf 96217938927759) (lf 96217938927759)) (lf 1548467) (lf 16040927463) (lf 11275624488)) (node (node (lf 10330428896601853558792) (lf 9002749775282748817420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 57729796874249) (lf 1135041812513849524) (lf 1134986279256260624)) (node (node (lf 7046766631) (lf 130853024677926) (lf 7046766631) (lf 7046766631)) (lf 1098997070630109332) (lf 3408159) (lf 14362001432))) (node (node (node (lf 22541666230281) (lf 8265105211006091182126) (lf 22541666230281) (lf 22541666230281)) (lf 101716973740197) (lf 15101321375) (lf 13086818339)) (node (node (lf 114908697059469) (lf 78074452492296) (lf 114908697059469) (lf 114908697059469)) (lf 1024061) (lf 7449976939) (lf 13087653934)) (node (node (lf 122056462221454) (lf 118756785979406) (lf 122056462221454) (lf 122056462221454)) (lf 990906280989769868) (lf 7852466233) (lf 105562780467216)) (node (node (lf 128104447402121) (lf 130855172161606) (lf 128104447402121) (lf 128104447402121)) (lf 135804250415303) (lf 3391797) (lf 10603790366))) (node (node (node (lf 13624270987) (lf 8265105214304626065460) (lf 13624270987) (lf 13624270987)) (lf 12819308711) (lf 1892581) (lf 105564055535640)) (node (node (lf 5704425491) (lf 6125057697579801018376) (lf 5704425491) (lf 5704425491)) (lf 12953575583) (lf 1135037413930598604) (lf 112155286896707)) (node (node (lf 88255274414891845003001860) (lf 90169885884436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 53331750412361) (lf 16980385985) (lf 810740295393411096)) (node (node (lf 7315234829) (lf 9002839860469435924516) (lf 7315234829) (lf 7315234829)) (lf 6510288981) (lf 3342675) (lf 7822230227550390878248)))) (node (node (node (node (lf 1335443) (lf 9297942734051098345516) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 8707908139066776682552) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 122060556353738) (lf 3260771)) (node (node (lf 1171471) (lf 14227767368) (lf 1171471) (lf 1171471)) (lf 4362543145) (lf 15906709733) (lf 107212987498526)) (node (node (lf 14429642899) (lf 7969885227341442498568) (lf 14429642899) (lf 14429642899)) (lf 117661100425350) (lf 2007157) (lf 1135023665269669972)) (node (node (lf 15503532199) (lf 101166076067876) (lf 15503532199) (lf 15503532199)) (lf 64327403610133) (lf 3277077) (lf 1135012667535654936))) (node (node (node (lf 4764852231) (lf 138550008840236) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 8781623065464292442182) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 3441021)) (node (node (lf 783705509597364358) (lf 15033172046) (lf 783705509597364358) (lf 783705509597364358)) (lf 1466539) (lf 16577847527) (lf 864785697394393132)) (node (node (lf 10330573028832560971784) (lf 9002902897670079692812) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 99740291179273090748661770) (lf 2023543) (lf 92368640737296)) (node (node (lf 3825541157) (lf 134152767569976) (lf 3825541157) (lf 3825541157)) (lf 65426915254343) (lf 3522847) (lf 16912449560))) (node (node (node (lf 92918464454791) (lf 138550143057966) (lf 92918464454791) (lf 92918464454791)) (lf 134702859493557) (lf 12986944728738600517712) (lf 864780748316999696)) (node (node (lf 114358941237388) (lf 81372987424776) (lf 114358941237388) (lf 114358941237388)) (lf 12685058221) (lf 16040943819) (lf 954862087988478004)) (node (node (lf 303139) (lf 7674593210272011567118) (lf 303139) (lf 303139)) (lf 61028331806791) (lf 1693417238545760312) (lf 112159850332176)) (node (node (lf 1044936279962468516) (lf 130855843250256) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9076798002144061571270) (lf 3375425) (lf 10603839518))) (node (node (node (lf 5167489035) (lf 9298167918430513791028) (lf 5167489035) (lf 5167489035)) (lf 16577405079) (lf 1876131) (lf 116559171977240)) (node (node (lf 46732801155093) (lf 8560027915313891016712) (lf 46732801155093) (lf 46732801155093)) (lf 1581121) (lf 1135037413527748780) (lf 116561319460936)) (node (node (lf 99517145063557) (lf 129752305074196) (lf 99517145063557) (lf 99517145063557)) (lf 44535388905489) (lf 16913268928) (lf 11274616856)) (node (node (lf 1062952877763674276) (lf 8707908128071660404772) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510288969) (lf 3539285) (lf 105564391079976))))) (node (node (node (node (node (lf 1138821) (lf 116559507521576) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 118758396592166) (lf 1433647) (lf 1433647)) (lf 15034163414) (lf 3539287)) (node (node (lf 112709673787531) (lf 112163071557696) (lf 112709673787531) (lf 112709673787531)) (lf 1107986675349635222) (lf 1990891) (lf 286744)) (node (node (lf 98966046916740) (lf 8560036922513145774088) (lf 98966046916740) (lf 98966046916740)) (lf 1597507) (lf 13503516619794991923246) (lf 589891)) (node (node (lf 8412526040113757855906) (lf 8781478922788425629716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14027423888) (lf 3227907) (lf 864786790262095896))) (node (node (node (lf 2483134469) (lf 11543314476) (lf 2483134469) (lf 2483134469)) (node (lf 4362461225) (lf 130855172161606) (lf 4362461225) (lf 4362461225)) (lf 8389369941) (lf 3309935)) (node (node (lf 43432789794823) (lf 954875276826361932) (lf 43432789794823) (lf 43432789794823)) (lf 12953526441) (lf 16443547813) (lf 1134996726899245086)) (node (node (lf 963857191810515078) (lf 8707529812508821061644) (lf 963857191810515078) (lf 963857191810515078)) (lf 57729796874311) (lf 139104664576213) (lf 16912769148)) (node (node (lf 1384489) (lf 129753378816036) (lf 1384489) (lf 1384489)) (lf 12544308438262711230484) (lf 3375389) (lf 116553870327832))) (node (node (node (lf 13355786375) (lf 105564793733166) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 9003074085033454960744) (lf 64325255864357) (lf 64325255864357)) (lf 6376054863) (lf 3383707)) (node (node (lf 1140973581) (lf 123159664394326) (lf 1140973581) (lf 1140973581)) (lf 532541) (lf 1908841) (lf 1135001675037114412)) (node (node (lf 1279072875734794252) (lf 9003056020057410568204) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 59928551710733) (lf 16577781975) (lf 7084333429808762830864)) (node (node (lf 57727112224777) (lf 1933420) (lf 57727112224777) (lf 57727112224777)) (lf 103367511432038939215151174) (lf 3162407) (lf 95668115193886))) (node (node (node (lf 92368641532038) (lf 12080185396) (lf 92368641532038) (lf 92368641532038)) (lf 9002857885867424759956) (lf 15101321433) (lf 1134996725959720976)) (node (node (lf 10134659219) (lf 101164197019656) (lf 10134659219) (lf 10134659219)) (lf 4362592287) (lf 68726792233005) (lf 12080930868)) (node (node (lf 1368227) (lf 118756785979406) (lf 1368227) (lf 1368227)) (lf 100949364644900102929465414) (lf 16980549869) (lf 138548129792016)) (node (node (lf 11611234443) (lf 135256305746036) (lf 11611234443) (lf 11611234443)) (lf 5973401685) (lf 3547567) (lf 123155906297886)))) (node (node (node (node (lf 1138823) (lf 123156577386536) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 9002947947960004640806) (lf 131403384971431) (lf 131403384971431)) (lf 761931) (lf 3318163)) (node (node (lf 112711552868493) (lf 8265105220901695832128) (lf 112711552868493) (lf 112711552868493)) (lf 35737953542185) (lf 1990819) (lf 138549404860440)) (node (node (lf 116560313360516) (lf 114358336749576) (lf 116560313360516) (lf 116560313360516)) (lf 1630403) (lf 16040902830) (lf 1135019269370642508)) (node (node (lf 1368103) (lf 127553281785876) (lf 1368103) (lf 1368103)) (lf 5839167571) (lf 3416479) (lf 98960878764056))) (node (node (node (lf 11074084997) (lf 11543363628) (lf 11074084997) (lf 11074084997)) (node (lf 3020234769) (lf 129756331606096) (lf 3020234769) (lf 3020234769)) (lf 1024093) (lf 3424633)) (node (node (lf 96216999387275) (lf 117661435084876) (lf 96216999387275) (lf 96216999387275)) (lf 516147) (lf 7449927751) (lf 864783498371137576)) (node (node (lf 48929945329673) (lf 114358605185036) (lf 48929945329673) (lf 48929945329673)) (lf 57729259986953) (lf 139104664330421) (lf 783705503086870544)) (node (node (lf 57727112241189) (lf 114360350015526) (lf 57727112241189) (lf 57727112241189)) (lf 1098999269854716114) (lf 3490077) (lf 963886874261880856))) (node (node (node (lf 13356032135) (lf 963865983540903982) (lf 13356032135) (lf 13356032135)) (lf 93091568025198314593337380) (lf 6375989279) (lf 3506559)) (node (node (lf 5435957261) (lf 76974940848136) (lf 5435957261) (lf 5435957261)) (lf 8389107765) (lf 128108541542568) (lf 107214061289518)) (node (node (lf 10551960982613777367054) (lf 91268994875406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 130305886871693) (lf 7986913337) (lf 9297942718657935556624)) (node (node (lf 92919941079177) (lf 114362497499206) (lf 92919941079177) (lf 92919941079177)) (lf 103367511432038389123694614) (lf 3178801) (lf 7896071241543333707806))) (node (node (node (lf 9597722763) (lf 12080234548) (lf 9597722763) (lf 9597722763)) (lf 12416606375) (lf 15101272273) (lf 98966985670680)) (node (node (lf 1220629) (lf 118756383326216) (lf 1220629) (lf 1220629)) (lf 516127) (lf 139104127590573) (lf 1008911880586788928)) (node (node (lf 29140078370853) (lf 8781623034677966864398) (lf 29140078370853) (lf 29140078370853)) (lf 44535523156041) (lf 210014640521278) (lf 86866653331480)) (node (node (lf 1417261) (lf 9002758795676143108132) (lf 1417261) (lf 1417261)) (lf 53332287348761) (lf 3457359) (lf 94569274638376)))) (node (node (node (node (lf 1204363) (lf 7822203208151649861676) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260774) (lf 7674737348549831868472) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1827027) (lf 3514795)) (node (node (lf 918828891648401546) (lf 138551351017536) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825639465) (lf 7852630117) (lf 810737553727979550)) (node (node (lf 10256777027746147745798) (lf 130851011411976) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 98531217821735768159698950) (lf 16577896691) (lf 1597518)) (node (node (lf 10847144904496058220550) (lf 130851950936086) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14430134419) (lf 3547567) (lf 954868679756480536))) (node (node (node (lf 2617319431) (lf 9298122878036193493036) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474180055056) (lf 134154915053656) (lf 1369129474180055056) (lf 1369129474180055056)) (lf 14832804045) (lf 3375485)) (node (node (lf 96217938911371) (lf 1008923970718318670) (lf 96217938911371) (lf 96217938911371)) (lf 1548459) (lf 16577798375) (lf 1134999476013858856)) (node (node (lf 10330573028832560988180) (lf 8707691942095406694412) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57730333745161) (lf 1103514964915290292) (lf 7084261372214724771856)) (node (node (lf 31338833174537) (lf 1507384) (lf 31338833174537) (lf 31338833174537)) (lf 1098999269653364884) (lf 3440927) (lf 1135024762163740696))) (node (node (node (lf 40133852274697) (lf 117659421818926) (lf 40133852274697) (lf 40133852274697)) (lf 134702322573477) (lf 14967038111) (lf 878288798419763216)) (node (node (lf 114908697059465) (lf 6051171642093026263048) (lf 114908697059465) (lf 114908697059465)) (lf 12953559221) (lf 7449960523) (lf 864790095440904244)) (node (node (lf 122058542669974) (lf 130851414065166) (lf 122058542669974) (lf 122058542669974)) (lf 1062963875027697804) (lf 7047159865) (lf 79170072281104)) (node (node (lf 128104447385737) (lf 135253218738246) (lf 128104447385737) (lf 128104447385737)) (lf 119311441649815) (lf 3424565) (lf 1134993975838048286))) (node (node (node (lf 909820592747806859) (lf 117659824472116) (lf 909820592747806859) (lf 909820592747806859)) (lf 16577454265) (lf 1925349) (lf 4832387096)) (node (node (lf 1677893637) (lf 6789140484234552836104) (lf 1677893637) (lf 1677893637)) (lf 1564847) (lf 1135037413930598572) (lf 112163272884296)) (node (node (lf 99517413531813) (lf 101165002326036) (lf 99517413531813) (lf 99517413531813)) (lf 44535523123217) (lf 2064608) (lf 864783491727163416)) (node (node (lf 95119232770189) (lf 108862657576996) (lf 95119232770189) (lf 95119232770189)) (lf 53332287332377) (lf 3375445) (lf 8264952085320225423400)))) (node (node (node (node (lf 1597587) (lf 7896017206044386557996) (lf 1597587) (lf 1597587)) (node (lf 8781505959233624260750) (lf 114362497499206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510321749) (lf 3309923)) (node (node (lf 25840603766799) (lf 14362001480) (lf 25840603766799) (lf 25840603766799)) (lf 4362543129) (lf 16443580645) (lf 107212987547678)) (node (node (lf 10671546503) (lf 8560262102494514708488) (lf 10671546503) (lf 10671546503)) (lf 126457193447558) (lf 8389566549) (lf 14362001475)) (node (node (lf 127004935774343) (lf 1343524) (lf 127004935774343) (lf 127004935774343)) (lf 12544308438262711230546) (lf 3211543) (lf 117653516124184))) (node (node (node (lf 4765048839) (lf 7896017207143898185774) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 8560262142076933308496) (lf 16308936883) (lf 16308936883)) (lf 6510338135) (lf 3473789)) (node (node (lf 783713206245908618) (lf 16912449614) (lf 783713206245908618) (lf 783713206245908618)) (lf 104466222563498) (lf 16040911047) (lf 107213927022636)) (node (node (lf 156134677839884) (lf 8560262104693537964044) (lf 156134677839884) (lf 156134677839884)) (lf 15772262603) (lf 974963) (lf 6420241635954756255760)) (node (node (lf 2751766537) (lf 1622086) (lf 2751766537) (lf 2751766537)) (lf 48934106488855) (lf 3178789) (lf 92369580261406))) (node (node (node (lf 92918464454789) (lf 864790089333997620) (lf 92918464454789) (lf 92918464454789)) (lf 134702591025317) (lf 1585320401457348696) (lf 107212047974416)) (node (node (lf 114358941237384) (lf 81372987424776) (lf 114358941237384) (lf 114358941237384)) (lf 16980091061) (lf 1941613) (lf 963869287243235380)) (node (node (lf 319523) (lf 7969741115451901263886) (lf 319523) (lf 319523)) (lf 44535523106831) (lf 2072701) (lf 9664315408)) (node (node (lf 1044936279962468488) (lf 127557845188696) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8191327264458147414166) (lf 3408193) (lf 116558836432926))) (node (node (node (lf 3020038157) (lf 138550545711156) (lf 3020038157) (lf 3020038157)) (lf 16577257623) (lf 1925351) (lf 116561319460888)) (node (node (lf 3556941829) (lf 9002749773083725561864) (lf 3556941829) (lf 3556941829)) (lf 1441187619047702584) (lf 1957999) (lf 117653516124227)) (node (node (lf 99517413499013) (lf 134150351650836) (lf 99517413499013) (lf 99517413499013)) (lf 53331750395921) (lf 1835200) (lf 1134999473395925016)) (node (node (lf 1062944631225090188) (lf 7674674288259443916838) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288921) (lf 3359063) (lf 1008898681950765096))))))
set_option maxRecDepth 524288 in
private def p17221 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16322f5c60f0bd50cf6307833c8b17183c2c545ed8c5217b22ebc6310bad17c631d85f08823191c20845898c4a1622239c61f08e517d630e84728be7186c23944118c1210422f8c60b08210e462fa83908bd717cc1c845898be20e4219ec5eb0679000e2c480028b0f161c001458b8b16000a2c6c58d000504ce2018132832f00fc0cb426d861e09b2295c44f0a552a7e1798a9e863b013418e434386220d0a0c6c1650319062e0b2818a830f05940c3418982ca06220c2c1650309179616a85e4950b10ec5424af7857a0aec14141a58042120c0d2420587260f720ffc1ff056e08121eac01701250a2618783d50511084617b8a7283a3059c0e8820f04222bb613782be897b12f42a44ac988862b2255cc061000e02f2097c4c3025d013e0278ab88c1b057c57646038822180c318860c95eb012c55d45d9875210722e7c4370765171e25c831f861e011c18f43b98b8e08d211bc15f046d0ac632385d905610ed61da8413077108de0ca82370b8f173c2e34af3899e11e42a44af185e20a0415a830489d313542744aef84e20afa2f4caef0bd12bae57584f48a2f145c2a4419782be12cc0cb4aef8c1e1732576c20b03292bae2438530898b013c262462b87260f82190c04300c90a26261804706410a1e14382b90511172e2e5859b8c56166a574c005024d0c6e187831a8b4318942d0426d80960c7a134c26d056a09a2573c56f0a77296c0a541338862114c238412f87aa0c6a096c12d12ee04bc4dd412d825a04cc4bd453582ca00cc0c240e781ce041a27ec53b08f214d227dc4fd08ee13ea572c06f01252b8e159894788aa056249fc2f70501155e07381268a1711d423b850a8aa7155c4a18553127d155e2ab8555128d29e653c841c95c30bcc55e4adf88aa11c256ec06f0129079e0b481e700412b6e52a810695b30bcc1824ad780261242322c4bf0a1118ce11d82be8983059c260849083a3074426080450349174e31585d28b9f18cc2e745f78c8a191c2fb4ad58022005c05d463983ca08521cfc39f0c7a17e631885f88b1f18e42c78ad38c26117a568c77d09921e82317c63d0ab216462c8862e959f2b3c4d981a913492b3e0e081b5133505ce0ae8172959b010c0314923896a132a063c5190839026e04d80cf018e254a04dc923019624ba04bc097000e026a295c2eb01520532293c52b0a4e1242565c5410ad9161616984e70ac5043e30a86170bc5042e55885b680d3042c004810e80cf01a400280668b07000c2c28582864701341914ac988c22b1e2b885a594ae18421edc6310b490c8e18783db09860c8a121c243057d18d611d82828c47005c093431d861e0c722e0c6330c450f5e31a85c0863b0f5c18e4ac589722afa561c07501752b06187831c957f0c3c18f44c5861e13120bcc179004116ce55f85b294d713fc10d45b98b2616e22f7ca6b0bdd1316262831e957f191c3084abd83ca086a55dc30f06452ae618784c506451676312859c8c4318ac31045ff8c8e17fa55bc5a90c25164e2c985ee956b298c3094ab38bfe191c31b46058c2e1812558c5910c052abe21d8358955b0b6454b45998bae18c42d540eb83ca29f2060c38306da0304075875b1136212c051844d05da14142b886450c9a16642c986370bde0da42078aad04562212556c575114a2aa44338aab85ae0a8c1824aa98a420b3c2b04aa7851a0c1254ec5d70c6218f2547c4bd0a1129ee0f282168e0b12dc26544d3893e14cc24084ca89a30fec44e435189a211d426940eb86a215d4060838308de11a421980ea8b77120424385088b5f11d423b85088b2b293c320424f828a158c03c84df152d041625a84d081d71d6c44d88a5089a0b540758a8f0faa0bbc0a685b30b7616642ca86370c9e1794541856f10ce0a8c54640eb85aa10bc0ab8159016e29ec07586370c7a19042cc85910b2a19142eb85af028a050c03c807f104e0b640f281fb060a05b4146810510ce148407c824f153a0abc2b7410581de097c1dc87a101f62272075c2d50e121c142f28a830a3a147c433889d020a008407580e70765041608283b8954b295c31b4aa38c922a865318a82953f0b641824a83859a2a0a54ec54102461e7a10fc28b057a087a54dc16902d60afa1a8c88501820e0c1638a871526079444d8801089a0ba41a8886705260bfc2ee85990c8a15c427f8a998332085a54aca9505fd2a5e0f28200952b294c2b84a938eb62a461188826951f1d6c44d80a10fa92a362a7854d13752a2e1a0841c95130adc10b4a8784661d6a542c2e109e615aa541c42f0a421582540ca6f05fd29fe2ef85a98c7616a21a8c2dd03ca05dc53e835103f929f60bb82dd03f529ee05c815894f303ac0ab45d58c76175253bc3110626107253ac1430ac203bc28e83b294e708ec0f282dd057d29c6217814294df298c2ef45e5885e1582287c6330b8d03061c1875b05f20302286c50d08fe143a060c2e311361f54050844f029a16ec2ca864f05c615c428282f7109502fe05f800f0181165e2cb85e494db11342b84a6b8c521932534c4510ae1299e073802094cb0e4c1d94a638c7618e2530c5dd14bf191c2d94a5d829a296e3278a598c2e16ea52bc6470c89295615482d70609294e32286470bb929460a28a4f8b2a16ba526c44108c1292e21282c70285119622282e70295118e232840b08c5) (ReplayFast.packedGroup 6 0x28ee2248a3a96370ba42b74b198c86201258bc2a7060917de1c783e70a820e8c2fb856e962b112c52b8b1385de28ea588c383086611c2568c08b15a12c360bb826295a302140104aab82ee076a524c53d02220a1a0cdc19b0501291e1ca80ec948b068405982148bfb16c42fe4a3b8a8215ba50dc1fb094a062a50cc17712e225ce2b381fc92e305dc13243df87260f7a4b4c51d04cd259616a856292c70104061494b811e08024a4c427155116e62dc8368890f0bec243494585de29742b745ef89860c6a1b3c5ef06cd250e03c84df040125062828570926f03e40a1492994c62aa2493c5710bde0da2492c2bd03f9234e213851f0ac1201628f85e48c0b2a942b045598ab215762c8864a89a30bcc10d43cd862a0f321a5c417075d0ce619c834a828f04040a34487816a251a1ecc0b50435031e23780c6867317b42d640c785e2031c4a388d107060db42ba8339060a0adc16c83d909f6134424389bb05420a643fc87cd0c7e24922a9c6050c9d13462688487890e1ef2269c4c3063d121e21587950f561e0c554833b09ce2c7219cc3830672031c2ba82f1128e2344153848709a6134427d87950f461df43de8ad10f0614840b784e7148e27f4253818689a7134c26887950f7a1eac541844f05de18dc52b857109fe1414570878c89a3100444c88a508561342269c77308021f52243c38306720a9c2ba88d1090e134c4ef45198c7a16442ae44d396322b4421584d1099212dc3fc44d190ce12de1678aa901f219045278142890f229440984c913bd07861a1841c81ab16a42d140c791a20e0c06a846f0aea11b423481e105b2031c4e18487096e0e4c1d744b7896e1e841fc87b0896f10042684487890e1e841f887b4890f0fcc200889e818f121c10081ff00e607a42538343018e14ca243c4a30a66121c27a41e187060ce406a80d7096e11b42ba846f11a2134c15381df03c2066428c84fb0aa62014494850d161a020c41e89651041154e2a9808310420a643c1451989fa129c0c68533006a14641d848d185e22aaa269c57509f6134a402c827114a020c273893689a7234c468892709a62012493c801052e219a469c80505a2134c41348d1885a2014269880110ce209c452852101f205bc04181470b32094a402c7830f7a2b444a244d389a6016c3fc87ef1026148407c84010106139c4a08949124e0eb427e44d391e22c5c04188d109ce132440944b78706226406b833908de15d4459842f096e0a9c3d188051632100402d891e896f22a4226809d05e20c1415a82d710da2aa431b8a5f14ae234c3ed80b50f46143442684010532141450c433985e20e0c58d830508de15d4236846906a20ad415b82d705b2134c19c80d501ae2c1425b8899116621b429087a308020a6450d48d385de250a25bc09d09a613ec25b88d3161a113c041883d10422a0c177863714be295c4a1c14f0ade24f6088853d0509234e4b1894b09ce209c41085211286234c196893c929721fc4a587bc92c724dc4a08555129112de26984fb096e219c410887f0106139c3ca8401128112de27d84b7161a258c05a850d0106209c41e8965962a1e0c29084011489258e04187c0896f252c25b80b50ee512de28687ab096e1ef24a5c299125112de29089491296139c58a433989a60e0c27d836d128e0ce403c83d90c7e143425b87c70fba1f043e687eb0a0a139c2908a48896f12dc492c50d1082208443f886f0152141427389708c7f066410a44b78a1a12dc4178851117e139c2908a49041a25ca25bc50d067612dc42e8b110a0a25a225bc42b155218fc2f6834a87b31f6c45488b310da113c54182ef0c6e295c2b884ff0a0a086c426433989a613ec06d81d505020a0c10a84b7099611e42a483d9083a0ce44b189250fb622a442688b310da1e8c05482990a4225924b1c50d105e1f045898b1510421e0c14c8962924b28ec58f887f16221ef4041829912492c7e273842b0b0a2c7631f85ed01060d3251dc7cd0fd614842738a3a96370a9c1a84b19913213244024b178fde13244134b158a0a206a589c81b015220ba588c8bf01522172587c4a1030d2c3641780831151251604184e712891cbe05487f0809b0134560472d8e621cbc054872c9477127c51d4a678092299a0cac4b303292c2e22b8158961300d42538261031512563d583710f71009e24a80268c1b121c23b853687a70f4c1e8841c896312c43064b0784760a12582c4b904d92c0e0d38350960312ec2674027804e07c40b94aff894e062a57ec23b05ee0a1257dc2dd152d2be6047835695e70bcc52a45d9882e11c220ac2d9060a0aec100435b805e06121abc357082a0d6a1d5c3ab0bb12b2e12280688c8f117c2f886128c7708ec131463183da1242314c47f09e918961ff83ed0f69187e21883b08c3b00ac06e458783aa0192055c5870155172e10485ca8c370bd40a94617896e2bca305c4b70a2d166e30589f1036a27a22c3c59b0b0d18561d8841b06a9055622a81548b0701ac2c1460f808e2b02304c0470c11087e17b821e895700ec10484ab032916ee2d78922897b16ec25e45cb8156172c0ca460b839206c44f6459d8b3a000a304c4b91575179e2248aca82e305740b8417582ba05d20cac15f0329064e0af8192862f0c2418b45bd8bce16f22d8c5e70b6117ee30b86148bb7185c2fd458d8bb6)) (q (ReplayFast.packedGroup 6 0x9422b2c5411241106620c8b9686d314141b442cf859e15925ecc2ef17b228ea573c2f703320bbc228893f15ce0a0a5f2c8cd17ca20e2614c2e1057d2a861668aa0984f04044bf4c25886e0eda126c2cd01f2093449b4c2385c213cc57f8a849843066417b8924983f066417b8a7a952b0ba454a4c1d83ca18fa5f0c2fb090a122c2848be08ca319442b84c1b94be295c5354c198892113445b4c178586303260ac2f1162d30061638c00982716a45fa4c1197ea16544a4465185aa19425c3c29114fe24da328c6490ca209261248b8686e705940b381dc86d30cec1b98368977b2ef442d409580560252607c2d9162d12de21784b6981b0ba45ff4c0b8bba302652b8a3a980f0e244974c05813a2512601c2f916152cae17b8199054e300c52c864f16f629a429e84ff1655300e15382ef08a22d940a5809d022218fc15e893e826f04dc2d54c0185d22a8655085df17ff0a4c17f424985aa09225fec241057d2fee52f8a57127a0af45354bf983ca093c32485b514d52fde25081fe94e3137c1ab42498b52298c53882490bc92c9e0808b2697eb0b3421481010285093e16a842f0b52298c1274a6b85de29aa480c52112012fce23a8532849b16ac2eb824c97e30024008806091eb10bc16a88f515d52bfe10081fd00662bfa5f7c41906a92f165e285dc97db00140844beb88a20bbc0a54be985be14bc21c856a96cb0bbc5b2441b886e0d6420d83b697cf0b5c56c4be589ce22c25f1c4ff013a08625f0c16902ce085a52eca6905de114452e411f823e046401048e391e223940d788e2817b001405e45538aa60f1a5efc5b7026f0f6c09b42538a3a03bc129493d88a20bbc52f8a5712792f7617c828283370be40cd4b8584762e1201ac265094a00d22b9c64f0ae52f6e1778b8a97b3193c52c8b70978b295c5bd4b9f82462f225c1c2a100aa04f2537ca6f0bc90d4e21b8352963303ec58c413b854204ea480cb9f170523d62d88bc4838b240447a81c5120d2f5e2d38bd585da297c5c74a7f94fe0bfa06ac0d502792ee62148bb897a723442bf4927889a249a5e8c429058e2ee607d814284af0af412b81fc82ff0b740bf8bb895cf14f40888ae6979f02040a04bcd85aa128a5e5c2d514e114ee17784510a7629a2492c2ef12492f2611d8280978f015c200813a974f0b545d34bc58c8615925e1c157009205625e0c53104c92c6616a8a710b622c625dfc2ed14752ef628288bc9573010455c494385aa250a5dcc02b03f524960f2821514f6027427f8bb916c906060c08924977700b41344bb994b629a20cdc11f03352ede088828a976b10ac1a48562972703bc5c94bb3857a09aa5d8c2c90ac12ebe214814294330b7c50c4bad858e128a4a0c44d12812eae264855a97532e1c328493d96f624f40a54b9582d62e52535ca6914d62d925d3c42f0ac61654575494394c616a416e842f12d22bac2b182bd12852e960f482be971f11445c74ba384720ac25d0c2eb029902e621782d5173e050a05bc0b9016d2e7e2ca85e4973b05640378b8c973714c41344b9985ce0a7c5b08b7096972d2c0ab4b9786822e32318c2bd056e18c20c4c2bd056e099205bc0b7004100d61328267006a06225cac23d00412e4e28e826a8c632a6c31882be972300cc5724b8f813e0532101c20304d52e360ab8159009202f25c5c0a1089e05325c4c17f03fd095612a82be869b0dcc1a64b878b2e0bfa5c2c2f9057d2e0e2178a9c84070af4101449b83ca07f20bac49b02e9136611584d8928b11444a24937859a24da4b8c2dd12e117ae18685ea8b130c342c44391861a0e4219ec30b06792d3e1688b4e96f711445bd4aeb85aa2baa0cac03f0329155e0218556895706d4255412f861e04ba26ac2f5128d12be1b284af041a13542834b8185de297c52b845116f6052c29e811107c12d3e2168b4e96ff10b417f8a7f169d2df621282cd07fe117c55b8b4c96f70bbc2b7496985aa10bc2d48a63028625a42f2493f833224fa5bcc4291539128e21684a296ef110c22f4b758c22117a5b9c43f084a117a081c06b004a040a5b8c44b022a052a5b7c45f0b4a15ba31fc2f70c7d2db60bb81fc924b0b74492826496d70b244694aeb885e0512251c0810289092e2518aea82eb092c0ba4b698092030a27ac08f09e92b5e00a8ad696cf00ac0324b6588a205325b1c00501852596217896496c3298417f4b5f804e17462e882348b3b082c1dc84b08207167408145cb8076172a5aec4b9099513661118744804f070401344c189b213025adc17f03f517461eb85d096b3111459b4b5189062d425abc485091614225aac2e705fd2d4e242847d09952d462448508969f020c0a24b4d884a24da5a5c11b024200825a4c31106a52d1e294852d09212d1617c84570246055a5a1c42515392d0617c811f02a52cfe2128a9d156e117a59ec37908822cee2128a9d16732adc2304b37829a2cd62d9845e953b0b4403f814487d3027406e4253871e0fa41d1421d953a094a10cc21d05760862589c44b16252cce0cc8286966303041c34b2f85ee2cb60cc8b2b95ee085a594c541163d2c9e2928250964b0e5c0764a6985de29a2591c2cb02de0a5c129496981de25a2590c2f1060918be2a0862f0bc929ae04e8a6a894f061c25384a50ad516162158584869b0cec1a64b1f871e0f9c1e54b1d85d2) (ReplayFast.packedGroup 6 0x16a42ef839a8bfb148c4bf43a397ea17f41d14639852e26722f1cc5d12f5173617485cc89330b5c24c426785be099a2e6c2c3181630322e2c54115462dea2d2c9ef036623fa2c5c31109e6023c55744ab862610e41d8449984760a8c1334483956e118a1d0c6570cc214ac32d435586fe1182187c5a508b50c1e0eb818a839f0574384417385ea2c2a0afc2f30c7105764e1815d0656120c23d84cb1389057618789be82b312640b940d98bc60cb419b8a2281af0cac489405385f60562013c053004e00f61d0830f137e0c9407289c2804f014c187865f0b1226fc4e089c5065e0cac47480d906aa118c30985a914c62f2c2f289650a3a137c01280ef00f20c3c4df8307002a0034031806501ae25440fa803d00d6009c0ae858b01e603c433882030cd905760af815d039d0d563428354804f17342e284ab004e073e4d681cf133d1a16122869d12f203e4342469d803e003408340d9861e26fc029865f0b12271419788e913820054006892b01b2018a32fc0530b12195618789bf064e27122fac0fb12f51626241847b0995144e16e8177176629f2271c23b05ba2c32270ca11169d123652b817488db08ec151896888370ffc346433981020ce21d0c9c108d211b453b439d8b5617e41d0439b85d20bfa1aacbd30dc50d4e1a489c6868f0b542d48a63176a2baa03ec71706e21c2a029c07d0e06014c21783470dfa0d541ce861311ea11841b683530dee0dc437c435580a6270a1a3c053138601f41fa870280fb014c03e86fd0a3e014c03e86fd0abe11ec24685e50c82293c5e5853118b6278a03ec313086201f41d881918a3a03bc05c407d86263102029c2d507ca0d5437b805300fa197c25185a90c262dcc38180e588d6119c53b407d80a601f437e83bb0abe120c23d848d0a62152428f854113cd01f603e8053086219e4072864917b22efc34e84870d99039618985a914c62f2c2f280ef0a3a0eda03ec0530776101a029c3e506aa1bdc4ef8655085e0c1c00f8015001a006c380841b0e06117c30985a914c62f2c5758b4f0bca2594077802500f20d1c03e86bf0a3a137c27184e10be20e6c28980e50b1217d40018679126e1b641018afb0d62069403280530322240a4efca710e02106c4ef4a71888e1be220dc4030cf22c6437e435588360d5423789de86ab0d5421989df8e0623d622086f88837106c217835508661c0c538845e8837106c237870288370db42318c310c2614742d48a6317962bac4b280ef00f2137c20d851f0df90d561888b4906aa0ed626f8079174d0d4e1888313086e0ebc1a983550a3a137c03c88f4873b298c2d485e517961474077839d076a1bf213ac27515d9275e23a847f09f1274e3fa80fb0ee926664e989df13b20c9c4e843c189921efa1dec3bd13220f044eb43bd877e0ef44cc4c5d92f2316e1ce89ca93a7274c4ed832b139d274e198832513a53166218847098af0c1416d85768b3b00dc0d9859c98ab0ffc60c4c538a0a22a2628c02f008e01925cecb9d019d064e1058192989f11d42a4417383e605ca4cdc8e3038e06ec4cd457388a20bb4295850514b215ca09bc0fb026e2ee260cc2e908463062626c3f5083e2dda625c2d9049d16ce05083790b65312622a82f502ad311e01f859c988b01040314c43848e28c21acc43706b12e5e5cb887a988310c41d74c3d987a30fe3ad837b0eb930f61c0837f11312fb60088bec9877023c0ff4c3987fe118a5a5c2f516952c064d281b3093a2c044cd4a658862100c532420385ba05dc1014c31885e116c55a85e494e3184c2d48a6315d6259403c8a7098330b245bb82550c26186453185971762153c17f431b89720c6a5ffc2c317fd2f3e22c857e974310fc1f6845e96ff0b340a1414f85de053a5b7c2ed04a92d362168bce9283110c60c417585da2502014c02902e92cd61668b4c8bef11242fb4a21858e28820c0c49f03012b1e2218ac708bd284e1ff8c3092bf284c4af820b12dd02661688144801f003c0028098834b059c0d24a2194fe0512508c5950b0927ee1738b7093e3027c5d048d5801e001404941cd839a2354068895293db276c0e588ec93d7178c48849e985be15aa497c4431635242e15c82b304c903a6074810891ef059447b490585d22b2247dc2d116fd178e2f18a3291ef05a40fe45e3865e28822edc5db0bc5095e16e825684b31aa411886ae84ab110c5b7408d811a00820e6c0c9019623b20e2c5a90289070e2d48b4e8373111459a814a836f096412a41ab835606e40db81af038e07120dcc1ab039a06e40e241b791ee06ec4f441ab836e23ec0d581c3038923ee50081ad121506de4f889ed036e23f2467c8cf11f606bc0e3890491f723ec0dd89ea919f27ec48f81ad1421033e067892f019a23b2067c0cf01a2233a61bc2bd056e09aa61ac04701bd26d610682091369284e1068209142530ce24084750a612f060b2816b091e11f45e04a8196d60b2454045b3888a0b9c23085b3029930c61f68780966f11141738b3694d7295c52f81e505ee29aa1f1c38d07c530be1c98b80985b2a942b1426f857e09bc10a45378092049a05ec0070179146e28d85369857001c00280ba86d311340518368828f0b3421481468abb15742ad4b4b88ae2d2a5fcc2d905e62fe25c7c2ed171d18ae22b862a97f70bdc5fd4b97901e05bc41c49218586))) (q (q (ReplayFast.packedGroup 6 0x19ae03c81fa899f059c0b4866b16ae085a132c16b02ca0646132819104c50c8617482c702d6059421789d31726195a143c48f090a15240b38321051a266c143432185d20c84364872086430ba424784850a920b1c23e8167001605ac0b2842f1422274c32b851d0a4203bc36f826904d60a9415986b305160c8426788e294230ba43644a01956a2e821a5cc5908620d2a4f7c5a91669279e2118bb093bf30bc2ee49d394de0bfa348c2c70d2126ce5b28be314d108161fa8204934f11141ff899d8846117a4becbcb12d703bc53246bb87e61aea35cc16702d20bec35c4935888615c21fbc3f704091ab6356899d0cf91ab607d80f90db919ae36886c304461bc22d2c2f10b4a05a40b582db057d16962d283031535169636183050b4a05940b3859b034e121423e84cc8b4b19ac23e848f02ca0b0416b872706e61ab4217853312d62a0c2d2893486e72d4c1b9493583ea07cc49a48f191e2239629088e48b4b01e45288640837f06fc2d246b9816a0852335ca9b0cd61ade0d3848508fa059c0b284cd159d19ae16b800b003a1adc35c86a915b625f433546b785ae002c00e86b715b6269c5d3868f12fa1baa4d3c48b08fa05944d3497d891611f407c84f712f91ade16b82c10d5a1adc21789b30b62190c29082ce93671adc217848b08fa05940a289a789ee24a2484c16902d60b6415f41bf837e06a4484499d820219ba4cdc167002600740b58bdd024d18d631a89c291c7266c47189b3035a269235dc44b022a1aea4bdc8df13160ca44c64939859a2e1a049c939018a002c00c8093125525be33785210d1d25ae35685210d6d24e603f86c2925307d40f889a691e31bac291871c91cb147c36e47f38eb61dde1c083750ebd071615681c48e571ccc1bc87aa892b116424a87a28e4b312c30940d781ae243238bcb6102951c3e216808114411c2608a83ef03711bf617d80b502a51ba65c085dc8dab0fbc5b946cf85d20a7c364ca3b14a6006a362cc49001a135223dc1e5157a085454b847b03f5195e16386568d7f0ba4161842f170d1aee17386a597be052a34fc5a914c629d234ac2c7053e1a4653f8bb8895b0ba412a43a3885204041d141b3836612c2006c06f0062003220fc04b1581081620f845e820718dc3208a5f149e05345e5810315d506c62298204832712b40d8819289b7136c0388342801b0034533468d801a2d2a33fc00d1729047e006811e816f003405b4631801a18c233dc00d168d19860068ad083cf00340f34527801a149a248c00d0921008600680208cbf2afc23f83428cab19544b7835f147919561ae836112d50c1e01783068c6b23a419689be8b1f108c221858e8b1722e428288568b1300b456644f986f22932260c2910d7512ae1c98403075d050607d814082f3003410081fd00de05e215ec2bd056e098a252c1c103e22d7a046c00d010e0232244c4890eee0a4c3ba448985320a7c3f9448381f2274a23dc00d094a130222ec00915d10dee1bd83711135106e51a8939069228aa1ecc3d911e206cc4d943d9839606d4472439b82ea296c2954355847624f2189c081180d086e1ff829f004f109401341cf851a006a0d2c0b505f62af2072c2c305220bfa05dc2fb07b101f659b820d158d00f622b8052801b1c24006803d0e49003622c800d0afd009e5bb86190b2e006e163839a801b073c05d86a505de03943928445001a009c5a884610c22297c52b814d013a2b8400d86d4801b003401380e500fa1c9205dc00d004e039439280bb00fb01f42c5865f0e5502ee00680e50e4a110c21284610c22295c00d821b0da9007e1568144803705d438b400d81ca1c94006802708360d542128b6f04221b52006c00d01ca1c9433084250d1a0ffc05d845e802b0bc432a400d8626003429e82f506aa0a8c31a400d85ea009c16c801f002a003400d8b1703490e861ff848286ab0394392868d0dc61ba2189c02705b22d4417981e5062209d4182431185e629ea05dc61114be295c0138b51002a006c05d8ae107420c4434f8b8f0d9d0c465ed81750d29073e07284250e4905762218354804f1b140728725084a05742c4836d004e073c30985a908720c4c1688099028601e407783b708ba159c188445d804e1094168814301de12ac1f28b4f09f2120c33d41cf8b120db4072872508c60f940e74027884a122423d84f7004e1b24348845d0b5219e63098c3888bb2d3c04c870f00f20c420aec0e50cf211740ae86fc8cf303940ae867888bb039439284250b120db4221867f08ba184c2d4815d0d7e241e1688bb88cab0a8c583461b85de2dc22cdc59b037a07040d48a0084370bd45a880b50436186c10c82b704f20c122c4c7090b12195247fc3ff08bd23d617685050146249a2c7c58f0ac5039607281ce8e170c9c19a890c8e0706fc0d481c1120d1c0604086f985d20a7c51041d185b2074237bc425158d1b8e2218b7c8907120c59a4671813a2972029c0b500a50d666168a6886230c441ac41c5838a184a27cc48908f613e45f4867083a3057c0e88a9e8db703ec5a646d996722d3a366c2d103ea051232dc4250cb51aee4fd8a6116a9195632a89c08d630cbc4874409977203ec06a415d8812057234ec10f05fd1a161ff865a8cff0ffc1fa867e8ce31b6c5a786ba8cdb24a430946618882111434f465b88ba2adc59a46578286) (ReplayFast.packedGroup 6 0xe762978a8486cf0e7437d4339899e0ba419c87070a660f2219cc4c106ce0ce2260c6a305fa130434543398e0e0ce433245538802270a299c3f10a650d9e1b683090616121c369871502ea14142268366873b0e7433b44cf899e1c6c1fc8706899f133c4e1433986fa0ce2267c3e50b4a100c2bd8553061a0c2c26785dd085a104422687128b4b0f942cbc68b073a1c6a2bdc5390d01042e1f2839d02161bec1d3c4030dfd042e22583a7021627ea293c0ef0a4d15762ee8c168aa70fcc29cc2e90a650e8e29183a2873b0c3421480fb073a2f42299c30d0612150451d84490aa50e7e217830d100a147c1cf45278a5e299219cc30b175a10b419c44cf89221a021e7c30d061215041e744c188a20c34185842d082217743798491853e006a207c44b13f60fcc2db8ab1074d10361648b54879304cc38f43a7861a0c2408a83c8874b0b5c3194373874a10341d3435386a6028c04f87dc86a7214405087c683ef07dc0db42e394be295c14042678476099a143c167081e23d20aec15d156e073a132c4350ad509761a9892a84b71154083815682f30bdc1538b2c82d30ba41648c1908460bfc2a885550c0a24ba0b3c2ed06f21414564415d884205720b2c0b50431002e0058168801b002c006415b80161b1208fc00b02f10236005808c821b002c34641078016047a05bc00b016d024e005867a8043002c330401d8016149a00cc00b0921004e010800b8d6e09940ad809304b6097400582df00262a6a005c10d0016007408386e70032059414381f102ce25d2143c2c705fe177c2d48a21027e109407c868284bb096c2bd416781f21a220adc15b0126096c37784250cea059c1ff844304aa2df422f85410dae184437682a5168a130434c425b8de2096c1b98013099d024e12e85a501260ba432e82ef05da1a6435c86ca84bb056c174825d05de0bb434c8be10d9509761718c0e82b70974143853302b5097614382f504b90a1e14382650d5d0a1e34985330d52088c35582f7050d14ce0f7801882b71aa4357815b0446196435c86aa86a70d4c4e044f9884613e2260ca5714be1144260814a8a6315044e644f5862a23aa26dcb6b0c6e295c58e44cd8c0a2c4a260ca4916f50f861c9840307c105ee0bd849a8957150451d83f30ab902ae0ef802f03b901ae01c806b015500ce0198adc8497159c125448f84822c92245c1d906a112160ac81f30ba111f60eb835088f70ba4221865082d30bdc0f2821503420b840b48bfd0cc105a617082f703ca090c23d412b884a0b9c22283ff08be06e430985a902560b1c0b4412b8256292a0d9c2c3098105062148140806f00dc0d941b1880606c2232c4310955053e228814e87330aec318434f869e136a183c4a1060d09be17b826e86430b545934181893a0602180cb0903fd05ae58a861082d31a7422f410385c213cc4a540198d8605a40b5801906421c9c0b4816505b207ec03c88f709be2e9a00cc3010d861bc4009816902d630a400c86d10456198a00cc01905820b7408186d105ca1c9c2178b870d110dce0b4816b06430b8400982be8603122c242816702d20bdc2848216850f059c0b48217042a13fc338428196ca08345344019891611f40b4816503f613d447b401385f20bdc24584850a12059c009801901861b4412cc9b504b10996242847d02ce059413281a7099a0974180859a84cb097418083730d69097648485a484b3253c1058956839f0b34251415b84b208cc11786bc821b0a7c149866e82071b5c086839904b61b84375810312de096c3708c550dd5040e212865302b602e44f386370c82190c52f85fb0b2e2e8436f81cf0d2e0b9c22289a7029a119401c80e30205073e0b3816b05f2048c0e78280821b096c08686e10dd61b741fa8c18821b0074005810d11e211f42478539184e0a4c163871d05d2274a12dc00b003a0a1c12d840302120974356840311e211f4247853112fd097612e828704b6100c335847d091e14c400e800b021205ac0b2871904d50976143825b080619ac146868f05d2097212dc25b0642199c29982fd04ca0acc267466b88fa002c00e848f02ca04245cd466985f22e7a299c321050e11f4005801d091e14ca333c321050e11f4005801d091e199c299c533020e299447886b28ccf0c8412d87208643096c143816b02ca1a3c174829f064219a45e0826308620e4c0778667058e05a40b282ff0bbe16a4335813e8ccf0ba422982c70d8e0bfc47d85dd0bbe1c342d4813f00fe199c1c188e48cd30a1c12d868f053e0c8417482c702ce05ac15982ff0bba2f241418a57024614f45bd86a686431a3c23e800b003a123c29981070dd6299407c88f11311096e146828708fa002c00e848f0d920a1c14682c712fa096c347866905ce2d5454089d30bbe19f428e88e284bb1a4438e425b85d20a1c38882c7051a0bfc2ee897d0a7a114c350839317021a9c190825b04ba2992350c2c705fe177452f869108fa059c005801d091e05ac0b281090a621a841358beb05662eda4becb45050d18ae091862a8e230a1c39382e9051a0b1c17f89d30bbe14742d48a63179603bc5328805058e0bfc2ee8a570e22113458d496b8a3a25aa38cc25b04ba29943448b190e311b26299810714ca1b24356871d0852195a472cadf17021a9a471c5a912f91c8616e82648d932394359c6ad0171)) (q (ReplayFast.packedGroup 6 0x2a122c6c45907162f3c2cb80bf05ea115c2c680671739165e2c6806708b20e2c0e6458d979e0b642c6830505ea02fc22c838b0aaa165a1efc3930b3e0f7c031459f805a0ec21efc043008e0f7a247c17704d1047608e848e819303244a8459786a6254a2c6c2a7179d00ce556803303f904c60f282d914362ab2096c12d11ba239c09888ee8afb11d431440a3813e028c3b744e9848613a22bdcba50031157619b890e891b117c246861088130b1c14f84088aab0de43bb889a8a370b9c5ff451184561e3226ec4dd00ea0d0a27cc22b0f8d13c6092811d00250a2e11d828a89db12b45b7874689d313c42768018892f151c2a28ad688db28b43588a1e872f005c1cb81e087eb0ffc1fa87a6884f090461443b585762f0c0f3416782ce1eaa15ec1750f5501ce0bd80730aea231c46887b50dc621da134c2bd12e609a2161c17714fa07fc2b38188852324f4308417b8ec622440bd846d0fc6125c61083b482f7224414880730ec611b445c844d05c22a14279851d058e05ec29788770526305c54a85df0b16175417d81e5057e08e449080f90f6905ee21383b505f607940bd849b057e05dc28d42918ec622444578081085a1be43da411785220fec07e82c28007045c2d08002892f08ac42b447389de13ac00c446d88da20d21dac3b5112111b61188890884f215c115889087ab2f6c52f855c873f0b340a24339954a25220d5cbd7179901ce03988ca8183019c0d540738f6a0e7c06080730ec608c41a286c105d212442ee85df14ae298c4b285e5105a125c22685711636140428184e90a220ce21cfc0c100e61d8c118839f105103063b1807301820f5427f82c911720ba422686bf0ae22a5443b8649051a250a1eacc1f076b08cc405439f885e1c0219cc62106710306039885704561d8a035c0c100d5000e060800286d303042c64339818217ca143c0c108e501ce3da80731121093e1ea812680e701cc3b1828704222bcc41a822f1015032e17982d903ca2bbc54f40738ec6032c03980bf0b16143412787e280e7115417a84d5171a01cc1d28286859f109c29282ce849f255c04f80a1109d06de23789c2821f10bc49b40cb8afa032c08788c882cf0ce41b4410f8f662f4c25b88748197059c087876301961ea459e84f90e4a1e02065c167021e032c3b1842305ea06dc1bc846d08860ffc16c824e836f06dc1cf82d90b3d0e7e2368b3d096e207a0dbc2d7073e07945f381b703fa0ed40fd439f88da110459e84f91426184c61885a90a3a0e7c5e5446d905a110c2d24287896e21da0b3c10f0ec60a1c3c5810f0846059c3b142878b7a110c2118287106a0b642aa846108da184a0b3c1670f511556211844308c2184c2d48539966a21da143c4430ba1043e3b187b7021e0a1c2218425081e1a1443c428786f222ea087c76310b222ec072c379050d032e3b1853901961ecc44787e117a621d417380e50bba297c5c588b6819715ec2aa84230ec61f8c2d987a90aaa1f8c2bd84430ec6043c06589a6821f108c08784608197184452f80cb16c915ee29c88908aab1f9429c87630aaa224c2bd8837184208cc406457b8462224a2aac5550af61d8c2118597108a2e3c52f861109f222222cbc5b30456213a2bdc7630f9e08ac3e145558ec6224c11588588a731d8c29c855511921f845fc88c910662f4c48088748aab165c42a424f849e2b4a29cc7630af6155429c45d1967616f61c0889e8aab15543db844517f21e0459d83810f3d1556179855503ca11142128c1b0b730ffc5ba4555888a15542d2c3ff167d167e12786788b07093c309457b8ec614e42c187b70af61e2a2c1c7630a72160c29c8859073622ea29cc4430a721dc2260c2a3098114e64688538862313fc18845978fc20e6c45b45838846269c308861314be295c5318b8f17d62dec55481110a7a005441f457b97aa184427c87a88aab20dc2aa89a70ac30a8c5fd86108aab20dc40f84230cda269a29cc7e50f920ffc21183728a330fec28f8519100914ce17c825b00de251a295c44306e20cec29580a90a0a16e20c8c2dd02ee08ec0c8420591a62ad4102410f821e05a2267c5dd0c2218dc17f899d0aaa279a260c2d7047625a41aa40e384760a94573403997d600e45b240b9885e169c31b86cd12c900e60608521007212dc54180b90c82038c07f8a4f022e2bac2c1859e86ab16d43248b7b17d614f40888014861b0bc41518354861710dc0468614818313040608425061a0c2c221864707fa19da260c0c108861094186830b07fe191a207c2a317cd0306060872286d702741b543c78a9a15821b9c66d08bd0ce62c9864d02e90b0e161852306720bfa1b3c0b116810c262118a011551042e07e810a81830304379837306ce0c241f883f30ced0c262a08449061a0c241e386070b7a1a8c30d868a86e70d9c624811106e610bc2ba8728879f0e0c56f439f81de12621b3c3670e3d0dce186830b0892180c1e7436786ce100c38d836707ca0e7c394857506e50e9e534836116c90dce06086f286cf0d9c38340c181820dcc17485330e3d0dce1b983e50806165a1b9c0c106cf154c34543398bb60dca085c52306e5030619c86f502161a6c22a80c107ca14e41d383668217103c0858676881f0ce437a80c108a61bfc2078676818310cc060847087c3298c2d48bcb12d617921e4c45307c1) (ReplayFast.packedGroup 6 0x1636082816584f205921e6c3f1079915b608c808c8ac3148c0808bf50b322c8a2acc2db182910ae17e857e81eb07b4547400381ea000a1f3c54d16450ece14f86ba87471f142c687ca871f10b449c43598a8215645df40358ace00d2158c7e710b60e6c45e41df88720b341708b7f028a03bc03c83b30ace2a5a0b1c38f07ce0e8a0b0c16102c60ac2051c0a30f1202843b441558892150458f8ab311a5048621583588237251c57181550576048408d81de8a730b5434f42e385c6169a276cc2b188913760cc866884d72ea458d400d801a1ee2019c23b04d500360198575001a1e6c17487830f46088c47d82310f1a08b414987330efa1e5424380e30ee5133e3ca819d81c61df2006c4cf001a1e343cd82270ef9003626780330f361e3417282e1058e10843b98455033a0bfc60b82f9051a1e544a3815705860034247419d8bba295c15e4093833a024a267c4cf00661e8c3cd873305c20ba40f2870f052616343ca44cf890e133c3cd87730efa0a7400d8a6b0bb9133e2438c210ee5125e170856b17d22bfa213c2e109de127c2b543c7957e09b461a40d983ca0bdc21340d793d6036406b4347897e131410c40338f721e8c1e380330f7a13843c1416781421eaa019c7a3068e1ef43998bcd0102169c5d38a5f09be125c3b984d50066059a24bc73317f22e3c3c643478f461ef406384970f1a14343d581750a0a19241a389dc892f121c5fc877288af0a34206416782ce1e321e3c7a30f361ef43dc82e909c21e0c1e38733175a08ac2d3878d0466295c3be8c1f09fe29b43d543c78f360ba43de83c70ee60be424389470f1a1eac04e833b02ea141424b8926878f1ef427087830f360f1c3c6842187361eaa1e3ca6b184217743be829d08190dfe08883c883a307441bf821b110d0dfe0e8844316fa2344436435386a61d32131c2a5179104ee151863a80ab015409d425384760a940bb826304a625c20e8c21b08ae108400a81d106fe05ec1f7844308be18443098a570b520f1c5a7874088af00540e8837f02f6108422183ef08be184452b86130b52115c1e383ef126e0be42a0875114e613b222bc421088605ec1f7845f0c2616a43088a5707120f1c39b426f85e209bc62b437f83a2115c21084cf06fe1b54308861314ae16a449b8753081e1372267c457099e108429c844307de103c32d87528a73110c1f7845b0c22295c26e426781de14bc13344dd977e1d32267c44307de108422d861114ae184c2d483c688af005403943c789460dee1568a3a83a30f1c1bd8457087e0fbc210845f0c2616a44458937169e074443088250422211a24cc27d0a61115e210843f07de117c30985a90c22295c49b8b4f08ae1bf446880cb1041115e4688bbf10810f1e00a83c711210dee00a842106f622441c487d0878f0ffc21080150886117c30985a911a214e20e8c42103a10e26177870885930fcc0b4c54116dd025e16482e9088630640b484cf0bbe295c53183c7125d00565e78015012e1e8a00ac201002a025c01e844300c21d742d2882a802b080404b80150fb60e241ff8443084a2df422f856110d5005604b80150fb50e86077852f093100561ff84630c22297c52b8beb16f604441d0853d00290e861d0886c80732a0c31b8a5f00710e2621282ef07fe0f741b08b58812f115c61e838908ae025a1c4c45709ba10841c444dd80c21d1210bc4dd042e0d0a22bc56d08ae014c100456d8b4215b43b945a18b7a15b42d086130b5216ca2dec56d0b42184453582008b672d3c3c145a1888a10842cbc49508c114263e084e70fd50c4e0cc863f043207b42848af6812f018422c80970625163617b8632842f07b410b456d86f62f3a284c5470a110dee100837b0886103c5be87cc8ad326ac2a589a486f70dec1004385888a2df21bdc2f308420dec308861314be295c60d85a917d62dec0f28937169e044429e801510410dee222842111fd0c3e1fe845a83a30dc40e8420d88860c3c2b6420186f6213421282ed1152141456483dd09290436056810c83ff14143ee41e788b215da0c5c18b041a082c4ae418393ba082c4d74019804211cc10081ff03d2079c0c1801886f711641bd83851381062e506820912d904c60c580c5026115562aa87f282170fec085425b85f2096a2a2c06100e514ae0d38b0089b30b9c38b4497868e1922246c44107fe12321eec3ff158d0e2622186d884eb088c3c14225805a036a0efc021040107461768505061e15c20c5c847044a2092098c4d90462206a031c1dd03be00bc0314061979e01842078bcf00c20bcc0f281d105b211645a28577153e0a9c6118389187e09bc13a8c2b135e04c40c5873c874b12e41ee412585b208ec1d28ba503ce049424b8b0680c315140e88bcf08b215a42bb858d157201840b9802b005e07fc279852a8b1b15140e8873d08b20d443f9838b13d915a60e885450ad21cf22bdc3ff0ded15a61a8806707b114ae39d874d0ebe14ac3ae4545979e0c5e16c8c14836b15142a381b484e7079c0fd41f789660c5a0e8cbcf0b1a079422c81d1153e23441538c230aed07465e7858d153e0a9c4688b4508b20e240e88c2b15ba04c2019c1e505b200ca0f0c56909d607820e8cae103a207320afc1a102bd06d6139857a835312745fb4061808a01820c5c1a9036a268c4ed84a103ee062a180c4f30602)))) (q (q (q (ReplayFast.packedGroup 6 0x561f68025084a0052012c5cd0f35005600a87bd05b6002c60a80250efa0a5c3c683590a3a2a141104025816a04fa00ac43f06da116c3088a57057a005416d87bc802b179c27f878d0dfa059456c400b802a07443da802503a21dcc005820d0401002e0e8877302720744100879503a21e6c00a81d10f6a002c0e887a3084a00540e88ba10c2616a45a782688017069427f800b043909a62e68780843b10940e88905043a0dc423d87a4843b11ec3d6420d884a074410e86fd05e6116462b801503a21ed43128541041a13fc0b2426780f210520ffc1ff0f8d0406462810110fd092616686130492186212bc2a9108d029621c83ae80d701ac1b180a7014a10441b483c50a2a0e420fdc2cd03f508fe22383cc80130014004423d88922ca210ec495001902a604580a880f7091403d41b584ee06d20f5c2dd091d0026004830a804b109401241e389ae141c19e862681330264421417d91360e6c425416d8b4e16a452f8a570c260e9c230416b846620020b4c4c315e9027e5fa85a9013d021e0d1828a80ef07ac0578341010e01da0a1cad50a6d04e622c8bd2826f03ec45a412582fa2eea081c2d1084a050a054c1e505ba2d6a051c0a30e5901ee03d816900c101ee01a806100f61f8c21282eb0c4a2d6405488b8813f184c626407b80f605ac04f8061002a040c211812507ca0e6c1fa8393086e0ffc15e85390c910496211844508be0c343084103802a078c0818137073a08fa081c1e3047a02a445f8015011e0bac54284f3020604e4180852d04ae109461d816d057606e412f8111164a04920f1c2690152078c09b83e5002a099c11f8649072614bc21285a90b9e03bc0a182d1105d078e13480a9084a111422f861105d620bc0f182d105e20a8c10e426985d611140a68a590c9e099c11e413787fe04da133c3ff057908fe1cd83f4847b0bac2128b58813f018401a8459017e15541c589530152027c3af416b80c200d43b983ff05da10940ff8ac6826f0e6c3d6409987362202020c04100c901f606e896301c101ee03d8061013201f409580e787fa1e8203ec2eb084a01f204cc07b00c202641ff879a813310941758b590152222a03dc0350fc600d403d87d101ce1faa03dc03500c2005403d839d0fa20b943b986950fbd01ee3e882230f8100960b58ba080070b4404c807b028600940014061908200d4030878d0f8e11141ff82f104760a8c212829108bd018601a88470f8e04ac3c6403584d208fc0308841047a211c22c85770f1a0bd452a8459059200d41ff881b10a61fc41508136806b0bd452a82d717d208ec151803480c309a4420836704d2018411ec1d10f1901863c68061047a0dac309854505ae099c1ce823b054625a442e42678c2616a43088a5714760ab45dc8852847b08f403082d70e7e1d8c21286d505a2184c11d82a30b5225a448381430e9e0e843a5423d80c20b5c1b586110c26295c2d4823d084a2d0c40c823b054628ec4b482ad103a099c0a1436b8daa215a11ec6110c26295c2d48b43102e20641bd8bb880c301841ff874d047a118c30985a91686206a1b3c269047e211a19dc48117e50b0e410886d0b0a21fa134c26910de05d432785fb084a0b0c433430f817a3112158cb3f0f050aa6282888a82d310940b4426984d2109411f82a903ce0ac43cd844102ea193c2fd859705ea295422c82c90efa0886110878285932a14279836718750b0e2208375061d0ac6212848c85531eac21282c905da0f745a2858a826f0b4448381370b5204443098157087a0fda134c26901ca0bb4282857b0e6509a63d583ff0886109422f826908862cfc3af42698c2220bc52b8bbf0a8909361c08b3a82d30fb40b4424394ae02e211fc2fd179d08f61bc8850805700ac57242259742302430840e78846025a018c0e70062089210ecba3127907ee4a48525020208720ddc1bb12b1072e488819f833e1574516419f86620ccc48941738092188c5b4401d800e2d8a00cc01d003213cc170808f152e2ef428689c8821b04340b9416d81162e2209cc2e102ee0aa41618269011605b411e813882db0aa450c82bb14a904e60848be90a5e0b0c4b88021047e0174239819f155500665e9801d02720064005c0b500150066215813905e600740f2820705c2002c05980d9048600640d1816d124a0e8a0b6c7b9003a10ac09c82f303ca002c0598c2904720b8406c802103f605b41218019034624943ec8299085a093209cc85b10f61ee400e842b05622d141708c1505e20c1414680f912820bb445888c7101e22f42168bbf07e612ac19d85050c92192c32685f107b6164c0e5813902220f0c1b58152885722543dc82e911620e3c43d436784be315a1b2c439092d0a06174869484df19242da828083db2f1400d41a181f225da046c08d06ad04fe17c836702a615b406e401d88562254468842b112a0b6c2d08ad90b32203c09f801d0fce1bf413c858d159d04fe407887b1072129c21c85611185007645e844d085622542d082db15b216645cb880f0f7221ec41c8561118604fc04e826f003a083c0828ace827f03e41778299059605344a285b50b6e16a42ea83db027e2c8c1f389290a9614ac09e401d93520b6c4a6826f04320d940f681a1034609ec4d0801d139a2b142b445a18b32203c41c822110b51666215855911290d6e29a835b01b5) (ReplayFast.packedGroup 6 0x45e08b855f0af1045e46880270a421ccc14c80890e762d143b183f30c5d0226399814b011212dc3b34089829605543aa80890ec20b9c08b4089833e06943b1845302aa1d540a58393080602220d2c1550eaa06cc0a541558aea067a0a5c15505de11440cf82c702961cf414e81ed09b214f42a081110ec60f243b086950e65052e0d28745004e08ec0a58767058e0a94071897109c61d3429780ef05c62ebc3b041a5804e08b439e80e30349055601388d10ea9052e0a584c10ea9052e0a582e71541052e21782d5004e052c2d48a6315d62f2c2f2856300f207d4077851d09be1d1457d82030e9a089c39e414b804e16d417385df00360a340aa814b02221924137856f0e9a14f457e4155889e1d7a0a2c0090aed025629e84030c55024610089fa811b14243ed408784be0aaa030c0090b010156367878c809b0bdc2a38086804f009c00c887f013e15d4430401985aa025443b80190f9a009c04f886118920444026815510e5013604a88770a82009c00c87cd1892044416a879507e60134436806101221d4c27084a3104216ac1ed831700aa1fe2030c04d012a21dc2a0879507e6157c30085ff14c618b416180610ab60c5c3fc84c910cd018616c80190f9a0bd4553404d804e00643e684d51892012421782d5012a21dc08c804d051a018430085a914c6259426f808d0ea62a740a282671041018601380190f9a219c2a08c49022208fc437404d804e00643e68867012a21dc2a08c4902221e5402683db156202445e38752809b009c00c87cd1892046443384d500920bd4217809510ee1e5431e85ab12ca137c0468753153a015c4108061061e21bc02684f4813f1e5404a809e811b0e0c046409580322d143e640198032025204fc6cf10ed006604f887717b21e52004c00900310036004800c834700245f2419f80121d920b6c0091199058600487e682bf002444a415d801221f209cc0090f7104ae00487ba824f002441d411d801220e2089c0090ef5043600487f6820f00243f641038012204207fc009100503de004880e81e700243ff40f1801222f2073c00910b5039600488b0816f002446140b580121fa2057c009114502a60048758814b0024424409f801221ec2ba800910fe21ec04b887316321e5204bc2ef08a20f8432485b516f6052c29e837e812b025c04a8872812f218417386950f29025643082e9012a1f3404b88771476193c52c89fb0f29025e00480950f9a21ec201839310ce21bc3ca800910f6114c430829f08020e6c5c089bb108217741558b5518420b14410409590c202545a28876812b1b3c3ca4091801221ec063813310ee3124088886f047e219a044c6e90a3501ee29780a480ef0aac244848312ed01be05784f1097901b6034811d080901ae03780d30129014e2ef8490800b001c00280a9018500f6224842f0172138452f8a5717d62d945bd8a690a860f14208806d06c6078a01ac433079d009e004887a804b0fc45d5401f8396067c51983351455005600a88090a421fd200ac51f0a461fea005c33916f5002609c80090abe079a004c0090016007c00a8025007a1bf443f887705b6126456c402580a6005410d8860801700543e6805300d6109400a80090712002c5fc86e51042009c437400b80a6110c212801f0016031400a8009040e21fc012882105a221bc0b681031772051407b80f1006a16e2035c01500a61f3400a812b10c1014e00a8794804f0b4c177844307fe269c1ee820504aa06e45ac858f0c22140c280853f02260d8c27282870bd6104200fc0150886014c00f8821049a219a00fc01f00d61514013808880d7007c2118015012e218200fc01510fe005400f83ff0f29007e029801f0886005459f8820803f014c5e782db088610940048545003e13cc1f68541152e117c12a80790389007e212801503a22e843c88613010216a400f822480a700543a9402787d60fbc3d04015802a0ffc073801583ce009c005843b0012081c0628443084a0b3422f86110c2616a41cf8bf516fe03fc079803500f22cd403b84590ee6005405a803d00a61ebc37e80db082e101c2cf8106806b295c52f82ef16ca2fac5348b7b02c201aa013c03500f6009a044c0090a8a0b642c18b7280f7109403d842500120bdc221845f0c22184c52b85a9166a0e7c39a807900fe02043c287a50a8a049c2f381a3062101ee2218372804f002401a8443084a117c30985a9166a01ec1748027095a0924563828d051e14f427f8b2f0efd01ee212844308be184c2d48b3514c600d4554879c806b110c5e7842508be184c2d48b350e66057422182b100121e8c16d803480c30bdc0f282d9155a0afc0488089048202dc0af8012806b079460a8c228013110c01a878d0012110c01ac06116fa00d2004c07b179e027c0728443057a192432785a90bf61094030800b006a118422f836d07ca2dfc0778009021a1892072c2ed084a1cc4282872b1591027e030809f006901ee07287aa80c3083403d80610dc61da203dc20d00f61f3410e82ed041a07fc49a89ef0c9108763b9820d841a01842228b7d0f1a083603d842107360e14437420194b2193c51d41a58e9a0e6c3af416584621f0204fc09f0f61054e39982310f05049e0f282d909d22ab2021c043024d0136560804d0096054a09fc4f315f100561848014804b023c27982e1152d)) (q (ReplayFast.packedGroup 6 0x14e163805300f61d6c3ea822b109601ec3ad8231104e30840b540538122020c03d82fd0eb6014c0e2821101e1024617480831136024444e86950f410246226808105fa01ec1ce8867052617340a5809502f5020e549807b8102020c1c1800d01321f5404080830706024403d88a509c205f44138c2114d620042ee829b081901ee04c87d50102020c1c1809105d201ec34a889c81332d1404080830706026203dc07b0101020e0408083114a1e84367889f08a610d41748695092222742ee840307262e0456f87d48107157c17e857880f7020c2ba807b068a02bc0548882815f020c2ba807b068a026600686cf113d01ee229839308062e042ee809900f60d14248800c80f701ec42f409988060e4c2298b810bba169c28d8823085a077c04c40a997b20032052c45105de297c52b8beb0ade2c4c088853d079205ea041c1c30c9216d404180af08a202a44f880a51366066411780f2815f020c00484e1015d020e0e185b50c920d142168083169e16c4321858517d6044422882ef162615bc29e83c9114215d444186f9001903c616384a30b52177c60b809e81cf26344c78327131503962248541053e052a05bc487010102d616b813a811b2fd42ca82ce804b0094013408197a6009c05a81610102057c0a2808907aa03c2040c145011202d40b0808d01ce02d40b08bd3004e02045fd8b2b0aee169c07b81cf01ca08bc08e81e5184502d617c808118ae15fa055c299004d02062bf82a7027203dc0a280890aee02ac05b8229045e039c08e808103ca159c1b240ab97a6009c07e808917a6009c09c83fb1706304c2d1408d873603c2040c57500120b6c5428155011a137c0448bd3004e10b40e780810b5a17b41a680f0811b2f4c013856b087203e403485fd016d01be4ee89d5065223ca018c8e113260ca44c8401988f2313a005c06f028a02ac54f80c7006215d4243801911a2023400580bb016a148441e881302de18e205dc33b0a2d02d605a87bf1016171440940b5852e27d4080816f107a171441a400b818e14f409984fd004a002c14b89bc80171efc403800b10250096290802481570064179827b01560b6453d84bd0b5e06d2055c145006215d4055883d15061904527810f0f0502ae01882cb015605140638031090e10bc54180b50c8204cc527810f02061dca055c145090e0bcc2ba801904f614f43f58c05042a03d410c406f80320bcc0cc82a7182a2bc415b863f153201bc2d78923015500660a288d10aea006405d89cd0a82232a05dc0c7026613f403487bd004e03e44bf80258a46231200cc8d100320a9c05d8025096e009a080c0270f7e05bc3e04025801a0e0c0998487051a04043ba876b0f261504589864b0b2200943c74101801a0e0c099842f05aa121c08081038f6a14842664101826614c43b840ff886a002205dc019016b0c0c468842f051a0bdc10380c5004e2aa431e86410bae293c05a81fb0642051c11c82bf094a07c40f285190f0502d608787b0811b061429a802f01c1006600c8ad9056e134404e82f7056a0a1408880bb05b62a7c0bc88d10062023407f8103016a049c22882ef029e16d452c85d50c9e0a5c5bd812b01f20f9c35240ff8222031c3f58813029e0a5c52c864f1626232c0998069020225da046c03100322b6415b84d1013a0bdc15a8285022202ec54f81790a422a0c31b863d14be175c0a787c10f7e2c8c07c87728063234401340198396041c17b88d115b20ad416d8283050a0664109808d01fe00c40828139021a00640ae410d852a0682082c103021a12dc08940ff8706037c5b380dc811b234417b8ad9056a0a0c10982d903320d6c16d82c109fe13ec07f8121011a04140de408d89fe2b6415a82db05b20bdc07f8487050a044429d808c82430bdc1418199024205543f784e71025048624382f7050606640aa881302421efa07fc2f715b20ad4141819905b20b6c0d180fe837b07040de81c913f9068e46882f715b20ad4141821305b2066416d84fb06a20d6c0d181d1038328740e089f283a30a84006410785ee291207fc103020e138407f41cb841e2bda0e3c0f9004d0716442822b109503060d380c0837714bc01941af8f1a1eac1cd8772835b06bc46d8961035a256a0d7c1bb11b206bc46b41bb838e06ea0dcc72f078106ce4f288f30b8e27520d2c4130bb100ce16e803280ef01a403b419d833a1c2c236419f9632225a0cec46d12260ca4511416388662fbc588415582aa014c44380e505ae2c820aac0e500a60a8c44340e5804e014c44380e50aea22cc25b800c80a7014c45980e502aa114c006829f05d2124434885dd115a295c20181630fb6067458d840b1272195c2938026833b0254072405382aa00340728b19115a0f840294155915e1b3c006409181220ba400680e50d9e22bc34a84031159024607280910fb6121c4268c530a1a2264006840113c102460aa809102c70034367849113be22ba048c0e505d200342298091115d05564568281001900e62e2803880ab055402a8bd90f61015616381550896058c01381a50a82052c0cf829d033a01520d2c0fb0765067e163815502db2e642a085730f5505560aa816d0d9e1dca0b6c6cf07760034202803482ab002405b84db02d9045e16e8252811302240cf81170ece15d43aa86cf0e650226044873b168a1d8a0a5c2e904d5) (ReplayFast.packedGroup 6 0x1ed40408541139a3124191803908de1eac25e80a901ee27540448505016e1e3201cc1070f6a02043d580390ee6135420f80d682131eac08387b50a8227342b9812f0f1a03dc0058088820f00e45a28772807302042ba87bd0d0e00e42608026820b1dcc0b3808882070224288879a81b330740f284f305c2036408f4101894224ca07fc77d04661e6a068c9b901a2239a07ec7d104661efa07cca8d137a15444f140ad815a23a207bc0b90152273a066c8ef019a24c2056c9c5015a26fa079c88d0466201a078c145071503be307841f01bd00d607882ef01de2a8401a40f181e2009c00682ef08a2023c1c180f307d20532079c5b514be250c2ee845681e31e6c077c149001606ba01ac0090f3a2a0c60886370f2e295c01a84030f322c4c5df876d016e1e1a01ac00d00121e74339803500721db2074c45d11aa093a073c2a50311022e04589c481af02bc05489d08117270c04589be81ab183c4e84059889215040a5403d80b200f205dc37d007902e61bb803c816b0dbc01e40b387f200f2058c333007902be1f8803c815b0cbc01e409f865a00f2045c32b0079021e194803c810b0c9c01e406f864a00f2035c3370079015e19a803c80930cc401e4041899200f2019c38302c500160028c2a8057034c0154031815e27a2001c429000500be307831b003d00b602b803c8023054c3cd400980120044237802c8027017c02e8012805b00240088383001a154c01e401d88de0072010c9990079004609f800900220554024802d01ea008405b850d0ace09744e4806b04ae015408d858a80430024008813f009200bc07a802d02aa03fc170840508a6159c12e803100ba00841cb81e916da1832018c15504ba01ac045803d001a0d4403280bb12a2011c0228bed136e271407380b9010e04dc1088acf037100be008813f0092002402880ff15be11c42298575005e00c4006402d809204fc00480ff0aea00b423884530066003407880f90bc500ce00480ff005a11c42298adf0092004409f857500a200be2ab800d01e20fec4ca840901ad00b607f82e10ad6012409f80110012119c017802d021203a4079402f80de002417080ff08ce0124008813f0ad613ac2ba8085001a027c0198041005e30dc0bf409f8176071c1558982810b00f402f805d001a10141cb8021002603742898075038e0f4c073406f81fe0b842b584ef027e004406281ef0b8e122c1a88923034e07ac0ea80850019012609f8011001203fc170806f009215ac1a580ad06a211f405a805f00ba00841394049802204fc03785c701fe109c00680c503de14bc02483ad09160d4426581a703aa12d4042c1c7015626044c38c471309012609f806f002214bc18380090266182c2e3800d00a203fc1708adf034a0ec42b380ef0aae07f402481e5077a14342c589c880df0024099801101fe0b8400681550aea02142b5809f007a183c056806f01fe0b842b580110066010401781ba806707e4019404181ba144c02040ad8012119c1d483ab03c20d3c03a80dc813f03fc0048011001a05542ba8085034a0eba042c009026610b402880ff0a3a14bc01381c701560b340428adf16fe16ac1ed85d7026a094406b82af071d02161d6803d0c1e039a037c1c701cd01260aa8027015610b406a8b7e806303c41fd85f48023004407f801f084e2d74008801d8c6a00f2008c0df002202cc07080d90041004609f800901fe0044201841f0122109c265847f003a01240b98455015a0544070834314f2008200ec0ff0122109c0048011099611fc09f8031003a1154056815701c20d0c15c80210756291a00ec03d001a100c00e40318012004401e813f001a100c058801d8a1a01bc01881ff022a162a008c13f01ee0074008808516d2030c025800d021200f44bd8031013e04a44764085810a038207cc0fb01e1004600b8011018503de00480ad01c2022c12d40f58aea0022079c01703c1007e00f803c81e3223436788c081af1f4408a889081770a8414f87fc817300340e38978816b0e541db40af886a2f4a054c3150079027e4748329137d02562a0876280b7016c01e4091833a00f2041c0d7007901ee200803d807a2214468802700f6020c5e580f90f41020e0408575114901ee0298083012202543ea87a100f6169c52f85a90102186c04b835510c9025604187a100f616a40488b190fa60d544314091810601ec2d4886906aa1f5a041c09101021e840418133114a2c6444e40838102169c52b889f177e020c243884a8107169c2ff8081113e3124088823d010610c444e40838102169c3d0889f0a82312408883f30bfe11241e5838d139a09fc13e801914ae2efc048845505ea135456f841d0106025420c833f153e13dc1ab815b1722309405a80ba812b0bd426a8075042e212a048c081018e2cc2041cb45080901ee2d88643010215d454188a480a715d4040403d8106014c03d82e9007a02443a18757089a090c2b7403d807a02460298a90807b024429e808300a601ec174808105fa1d0c3ab8739089a088c3a4842f017200f452f8a5702f62d945f5857108a602741b1811109fe087c20884c507c5024604a807b00a61d0c11180910e910256029823104562054048c2fb0102115403d82fd02ae1504091817a80a7014c4528091013e02544008099854a064204ac07b150d02466008083914a))) (q (q (ReplayFast.packedGroup 6 0xcc01b89cd012a00b401e85410ef100de01580670192185c09780ac806700ac03388e88057007406480ef005500be00e80df01ba011c5b3402b803a0d440084021803a004200fc28b0555003e01b802b003a007c010896701a600cc00780608043012400e8021008a03bc017818f013a00740248021097e0864104803f01b6021c619810110a6147c42e4045803a0124022831f0041018620d81548093008c024802b005e063c04e84b9096a08644af865510a1012600e802b1455011604e8060805f027400e802f008a01ac040804900de28242e38a0281030074502406b940a02c44814045803a018402284c50041011600e861d0089018600e80de805f00bc2628a06805f0074010802f140d01160228586806f007401b8060807f007405b80d901dd00be25d8022805323a44e2806b1385006625c8022801f00640848029001e01f40084029801e01f40408019801e006403e89c0801f003c029857d004600a4017831f003d00be1c38029001e014c2be80b5078d00a600780530afa008c0108029001e014c2be8023007d003e0078023022612e4030400f805e092c041800f0032047400f84d3021904760078386805f020c0078387005d020e007803f870e0082007c03f0212003c18f8054801f042401f808304da003a08dc45d1599043e03e810f0a8202bc521410f821e23a2089c109070d02d6006807b0169043e03580b4821b0404006807b1482152c51f4109807e008a083c0d9018e0f7a017c0db005d01fe03f8824817302e40444105810a2a2a081c0d9004600041d240ff872603fa080ca311472012451b406180c2270a040c03f078d015e02b808080ab015404040ff8c3e0202052c0a5010100ce0198080812f025c04040f98a66020207bc1b1010103d60ad808081e3312404040e389aa020206dc13301010366229808081af119c04040c988060202063c431010102ee22a8080816f11c404040a788d6020204fc4690101021e21a8080810b10cc0404061938201bc4df403f93ae00242be403789720f1a01ac3f3132900c60258ac280330064044400186a20004382400f957e036c2bc8009001d008e1a880010995006605d81548003008c00084a1093a127c00c89a3006e07542628035142a091c0138031121629542bc40378002006424e8a2f0942000400c89a30046127c23a849303b60c7c01f80c50b5e00dc103830f031500de0d381f3006e16fc287806113fe065450b4061834e07cc01b85bf0b82143c04380c5141e282c5068247095e25740138125188900fe0d38493093e000401180190942268c0f980370b86174c2d78183046900de0b88c431429006600c8089003b0074014c0f5018e15da00ec0610706003403d81b680330064062838b003a07544d6401d935a131400e4019831e00644a880230942076c062830f018a008c24e838b093e00a42dd857904ca0acc544402985e60c142dd8a888033082404e8023018a0e2c24f846f01f2273400c831318060d4a011c023160a00a406480290046074c250849d08ee271c4cf89ad03e6167432289c880530764474402380520764486849d094202140538a25034e27dc01181590b7e143c01b85bb144d00a624f849d0942021405381d90926069c04f88f9123224540f980b7007e17241eb802902e22b2c46f403f807e065425882070a16245a05bc49f010a02042378465013e0764488891908f211d42a685491235027e04f8085016b06dc04040a783a6280c0ec8903013e01f4503408b807e07da043c195143d021600089c080fb11bc078402b80f6000a000c07d0002076402c400180fa00040ea8058800300ac0aa80bb0942127403e80b5000206a4250849d010a0d2408081f3105d02164fc893b03e220ba000c9c7135a02240ed80d3034e26fc4cf8951096608242e58001090901f623a802b02aa02ec044836d078d01664748087137d00ae01580890172127425089c700b220bc0f9899e80b300ac044849d06da02e41ab8079093e2a1445f8aeb0b62190c5418027054a0602015c49d06da0d5c2508475187601641e3899f137e07cc043882f11d20d7c015895080b312744e34057870601f202ac01108de022a01cc9c111d2015c4e24035946228a404389188037013406140119382271404289be8007000c01c879b002202dc2bc878d001209d2008c0390f36000c00682c700361ed42e68b1d00b2009c324828d053a08ec3be819b0022040c06c89430f79006e04480350f56113401c879b00060204091801b0bba295c58d81750a7a1e341e487b117ea2de401382110f05006e01c879b0112006c60b8233051a009c3be84dd020500d63d5844d000600e43cd85a70b52295c2ef8b1b163a05d400d82330a7a1ed43c6828d0efa048c5994003806a1e0c3d5877300aa0eec22780390f361a1c04081af01ae17742ef8a5f14ae16a45f58b6516360444053853d0792000c3d840d780721e6c1168c17099d00d601a877300721e6c0048089035e3084119877c806b1dcc02a80390f3606bc01a808904621e0c61080fe806b1ef404080350f0600e43cd8081012e1ec4608802701c608b43be40558f561ed405480390f3602bc06b8055080a04144e8841f12a9035e3da80390f361dcc00685cd035e15e401380e3073a1df411687828073020401c846f01ae04243b940d7820e) (ReplayFast.packedGroup 6 0x2402980f1001609140208007005e002407882a70082003c17a8c15007e0ad402a800103aa0a0a003c4fd038e001a005c02f00120bd452a8026801300240058013002200745e885b10c862dac014883c8027002c004819f11190046008829f0026007c00b40138022002c004801300ba2f441fd80fb0b6200f43218b6b1025004e0058009050202644624011801600c400485a307b616a42f08bb909222232005c00d0012006401087d1111a10a407d80230b4616a400589371772055401382ad150a147429485f70022010c00987fc8047008400c8009111a03ec1fd8429007a1ff4011864b0b56050449b8079004e03ac4458175108d008e00680210012223407d83fb007a1ff400c87d1085217e401181170086004e0bb82e105f208ec091826300262e9404940238bf20024010888d0216009a010c021003e0a7c24885e107b6005a010c01900120a0414f82e109220ba42ee803b14ae055454284f30a52004440381770936214c0ba88b48033002400c8281003b00a441840198012223403280fb028216ac1ed80170012223407d83fb00ca05042d583db007a1ff42d385ff14ae0a34055823b0032010c11e8bbf022224fc4234019801a1f4433481990099005e03d801880130024163801d0192005a00ec0e50085002603d802d00120074445807d008602a403180210c1e273a010c063005a23b200ec07b005a0024021802d00f6222c05480d50086222c054891d0bde1592006c003001a0074031807b005a006a00ec003001a00840a4806300f6015c4aa807d12a5006e476807d11dd002606380c9001223ba006c00d00cd0066016813c801b014c006882f0052222a006c019001a006c17e82e7058e0a7c01d869505fe229c02d85dc8037006c029888a8037006400680451116006c17981e517f2306c2d3840f126e21c200dc8bf02aa0144428401980d2006400d80470192000c44582e70d2a22d200dc01900d20eec01b888b058e2e640b68c210f110066034801911160b9c00d8055008e021400e85ef0c1e043a00dc88b002e22d434a800280330d440008019004612ec00d807b015e02cc02380f70f4d006e4e689d11362069c2a0801a80d3014c033c003117e2f6458c8047012e22d2005c6db00150016002811a809f0014027406580fe002a01fc005007d018e00280b880c30334005405f81a2002a02ec0f30015016e00280a4805b00b40054057800a13b2028c1ab00150136098800a8013001400483de809700241da4049800a02f2023c00500e5010e002817a808300142c4403d9706002a01dc70f001500e60028b90806b033c005403380122f0a017c00500cd00a6118800a80430284005401d801202da00bc005009e00f2007c0c901fd002600280d900e60014044809f01ae003c001811501761f7406c8541139a12f4001800f02220fcc4ec89e100120d844e8816912a9003e00280d9017600740a181cd000a005c06c80bb0286003c18b8020803b035c01a8002802f001400b801c804303a404d401d800a002c06c817b0a8202ec4e684bd0fa203f40b28c1f09f1005e06c817b17b2000a009c2df01ce2e12007c00517e2010a005c005011100261ae8997077e2782003c02512fd0016030800f014e00140108029003a03bc1e8841d0012004c03a8006801300740078021078e11fc077831d014e00a400b8397005e00242bc808f01e2002c02b402f801e018400e802101de0f1c00b847507a2001402e84c5063a2b1402f802f03ba063433f80ed04c226dc0308021001e0a244e6854f139500be00282a5001e007401080ef019201b2010c02f0042008c25d85bb000a069c00e80c501c226b40eb8039032e267c49589c903e200ca01cc021005e0074070848b136e00140eb80510002273401184bb135a16ec26381a7018a26840d9892d03e2064c019c20b077100be0108023000a007402484bb135a034c4a8803b0b76096424584a90006069c06289b7053e08da003c07101b900161a88003001e00e4053801d006600dc015802900aa00bc02383d118a2034c0328abf083a1314003847508fe197c567835709be0104029800500c5010602a8abf005e003c00e8033006e00ac02080c3009a01da020c00f168a00da002c05301e2001427b4039803a00e2014c0d7001d006e0cb85e90115004658180030022006c02d804100f6247a00dc01100362c0c03e80908023069c1a881a70052006c008403185aa0b1c44b4029803a019a00fc1c70005006e2628019034e006c62883d88037006426281a700d600a4097831d0062006c03380c1003e01bc17c80bf035a028c020805b0e0623f200dc3d1063a069c06c84c50b360aac5a28105005e09b4025801a80630064035802907a20c740d380d901e200c400e83c7005e0c64082800b018500c6014831d01e2006403584c5010a069c03383d3006206b4381808101460104034408185e60202014c1a7001e019c0144081898a0d1c10c82150b5e0e62014c019005101be17b801e80d7069c01b80030c1e131403d88ce80d3016c47e405980a6016200ac069002a120c4bf4063804e204c046880680c30074024c049003200e202cc025037d013e0648106807b0e4c081803c809301644e04045885e10b4455403f80ce011c304804f00c500f60648028806f00ac2024033863a0042015c02b0192)) (q (ReplayFast.packedGroup 3 0x1c02980e300160054009812d00fa00d407c8039002200340ed81990091004e00a8009000e014c00584fd168a0bc401980f100020a9c13c80130002061c5878475157602b200ac009000e0bc4078811901c60b641828271057e032c024804a8027016400a400d85420032008c4fd004a26f2006c4fd0029001e00687df01f60014000802d11b90016016807b000e0004002801a801f01ec01688ee8017234400440078012001c03d800101ea0182003c00901ea000403e8034800b003403187dc80030004003804f000a00bc00482a7007e2bc401781d500a9001e01780090ab2003400087df001a000458c87ea8003) (ReplayFast.packedGroup 1 0x3001223440028001000e0024153802b001d00160028001025a01f4013829900bd001e00480050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17221 : (runProg 6 (evenMask 217) (s17221,get4 s17221 0) p17221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h34 h56 h60 h63 h64 h76 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6309 u16 16) u34 34) u80 80) u98 98)
  have u77 := (R (R (R (R Z6310 u16 16) u34 34) u80 80) u98 98)
  have u125 := (R (R (R (R Z6312 u16 16) u34 34) u80 80) u98 98)
  have u24 := (R (R (R (R (R Z7424 u16 16) u34 34) u80 80) u88 88) u98 98)
  have u128 := (R (R (R (R (R Z7452 u16 16) u34 34) u64 64) u80 80) u98 98)
  have good : Claims4 f s17221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5378 u56 56) u100 100) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1145 u88 88),Z7582,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u60 Z2262 60),Z3718⟩,⟨⟨(R u14 Z262 14),(R (R Z5709 u100 100) u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u91 Z1407 91),(R u113 Z2512 113),(R Z4099 u76 76)⟩,⟨⟨(R u14 Z478 14),Z6807,(R u14 Z478 14),(R u14 Z478 14)⟩,(R u128 Z1639 128),(R u63 Z2801 63),(R Z4568 u100 100)⟩,⟨⟨Z927,Z7216,Z927,Z927⟩,Z2048,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5439 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1202 24),(R (R Z7734 u34 34) u98 98),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u45 Z2331 45),Z3813⟩,⟨⟨Z309,(R Z5777 u100 100),Z309,Z309⟩,(R u60 Z1433 60),(R u113 Z2552 113),Z4226⟩,⟨⟨Z556,Z6867,Z556,Z556⟩,(R Z1815 u100 100),(R u60 Z2959 60),Z4686⟩,⟨⟨(R u91 Z979 91),(R (R Z7402 u16 16) u80 80),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2158 u34 34),Z3427,(R (R (R (R Z5017 u56 56) u76 76) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5517 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z7801,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u45 Z2384 45),Z3878⟩,⟨⟨(R Z351 u103 103),(R (R Z5839 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1500,(R u113 Z2614 113),Z4345⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z7017,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,(R u109 Z1906 109),(R u63 (R u60 Z3005 60) 63),Z4802⟩,⟨⟨(R u24 Z1002 24),(R (R (R (R Z7445 u16 16) u34 34) u80 80) u98 98),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2199,Z3489,(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5604 u56 56) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1353,(R (R Z2459 u16 16) u64 64),(R Z4020 u103 103)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z6764 u16 16) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u93 Z1535 93),Z2742,Z4450⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7101,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1987,(R (R Z3181 u61 61) u64 64),(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R Z1041 u88 88),(R (R Z7470 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2238,Z3616,Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5401,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1154 24),(R (R Z7591 u34 34) u98 98),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),Z3733⟩,⟨⟨Z283,(R Z5726 u103 103),Z283,Z283⟩,(R u91 Z1411 91),(R u113 Z2516 113),(R (R (R Z4106 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z6815,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R u49 (R u1 Z1675 1) 49),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z4576 u56 56) u100 100) u120 120)⟩,⟨⟨Z932,Z7245,Z932,Z932⟩,(R (R Z2080 u103 103) u120 120),Z3323,(R (R Z4971 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5475,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1207 24),(R (R Z7738 u34 34) u98 98),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u45 (R u14 Z2336 14) 45),Z3830⟩,⟨⟨Z320,(R (R (R Z5792 u56 56) u103 103) u120 120),Z320,Z320⟩,Z1450,Z2575,Z4254⟩,⟨⟨Z567,(R (R Z6935 u16 16) u80 80),Z567,Z567⟩,Z1825,Z2979,(R (R Z4715 u56 56) u120 120)⟩,⟨⟨(R u24 Z990 24),(R (R Z7407 u16 16) u80 80),(R u24 Z990 24),(R u24 Z990 24)⟩,Z2166,Z3452,(R (R Z5030 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5546 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,Z7843,Z1323,Z1323⟩,(R u63 (R u45 Z2394 45) 63),Z3882⟩,⟨⟨(R u24 Z359 24),Z5855,(R u24 Z359 24),(R u24 Z359 24)⟩,(R u29 Z1504 29),(R u60 Z2648 60),Z4364⟩,⟨⟨Z724,Z7028,Z724,Z724⟩,Z1940,(R (R Z3046 u124 124) u127 127),(R Z4816 u100 100)⟩,⟨⟨(R u24 Z1007 24),(R (R (R (R Z7449 u16 16) u34 34) u80 80) u98 98),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2211,Z3500,Z5241⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5615 u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1357,(R u128 Z2469 128),(R Z4054 u76 76)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z6783 u16 16) u34 34) u80 80) u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u63 (R u29 Z1557 29) 63),(R Z2757 u56 56),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7133 u34 34) u98 98),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2001,(R u128 Z3198 128),(R Z4923 u76 76)⟩,⟨⟨(R u93 Z1077 93),Z7490,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2246,Z3649,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1192,Z7612,Z1192,Z1192⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3758⟩,⟨⟨Z292,(R (R Z5739 u56 56) u120 120),Z292,Z292⟩,Z1425,(R u113 Z2521 113),(R Z4116 u76 76)⟩,⟨⟨Z512,(R (R Z6841 u34 34) u98 98),Z512,Z512⟩,(R u113 (R u65 Z1704 65) 113),(R u49 Z2895 49),(R Z4622 u103 103)⟩,⟨⟨Z946,(R (R Z7298 u16 16) u80 80),Z946,Z946⟩,Z2107,Z3333,(R Z4982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5490 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1215 24),(R (R Z7745 u34 34) u98 98),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u109 Z2356 109),Z3861⟩,⟨⟨Z331,(R (R Z5807 u56 56) u120 120),Z331,Z331⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u49 Z2588 49),(R Z4276 u100 100)⟩,⟨⟨Z581,(R (R Z6939 u16 16) u80 80),Z581,Z581⟩,Z1835,(R Z2993 u124 124),(R (R Z4743 u76 76) u103 103)⟩,⟨⟨(R u24 Z994 24),(R (R Z7416 u16 16) u80 80),(R u24 Z994 24),(R u24 Z994 24)⟩,(R Z2184 u98 98),Z3458,(R (R (R Z5038 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5562 u56 56) u103 103) u120 120),Z141,Z141⟩,Z1330,(R u63 (R u45 Z2398 45) 63),Z3886⟩,⟨⟨(R u24 Z372 24),Z6726,(R u24 Z372 24),(R u24 Z372 24)⟩,(R u29 (R u14 Z1508 14) 29),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z767,(R (R (R (R Z7072 u16 16) u34 34) u80 80) u98 98),Z767,Z767⟩,Z1966,(R u60 Z3062 60),Z4827⟩,⟨⟨Z1023,(R (R Z7454 u16 16) u80 80),Z1023,Z1023⟩,Z2217,Z3546,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5630 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u91 Z1389 91),(R Z2483 u80 80),(R Z4072 u76 76)⟩,⟨⟨(R u14 Z460 14),(R (R Z6787 u16 16) u80 80),(R u14 Z460 14),(R u14 Z460 14)⟩,(R u93 (R u91 Z1580 91) 93),Z2779,(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z905,Z7163,Z905,Z905⟩,Z2032,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4931 u76 76)⟩,⟨⟨(R u24 Z1107 24),Z7516,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u60 Z2250 60),Z3703,(R (R Z5336 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5425,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1197 u88 88),Z7714,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2319 109),Z3764⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5757 u56 56) u100 100) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u60 Z1429 60),(R u49 Z2529 49),Z4210⟩,⟨⟨(R u91 Z550 91),(R (R Z6845 u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1811,(R u113 Z2927 113),(R (R Z4658 u56 56) u120 120)⟩,⟨⟨(R u91 Z967 91),(R (R Z7305 u16 16) u80 80),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2136,Z3341,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5499 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,(R (R Z7756 u34 34) u98 98),Z1254,Z1254⟩,(R u109 Z2361 109),Z3874⟩,⟨⟨Z343,(R (R (R Z5824 u56 56) u103 103) u120 120),Z343,Z343⟩,(R u93 Z1489 93),(R u113 Z2604 113),Z4318⟩,⟨⟨Z589,(R (R Z6994 u34 34) u98 98),Z589,Z589⟩,Z1871,Z2997,(R Z4774 u100 100)⟩,⟨⟨Z998,(R (R Z7436 u16 16) u80 80),Z998,Z998⟩,(R Z2188 u98 98),Z3464,(R (R (R Z5047 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z160,Z5575,Z160,Z160⟩,Z1344,Z2435,Z3986⟩,⟨⟨Z392,Z6735,Z392,Z392⟩,(R u93 Z1528 93),(R u113 Z2708 113),(R Z4432 u100 100)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z7082,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R Z1975 u98 98),(R (R u60 Z3075 60) u64 64),(R Z4863 u100 100)⟩,⟨⟨Z1035,(R (R Z7461 u16 16) u80 80),Z1035,Z1035⟩,Z2231,Z3589,Z5280⟩⟩,⟨⟨⟨Z247,Z5641,Z247,Z247⟩,(R u91 Z1394 91),(R u113 Z2508 113),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u14 Z471 14),(R (R Z6796 u34 34) u98 98),(R u14 Z471 14),(R u14 Z471 14)⟩,(R u93 (R u91 Z1591 91) 93),(R Z2783 u120 120),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z921,(R (R (R (R Z7192 u16 16) u34 34) u80 80) u98 98),Z921,Z921⟩,Z2039,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R Z4946 u76 76)⟩,⟨⟨Z1140,(R (R Z7526 u34 34) u98 98),Z1140,Z1140⟩,(R u60 Z2256 60),Z3710,(R (R Z5348 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R (R Z7588 u34 34) u98 98),Z1146,Z1146⟩,Z2269,Z3719⟩,⟨⟨(R u14 Z267 14),(R Z5711 u100 100),(R u14 Z267 14),(R u14 Z267 14)⟩,(R u91 Z1408 91),(R u113 Z2513 113),(R Z4102 u76 76)⟩,⟨⟨Z483,(R (R Z6808 u34 34) u98 98),Z483,Z483⟩,(R u128 Z1645 128),(R u63 Z2804 63),(R Z4572 u100 100)⟩,⟨⟨Z928,(R (R Z7238 u34 34) u98 98),Z928,Z928⟩,Z2071,Z3319,(R (R (R Z4962 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5454 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1203 24),(R (R Z7735 u34 34) u98 98),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2332 45),Z3818⟩,⟨⟨Z310,(R Z5781 u100 100),Z310,Z310⟩,(R u91 Z1440 91),(R u113 Z2553 113),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R u91 Z557 91),(R (R Z6886 u16 16) u80 80),(R u91 Z557 91),(R u91 Z557 91)⟩,(R Z1817 u103 103),(R u60 Z2962 60),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨(R u91 Z980 91),(R (R Z7403 u16 16) u80 80),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2159,Z3433,(R (R (R Z5025 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5532 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z7821,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3879⟩,⟨⟨(R Z352 u103 103),(R (R Z5843 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u29 Z1501 29),(R u113 Z2615 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z7019,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,(R Z1920 u103 103),(R u63 Z3016 63),(R Z4803 u100 100)⟩,⟨⟨Z1003,(R (R (R (R Z7446 u16 16) u34 34) u80 80) u98 98),Z1003,Z1003⟩,Z2204,Z3491,Z5229⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5610 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1354,(R (R Z2460 u16 16) u64 64),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R u1 Z408 1),(R (R Z6779 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1553,Z2751,Z4452⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7124,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1993,(R (R Z3182 u61 61) u64 64),(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7471 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2241,Z3618,(R (R Z5299 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5404 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1155 24),Z7597,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u45 Z2297 45),Z3735⟩,⟨⟨Z285,(R (R (R Z5728 u56 56) u103 103) u120 120),Z285,Z285⟩,(R u91 Z1412 91),(R u113 Z2517 113),(R (R (R Z4107 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z6833,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2835 u120 120) u127 127),(R (R Z4608 u56 56) u120 120)⟩,⟨⟨Z933,(R (R Z7248 u34 34) u98 98),Z933,Z933⟩,(R (R (R Z2081 u100 100) u103 103) u120 120),Z3325,(R Z4973 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5477 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1209 24),(R (R Z7741 u34 34) u98 98),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2337 45),Z3854⟩,⟨⟨Z323,(R Z5794 u103 103),Z323,Z323⟩,(R (R Z1465 u76 76) u124 124),(R u49 Z2579 49),Z4258⟩,⟨⟨Z568,(R (R (R (R Z6936 u16 16) u34 34) u80 80) u98 98),Z568,Z568⟩,Z1826,Z2989,(R (R Z4716 u56 56) u120 120)⟩,⟨⟨Z991,(R (R Z7408 u16 16) u80 80),Z991,Z991⟩,Z2175,Z3454,(R (R (R (R Z5032 u56 56) u76 76) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5547 u56 56) u100 100) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1327,(R u45 Z2395 45),Z3883⟩,⟨⟨(R u24 Z363 24),(R (R Z5858 u56 56) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,(R u29 Z1505 29),(R (R (R Z2675 u100 100) u120 120) u124 124),Z4378⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z7031,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z1946 u34 34),(R u60 Z3054 60),Z4819⟩,⟨⟨(R u24 Z1008 24),(R (R (R (R Z7450 u16 16) u34 34) u80 80) u98 98),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2212,Z3501,Z5242⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5617 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1358,(R u128 Z2473 128),(R Z4062 u76 76)⟩,⟨⟨(R u65 Z447 65),(R (R Z6784 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1567 29),Z2769,Z4462⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7138,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2003,(R Z3209 u125 125),(R Z4924 u76 76)⟩,⟨⟨(R u93 Z1082 93),Z7494,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2247,Z3668,(R (R Z5308 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5413 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z7614,Z1193,Z1193⟩,(R u109 Z2314 109),Z3759⟩,⟨⟨(R Z294 u78 78),Z5741,(R Z294 u78 78),(R Z294 u78 78)⟩,(R u60 Z1426 60),Z2522,Z4190⟩,⟨⟨Z513,(R (R Z6842 u34 34) u98 98),Z513,Z513⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2901 49),(R Z4627 u103 103)⟩,⟨⟨(R Z958 u27 27),(R (R Z7299 u16 16) u80 80),(R Z958 u27 27),(R Z958 u27 27)⟩,(R u109 Z2110 109),Z3335,(R Z4985 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1218 24),(R (R Z7748 u34 34) u98 98),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u109 Z2357 109),Z3866⟩,⟨⟨Z332,(R (R Z5812 u56 56) u120 120),Z332,Z332⟩,(R u93 Z1484 93),(R u49 Z2591 49),Z4290⟩,⟨⟨Z585,(R (R Z6949 u34 34) u98 98),Z585,Z585⟩,Z1836,(R Z2994 u124 124),(R (R (R Z4747 u56 56) u76 76) u120 120)⟩,⟨⟨(R u24 Z995 24),(R (R Z7417 u16 16) u80 80),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2185,Z3460,(R Z5042 u76 76)⟩⟩,⟨⟨⟨Z149,(R (R Z5568 u56 56) u120 120),Z149,Z149⟩,Z1333,(R u109 Z2409 109),Z3923⟩,⟨⟨Z380,Z6728,Z380,Z380⟩,(R u29 Z1509 29),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z7074 u16 16) u80 80),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z1971 u98 98),(R u60 Z3067 60),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z1024,(R (R Z7455 u16 16) u80 80),Z1024,Z1024⟩,Z2220,Z3547,(R Z5270 u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5634 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u91 Z1390 91),(R u49 Z2505 49),(R Z4077 u76 76)⟩,⟨⟨(R u14 Z465 14),(R (R Z6789 u16 16) u80 80),(R u14 Z465 14),(R u14 Z465 14)⟩,(R u93 Z1581 93),Z2780,(R (R Z4539 u56 56) u120 120)⟩,⟨⟨Z906,Z7164,Z906,Z906⟩,Z2034,(R u63 (R Z3237 u61 61) 63),(R (R (R Z4933 u56 56) u76 76) u120 120)⟩,⟨⟨(R u24 Z1108 24),Z7517,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u60 Z2252 60),Z3704,Z5341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5427 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1198 u88 88),Z7715,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2322 109),Z3769⟩,⟨⟨(R Z299 u78 78),(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1430,(R u49 Z2531 49),(R Z4215 u100 100)⟩,⟨⟨Z551,(R (R Z6846 u34 34) u98 98),Z551,Z551⟩,(R (R Z1812 u100 100) u103 103),(R u113 Z2928 113),(R (R Z4659 u56 56) u120 120)⟩,⟨⟨(R u91 Z970 91),(R (R Z7398 u16 16) u80 80),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2146,Z3385,(R (R (R Z5008 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5501,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z7760 u34 34) u98 98),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R u109 Z2363 109),Z3875⟩,⟨⟨(R Z348 u103 103),(R Z5826 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1490 93),(R u113 Z2605 113),Z4320⟩,⟨⟨(R Z590 u16 16),(R (R Z6996 u34 34) u98 98),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u45 Z1873 45),(R Z2998 u124 124),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z999,(R (R Z7437 u16 16) u80 80),Z999,Z999⟩,Z2189,Z3465,(R Z5049 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z5577 u56 56) u120 120),Z161,Z161⟩,Z1345,(R Z2456 u64 64),Z3996⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6742,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1530 93),(R u113 Z2713 113),Z4436⟩,⟨⟨Z830,Z7089,Z830,Z830⟩,(R Z1976 u98 98),(R (R u60 Z3077 60) u64 64),(R (R (R Z4864 u56 56) u100 100) u120 120)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7462 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2235,Z3613,(R (R Z5281 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z5643 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,(R u91 Z1395 91),(R u113 Z2509 113),(R Z4088 u76 76)⟩,⟨⟨(R u14 Z472 14),Z6799,(R u14 Z472 14),(R u14 Z472 14)⟩,(R u93 Z1593 93),(R Z2784 u120 120),(R Z4563 u100 100)⟩,⟨⟨Z922,(R (R Z7195 u16 16) u80 80),Z922,Z922⟩,Z2041,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z4947 u76 76)⟩,⟨⟨(R Z1142 u88 88),Z7546,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u60 Z2258 60),Z3713,Z5350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5386 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R (R Z7589 u34 34) u98 98),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R (R Z2292 u76 76) u100 100) u124 124),Z3722⟩,⟨⟨Z276,(R (R (R Z5713 u56 56) u100 100) u120 120),Z276,Z276⟩,(R u91 Z1409 91),(R u113 Z2514 113),(R Z4104 u76 76)⟩,⟨⟨Z505,Z6811,Z505,Z505⟩,(R (R Z1653 u80 80) u88 88),(R u63 Z2807 63),(R (R (R Z4574 u56 56) u100 100) u120 120)⟩,⟨⟨Z930,Z7239,Z930,Z930⟩,(R (R (R Z2077 u100 100) u103 103) u120 120),Z3320,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5460 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1204 24),(R (R Z7736 u34 34) u98 98),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u45 (R u14 Z2333 14) 45),Z3823⟩,⟨⟨Z315,(R (R (R Z5784 u56 56) u100 100) u120 120),Z315,Z315⟩,(R u91 Z1441 91),(R u113 Z2555 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u91 Z558 91),Z6890,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1823,Z2965,(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z985,(R (R Z7405 u16 16) u80 80),Z985,Z985⟩,(R Z2160 u34 34),Z3434,(R Z5027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z7827,Z1307,Z1307⟩,(R u45 Z2386 45),Z3880⟩,⟨⟨Z353,(R (R Z5848 u56 56) u120 120),Z353,Z353⟩,(R u29 Z1502 29),(R u113 Z2617 113),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z7022,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z1924,(R u91 Z3041 91),(R (R Z4809 u56 56) u120 120)⟩,⟨⟨Z1004,(R (R (R (R Z7447 u16 16) u34 34) u80 80) u98 98),Z1004,Z1004⟩,Z2205,Z3495,Z5230⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5611 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1355,(R (R Z2461 u16 16) u64 64),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R u1 Z415 1),(R (R Z6780 u16 16) u80 80),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u29 Z1555 29),Z2752,(R (R Z4453 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7125,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1996,(R Z3183 u61 61),(R (R Z4894 u56 56) u120 120)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7475 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2242,Z3619,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5406,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1158 24),Z7608,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u45 Z2298 45),Z3737⟩,⟨⟨Z286,(R (R Z5734 u56 56) u120 120),Z286,Z286⟩,Z1413,(R u113 Z2518 113),(R (R (R Z4108 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z510 u78 78),(R (R Z6839 u34 34) u98 98),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u49 (R u1 Z1679 1) 49),(R (R (R Z2837 u103 103) u120 120) u127 127),Z4614⟩,⟨⟨Z934,(R (R Z7249 u34 34) u98 98),Z934,Z934⟩,Z2083,Z3327,(R (R (R Z4975 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5482 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1212 24),(R (R Z7742 u34 34) u98 98),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u45 (R u14 Z2338 14) 45),Z3858⟩,⟨⟨Z328,(R (R Z5798 u56 56) u120 120),Z328,Z328⟩,(R u29 Z1468 29),(R u49 Z2586 49),Z4262⟩,⟨⟨Z579,(R (R Z6937 u16 16) u80 80),Z579,Z579⟩,Z1827,Z2990,(R Z4734 u76 76)⟩,⟨⟨Z992,(R (R (R (R Z7413 u16 16) u34 34) u80 80) u98 98),Z992,Z992⟩,Z2178,Z3455,(R (R Z5034 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5555 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1328,(R u63 (R u45 Z2396 45) 63),Z3884⟩,⟨⟨(R u24 Z365 24),(R (R Z5864 u56 56) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,(R u29 (R u14 Z1506 14) 29),(R (R Z2676 u120 120) u124 124),(R Z4384 u100 100)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7068 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1948,(R u60 Z3055 60),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨Z1009,(R (R (R (R Z7451 u16 16) u34 34) u80 80) u98 98),Z1009,Z1009⟩,Z2214,Z3505,(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5621 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1359,(R u128 Z2475 128),(R Z4064 u76 76)⟩,⟨⟨(R Z455 u77 77),(R (R Z6785 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u63 (R u29 Z1568 29) 63),Z2770,Z4530⟩,⟨⟨Z883,Z7148,Z883,Z883⟩,Z2030,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4926 u76 76)⟩,⟨⟨(R u93 Z1083 93),Z7495,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u60 Z2248 60),Z3675,Z5322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5421 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1195 u88 88),(R (R Z7689 u34 34) u98 98),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2315 109),Z3762⟩,⟨⟨(R Z295 u78 78),(R (R Z5743 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1427,(R u49 Z2526 49),Z4200⟩,⟨⟨Z519,(R (R Z6843 u34 34) u98 98),Z519,Z519⟩,Z1770,(R u49 Z2907 49),(R (R (R Z4635 u56 56) u103 103) u120 120)⟩,⟨⟨Z959,(R (R Z7300 u16 16) u80 80),Z959,Z959⟩,(R u109 Z2116 109),Z3337,(R (R (R Z4987 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5495 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z7749 u34 34) u98 98),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u109 Z2358 109),Z3868⟩,⟨⟨Z334,(R (R (R Z5819 u56 56) u103 103) u120 120),Z334,Z334⟩,(R u93 Z1485 93),(R u113 Z2602 113),(R (R Z4298 u56 56) u120 120)⟩,⟨⟨(R Z586 u16 16),Z6956,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1837,(R Z2995 u124 124),(R Z4749 u76 76)⟩,⟨⟨(R u24 Z996 24),(R (R Z7419 u16 16) u80 80),(R u24 Z996 24),(R u24 Z996 24)⟩,(R Z2186 u98 98),Z3462,(R (R (R Z5043 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z158,Z5572,Z158,Z158⟩,Z1335,(R u109 Z2412 109),(R Z3934 u100 100)⟩,⟨⟨Z383,(R (R Z6733 u16 16) u80 80),Z383,Z383⟩,(R u29 (R u14 Z1510 14) 29),(R u49 Z2682 49),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7075 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1972 u98 98),(R u60 Z3068 60),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨Z1025,(R (R Z7457 u16 16) u80 80),Z1025,Z1025⟩,Z2223,Z3564,(R (R (R Z5273 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5638,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u91 Z1391 91),(R u113 Z2506 113),(R Z4078 u76 76)⟩,⟨⟨(R u14 Z466 14),Z6793,(R u14 Z466 14),(R u14 Z466 14)⟩,(R u93 Z1582 93),(R Z2781 u120 120),(R Z4555 u100 100)⟩,⟨⟨Z907,(R (R Z7188 u16 16) u80 80),Z907,Z907⟩,Z2035,(R u128 Z3306 128),(R Z4939 u76 76)⟩,⟨⟨(R u24 Z1111 24),Z7519,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u60 Z2254 60),Z3706,Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5429,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z7718,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3771⟩,⟨⟨Z300,(R (R (R Z5770 u56 56) u100 100) u120 120),Z300,Z300⟩,(R u60 Z1431 60),(R u113 Z2549 113),(R Z4216 u100 100)⟩,⟨⟨(R u91 Z554 91),Z6849,(R u91 Z554 91),(R u91 Z554 91)⟩,(R (R Z1813 u100 100) u103 103),Z2946,Z4666⟩,⟨⟨(R u91 Z971 91),(R (R Z7400 u16 16) u80 80),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2152,Z3417,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5504 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),Z7778,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2382,Z3876⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1493 93),(R u113 Z2612 113),Z4326⟩,⟨⟨(R Z591 u16 16),Z7006,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1894,Z2999,(R (R Z4795 u56 56) u120 120)⟩,⟨⟨(R u24 Z1000 24),(R (R Z7441 u16 16) u80 80),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2197,Z3467,(R (R (R Z5052 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z173,(R (R Z5582 u56 56) u120 120),Z173,Z173⟩,Z1346,(R Z2457 u16 16),Z4006⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z6749 u16 16) u80 80),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u93 Z1531 93),(R u113 Z2719 113),Z4442⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7099,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1983,(R (R u60 Z3078 60) u64 64),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7464 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2236,Z3614,(R (R (R Z5288 u56 56) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u14 Z256 14),Z5645,(R u14 Z256 14),(R u14 Z256 14)⟩,(R u91 Z1396 91),(R u113 Z2510 113),(R Z4094 u76 76)⟩,⟨⟨Z475,Z6800,Z475,Z475⟩,Z1606,(R Z2786 u120 120),(R Z4564 u100 100)⟩,⟨⟨Z923,(R (R Z7197 u16 16) u80 80),Z923,Z923⟩,Z2043,(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R (R Z4948 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z1143 u88 88),Z7552,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u60 Z2259 60),Z3715,(R (R Z5369 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5399 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R Z7590 u34 34) u98 98),Z1148,Z1148⟩,(R (R (R Z2293 u76 76) u100 100) u124 124),Z3724⟩,⟨⟨Z277,(R (R Z5721 u56 56) u120 120),Z277,Z277⟩,(R u91 Z1410 91),(R u113 Z2515 113),(R (R (R Z4105 u56 56) u76 76) u120 120)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6812,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1659,(R Z2810 u56 56),(R (R (R Z4575 u56 56) u100 100) u120 120)⟩,⟨⟨Z931,Z7244,Z931,Z931⟩,(R (R (R Z2079 u100 100) u103 103) u120 120),Z3321,(R Z4968 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5469 u56 56) u100 100) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1206 24),(R (R Z7737 u34 34) u98 98),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u45 Z2335 45),Z3824⟩,⟨⟨Z318,(R Z5789 u103 103),Z318,Z318⟩,(R u91 Z1444 91),(R u113 Z2557 113),Z4246⟩,⟨⟨(R Z560 u76 76),Z6912,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1824,Z2978,(R (R Z4714 u56 56) u120 120)⟩,⟨⟨Z989,(R (R Z7406 u16 16) u80 80),Z989,Z989⟩,(R Z2162 u34 34),Z3451,(R (R Z5029 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5538 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1322,Z7834,Z1322,Z1322⟩,(R u45 Z2393 45),Z3881⟩,⟨⟨(R u24 Z356 24),(R (R Z5853 u56 56) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,(R u29 (R u14 Z1503 14) 29),Z2628,Z4362⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z7024,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,Z1934,(R u91 Z3045 91),Z4815⟩,⟨⟨Z1005,(R (R (R (R Z7448 u16 16) u34 34) u80 80) u98 98),Z1005,Z1005⟩,Z2210,Z3498,(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z5613 u56 56) u100 100) u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1356,(R u128 Z2467 128),Z4042⟩,⟨⟨(R u65 Z434 65),(R (R Z6782 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1556 29),Z2754,(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7130 u34 34) u98 98),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1998,(R u128 Z3195 128),(R (R Z4899 u56 56) u120 120)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u60 Z2245 60),Z3620,(R (R Z5303 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5408 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z7609,Z1187,Z1187⟩,(R u45 Z2299 45),Z3756⟩,⟨⟨Z289,Z5738,Z289,Z289⟩,Z1424,(R u113 Z2519 113),(R Z4114 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z6840 u34 34) u98 98),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z2838 u103 103) u120 120) u127 127),Z4616⟩,⟨⟨Z936,(R (R Z7251 u34 34) u98 98),Z936,Z936⟩,(R u45 Z2084 45),Z3331,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1213 24),(R (R Z7743 u34 34) u98 98),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u45 (R u14 Z2339 14) 45),Z3860⟩,⟨⟨Z329,(R (R Z5803 u56 56) u120 120),Z329,Z329⟩,(R u29 Z1473 29),(R u49 Z2587 49),Z4270⟩,⟨⟨Z580,(R (R Z6938 u16 16) u80 80),Z580,Z580⟩,Z1828,Z2991,(R Z4737 u76 76)⟩,⟨⟨Z993,(R (R Z7415 u16 16) u80 80),Z993,Z993⟩,(R Z2183 u98 98),Z3456,(R Z5036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5560 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1329,(R u45 Z2397 45),Z3885⟩,⟨⟨(R u24 Z369 24),(R (R Z6716 u16 16) u80 80),(R u24 Z369 24),(R u24 Z369 24)⟩,(R u29 Z1507 29),(R (R Z2678 u100 100) u124 124),(R Z4392 u103 103)⟩,⟨⟨(R Z750 u13 13),(R (R Z7069 u16 16) u80 80),(R Z750 u13 13),(R Z750 u13 13)⟩,Z1960,(R u60 Z3056 60),Z4824⟩,⟨⟨Z1018,(R (R Z7453 u16 16) u80 80),Z1018,Z1018⟩,Z2215,Z3545,Z5262⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u91 Z1388 91),(R u128 Z2478 128),(R Z4070 u76 76)⟩,⟨⟨Z459,(R (R Z6786 u16 16) u80 80),Z459,Z459⟩,(R u63 (R u29 Z1569 29) 63),Z2778,Z4534⟩,⟨⟨Z894,Z7154,Z894,Z894⟩,Z2031,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4929 u76 76) u103 103)⟩,⟨⟨Z1095,Z7498,Z1095,Z1095⟩,Z2249,Z3684,(R (R Z5323 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1196 u88 88),Z7697,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2318 109),Z3763⟩,⟨⟨(R Z297 u78 78),(R (R Z5748 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u60 Z1428 60),(R u49 Z2527 49),Z4202⟩,⟨⟨(R Z536 u27 27),(R (R Z6844 u34 34) u98 98),(R Z536 u27 27),(R Z536 u27 27)⟩,Z1791,(R u113 Z2921 113),(R (R (R Z4636 u56 56) u103 103) u120 120)⟩,⟨⟨(R Z960 u27 27),(R (R Z7303 u16 16) u80 80),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u109 Z2122 109),Z3339,(R Z5005 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5497,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u24 Z1226 24) u56 56),(R (R Z7751 u34 34) u98 98),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,(R u109 Z2360 109),Z3873⟩,⟨⟨Z340,(R Z5823 u103 103),Z340,Z340⟩,(R u93 Z1486 93),(R u113 Z2603 113),Z4306⟩,⟨⟨(R Z588 u16 16),Z6987,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1838,(R Z2996 u124 124),Z4773⟩,⟨⟨Z997,(R (R (R (R Z7434 u16 16) u34 34) u80 80) u98 98),Z997,Z997⟩,(R Z2187 u98 98),Z3463,(R Z5045 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z5573 u56 56) u120 120),Z159,Z159⟩,Z1342,(R u109 Z2421 109),Z3984⟩,⟨⟨Z386,Z6734,Z386,Z386⟩,(R u93 Z1527 93),(R u49 Z2693 49),Z4426⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7078 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z1973 u98 98),(R u60 Z3072 60),(R (R Z4860 u100 100) u103 103)⟩,⟨⟨Z1031,(R (R Z7459 u16 16) u80 80),Z1031,Z1031⟩,Z2224,Z3566,(R Z5275 u100 100)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z5639 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u91 Z1393 91),(R u113 Z2507 113),(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R u14 Z470 14),Z6795,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u93 (R u91 Z1590 91) 93),(R Z2782 u120 120),(R Z4556 u100 100)⟩,⟨⟨Z920,(R (R Z7191 u16 16) u80 80),Z920,Z920⟩,Z2037,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R Z4941 u76 76)⟩,⟨⟨Z1127,(R (R Z7522 u34 34) u98 98),Z1127,Z1127⟩,Z2255,Z3707,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5437,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1200,(R (R Z7733 u34 34) u98 98),Z1200,Z1200⟩,(R u45 Z2330 45),Z3773⟩,⟨⟨Z308,(R (R (R Z5775 u56 56) u100 100) u120 120),Z308,Z308⟩,(R u60 Z1432 60),(R u113 Z2550 113),(R Z4224 u103 103)⟩,⟨⟨(R u91 Z555 91),Z6863,(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1814 u100 100) u103 103),(R u60 Z2958 60),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨Z972,(R (R (R (R Z7401 u16 16) u34 34) u80 80) u98 98),Z972,Z972⟩,(R Z2157 u34 34),Z3424,(R (R Z5015 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5515,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z7797,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2383 45),Z3877⟩,⟨⟨(R Z350 u103 103),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2613 113),(R Z4332 u100 100)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z7016,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,(R u109 Z1905 109),(R u63 (R u60 Z3000 60) 63),Z4799⟩,⟨⟨(R u24 Z1001 24),(R (R (R (R Z7444 u16 16) u34 34) u80 80) u98 98),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2198,Z3488,(R (R Z5204 u56 56) u120 120)⟩⟩,⟨⟨⟨Z179,(R Z5598 u100 100),Z179,Z179⟩,Z1348,(R (R Z2458 u16 16) u64 64),(R Z4012 u100 100)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z6754 u34 34) u98 98),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u93 Z1533 93),Z2734,Z4446⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7100,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1984,Z3158,(R (R (R Z4879 u56 56) u103 103) u120 120)⟩,⟨⟨(R Z1040 u88 88),(R (R Z7468 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2237,Z3615,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R (R Z5648 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u91 Z1406 91),(R u113 Z2511 113),(R Z4096 u76 76)⟩,⟨⟨(R u14 Z476 14),Z6803,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R Z1629 u16 16) u64 64),Z2787,(R Z4567 u100 100)⟩,⟨⟨Z926,(R (R Z7199 u16 16) u80 80),Z926,Z926⟩,Z2045,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R Z4950 u76 76)⟩,⟨⟨(R Z1144 u88 88),Z7580,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u60 Z2261 60),Z3716,(R Z5377 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17221 ok17221)
