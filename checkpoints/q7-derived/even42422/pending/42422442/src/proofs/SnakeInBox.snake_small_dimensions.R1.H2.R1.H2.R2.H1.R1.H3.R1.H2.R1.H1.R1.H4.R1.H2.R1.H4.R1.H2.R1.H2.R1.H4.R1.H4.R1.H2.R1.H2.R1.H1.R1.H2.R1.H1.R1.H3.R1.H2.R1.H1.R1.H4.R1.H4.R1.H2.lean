import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s24879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954858789117739038) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 972868789379727398) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756131049668) (lf 134153572876356) (lf 129756131049668) (lf 129756131049668)) (lf 3195173)) (node (node (lf 9740061023700435124228) (lf 7896071249239915102252) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 855780147877691534) (lf 1108013062084804712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827019) (lf 9076843020541638803512) (lf 1827019) (lf 1827019)) (lf 810737553325326360)) (node (node (lf 9346855575561) (lf 16913104974) (lf 9346855575561) (lf 9346855575561)) (node (lf 12013854871) (lf 7231790286609372577804) (lf 12013854871) (lf 12013854871)) (lf 16040911047) (lf 16913170595)) (node (node (lf 84122774184073) (lf 1130534357884059662) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 8781478922788425629716) (lf 516143) (lf 516143)) (lf 1135041812513849524) (lf 123159530569744))) (node (node (node (lf 1597587) (lf 963857187447881758) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 1130531062167699512) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430134419) (lf 2097232) (lf 14430134419) (lf 14430134419)) (lf 3195205)) (node (node (lf 10268844169) (lf 1008905284254859310) (lf 10268844169) (lf 10268844169)) (node (lf 368681) (lf 78074452492296) (lf 368681) (lf 368681)) (node (lf 17181712606) (lf 1098997064119550032) (lf 17181712606) (lf 17181712606)) (lf 864783498371137576)) (node (node (lf 9731932296) (lf 1130512367248523272) (lf 9731932296) (lf 9731932296)) (node (lf 4362543145) (lf 9002839847275296391180) (lf 4362543145) (lf 4362543145)) (lf 9224444023324234301610) (lf 6198817656675055681552)) (node (node (lf 157234323775502) (lf 747682760361295894) (lf 157234323775502) (lf 157234323775502)) (node (lf 140750441922744) (lf 7305658333195195957270) (lf 140750441922744) (lf 140750441922744)) (lf 7852466233) (lf 918826693161189400))) (node (node (node (lf 10000375941) (lf 954862088323760168) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 1098986071620747332) (lf 11745468587) (lf 11745468587)) (node (lf 65426915254343) (lf 134156391448686) (lf 65426915254343) (lf 65426915254343)) (lf 3375481)) (node (node (lf 95117487743115) (lf 1008923975952810030) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864357) (lf 91268592222216) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990819) (lf 9076897090125446414440) (lf 1990819) (lf 1990819)) (lf 123158389948460)) (node (node (lf 810731505810817156) (lf 10403020812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548467) (lf 130851414065166) (lf 1548467) (lf 1548467)) (lf 909359) (lf 7895963147455695224848)) (node (node (lf 88255274378863047984037892) (lf 16845946950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 108862657576996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 25636552766) (lf 954858788715085848))) (node (node (node (lf 4765048839) (lf 138549740027944) (lf 4765048839) (lf 4765048839)) (node (lf 130303739076749) (lf 138004279394384) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076770979996205891734) (lf 972868784883367974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 756694357259911184)) (node (node (lf 43433863667727) (lf 116561924325440) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 8781397851398063046664) (lf 134702322458773) (lf 134702322458773)) (lf 16443547845) (lf 107215269249088)) (node (node (lf 14429708439) (lf 1098963530625744908) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 91269397528596) (lf 4362575917) (lf 4362575917)) (lf 860241) (lf 1008901983706660880)) (node (node (lf 10846892702916925472774) (lf 882795697320525860) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14564237449) (lf 134151559610406) (lf 14564237449) (lf 14564237449)) (lf 3293449) (lf 963886878691082264)))) (node (node (node (node (lf 1138821) (lf 7896017198347805163550) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 1071947981182058534) (lf 31338833174537) (lf 31338833174537)) (node (lf 129756131000460) (lf 118760544075846) (lf 129756131000460) (lf 129756131000460)) (lf 3162407)) (node (node (lf 84122371432583) (lf 963882481986748460) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664227982) (lf 1130534364192292972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2056403) (lf 9076689904751377694788) (lf 2056403) (lf 2056403)) (lf 138549405089816)) (node (node (lf 44531361898505) (lf 117661971955790) (lf 44531361898505) (lf 44531361898505)) (node (lf 855785096216887446) (lf 91268860657676) (lf 855785096216887446) (lf 855785096216887446)) (lf 15503777959) (lf 5829855753602429288464)) (node (node (lf 119309428007049) (lf 747682760227078164) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 1107966880113098772) (lf 12953575583) (lf 12953575583)) (lf 974935) (lf 138553498664976))) (node (node (node (lf 1409359877) (lf 6420241649148895789096) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 1130538758749208632) (lf 101716168335497) (lf 101716168335497)) (node (lf 134704470319301) (lf 134154915053656) (lf 134704470319301) (lf 134704470319301)) (lf 3162439)) (node (node (lf 1138699) (lf 954868685796278318) (lf 1138699) (lf 1138699)) (node (lf 4362412049) (lf 6789068426640514777096) (lf 4362412049) (lf 4362412049)) (node (lf 1925349) (lf 1099005860212703312) (lf 1925349) (lf 1925349)) (lf 963877533915988008)) (node (node (lf 14161191059) (lf 1044920334828765192) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 140746884251660) (lf 12416622761) (lf 12416622761)) (lf 130307900154029) (lf 7084261372214724771856)) (node (node (lf 999886538786652302) (lf 85222218137622) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 9076680872263355498518) (lf 1614019) (lf 1614019)) (lf 1693418338057388088) (lf 1008898685708599320))) (node (node (node (lf 13221666949) (lf 918839888374661160) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 140750642962500) (lf 15772016811) (lf 15772016811)) (node (lf 119311441748119) (lf 17181868148) (lf 119311441748119) (lf 119311441748119)) (lf 3187075)) (node (node (lf 112709673787525) (lf 954868686198931508) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740197) (lf 118756383326216) (lf 101716973740197) (lf 101716973740197)) (lf 7315693637) (lf 112161864310830)) (node (node (lf 954862087049461892) (lf 1130494775330652172) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 747675608838094862) (lf 1564851) (lf 1564851)) (lf 16040935598) (lf 7084324422609508073488)) (node (node (lf 95119098552453) (lf 15570526312) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504384708614) (lf 129753378816036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17249042656) (lf 7084360455804573614104))) (node (node (node (lf 13355786375) (lf 1135024765116530728) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 138005084799056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973401625) (lf 1153052357631524902) (lf 5973401625) (lf 5973401625)) (lf 878297594512916496)) (node (node (lf 87420906365063) (lf 963875879145553984) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 8560117987306438590472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7047274567) (lf 13691543630)) (node (node (lf 13745439023113) (lf 698139315632504846) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 118757188632596) (lf 12953559221) (lf 12953559221)) (lf 16577880275) (lf 954862086713147408)) (node (node (lf 10847144907794593103878) (lf 1044925283906158628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760544960648) (lf 12348686392) (lf 118760544960648) (lf 118760544960648)) (lf 3162383) (lf 7084306415907579953182)))) (node (node (node (node (lf 1138823) (lf 864777995108745246) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 140754334040102) (lf 2751766537) (lf 2751766537)) (node (lf 61028197523471) (lf 135253218738246) (lf 61028197523471) (lf 61028197523471)) (lf 3244337)) (node (node (lf 11342520455) (lf 123156845674540) (lf 11342520455) (lf 11342520455)) (node (lf 385069) (lf 1108016360619688046) (lf 385069) (lf 385069)) (node (lf 1126021966727823514) (lf 1153049061109858372) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 810737553727979550)) (node (node (lf 5435957261) (lf 698134917183275016) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974287171734) (lf 118756651761676) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 15638241449) (lf 6641512492847125954576)) (node (node (lf 972878684850667656) (lf 891797948303196180) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581121) (lf 108861718052886) (lf 1581121) (lf 1581121)) (lf 7986913385) (lf 918821195602968600))) (node (node (node (lf 4630618117) (lf 1008900885805629480) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160357) (lf 107762542051396) (lf 128105521160357) (lf 128105521160357)) (node (lf 134704738771093) (lf 130857453863016) (lf 134704738771093) (lf 134704738771093)) (lf 3342663)) (node (node (lf 13624254603) (lf 116561924177966) (lf 13624254603) (lf 13624254603)) (node (lf 11215908652483279650832) (lf 9076464691784659927048) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1925351) (lf 9003056061838852423768) (lf 1925351) (lf 1925351)) (lf 878297596391964716)) (node (node (lf 1220629) (lf 1130534357481406472) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 675618014800035854) (lf 12416524441) (lf 12416524441)) (lf 139104127393965) (lf 7895918111459421437968)) (node (node (lf 319523) (lf 11007123492) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1107967979624726550) (lf 1613893) (lf 1613893)) (lf 141304224719085) (lf 918828892184477720))) (node (node (node (lf 1543577607) (lf 1008911880922071080) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 1044943975603830854) (lf 7315234853) (lf 7315234853)) (node (lf 135804116164807) (lf 1153012775078117412) (lf 135804116164807) (lf 135804116164807)) (lf 3383707)) (node (node (lf 918813498284261508) (lf 123157382545460) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322573477) (lf 135249057988616) (lf 134702322573477) (lf 134702322573477)) (lf 6778560549) (lf 123158389964846)) (node (node (lf 10256777027746147745798) (lf 891797947766325260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466539) (lf 1071934784022380558) (lf 1466539) (lf 1466539)) (lf 7449976913) (lf 7895981161854204739600)) (node (node (lf 125906229502117) (lf 16846323828) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 17181212708) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17248813248) (lf 864774696573861912))) (node (node (node (lf 11208417415) (lf 918833291573231660) (lf 11208417415) (lf 11208417415)) (node (lf 3154436111) (lf 1130531064315183192) (lf 3154436111) (lf 3154436111)) (node (lf 15101272279) (lf 1098979471933440056) (lf 15101272279) (lf 15101272279)) (lf 107212048023568)) (node (node (lf 96217938911367) (lf 123159530963008) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416606359) (lf 882780299124572168) (lf 12416606359) (lf 12416606359)) (lf 7986798663) (lf 15034056899)) (node (node (lf 48929945346057) (lf 738675560569667598) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091061) (lf 135249863294996) (lf 16980091061) (lf 16980091061)) (lf 2007157) (lf 7896071233846752313360)) (node (node (lf 15503532199) (lf 1107975678689460260) (lf 15503532199) (lf 15503532199)) (node (lf 127557845942408) (lf 130854232637496) (lf 127557845942408) (lf 127557845942408)) (lf 3375389) (lf 1134999475677626398)))) (node (node (node (node (lf 1204363) (lf 1135012669817356318) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 138001057972280) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 15838576720) (lf 14430150867) (lf 14430150867)) (lf 3375425)) (node (node (lf 92919001325701) (lf 138553498894380) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362461201) (lf 140754334679156) (lf 4362461201) (lf 4362461201)) (node (lf 141302345490649) (lf 8560262136579375169606) (lf 141302345490649) (lf 141302345490649)) (lf 138551552622622)) (node (node (lf 79724123619464) (lf 747682759421771784) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 6789140486433576091660) (lf 4362543157) (lf 4362543157)) (lf 15906726059) (lf 954846693550129168)) (node (node (lf 1269899) (lf 1071941933398343700) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 129752439291926) (lf 106115624304824) (lf 106115624304824)) (lf 7986815033) (lf 6346436649659320827928))) (node (node (node (lf 9463472261) (lf 7895990182247599030312) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468516) (lf 1044942876092203076) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1098997070630109332) (lf 130857722298476) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3318163)) (node (node (lf 7453250302387237781643) (lf 123156979892270) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466515) (lf 7305586267904576503816) (lf 1466515) (lf 1466515)) (node (lf 1990891) (lf 9076897081329353392216) (lf 1990891) (lf 1990891)) (lf 112163273670700)) (node (node (lf 99516071190661) (lf 140754333794312) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288604825) (lf 108861181181966) (lf 106115288604825) (lf 106115288604825)) (lf 1135037413930401964) (lf 6420223621556246741008)) (node (node (lf 1466531) (lf 12349300792) (lf 1466531) (lf 1466531)) (node (lf 14295867589) (lf 8781713111068560949270) (lf 14295867589) (lf 14295867589)) (lf 1153060609606975676) (lf 1135001674298261528))) (node (node (node (lf 2617368583) (lf 123158993895464) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 1130538759688732742) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804116066455) (lf 8781695104366632828964) (lf 135804116066455) (lf 135804116066455)) (lf 3506559)) (node (node (lf 1171471) (lf 1008923976355463220) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1153011673687425032) (lf 134702591025317) (lf 134702591025317)) (lf 15638241445) (lf 963869287243235380)) (node (node (lf 14429659287) (lf 1130531059214909452) (lf 14429659287) (lf 14429659287)) (node (lf 2056363) (lf 6789077440436839301140) (lf 2056363) (lf 2056363)) (lf 909393) (lf 918829991159250960)) (node (node (lf 8412490009117514285188) (lf 2097403) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143175) (lf 11140726822) (lf 15638143175) (lf 15638143175)) (lf 3547567) (lf 123158993764376))) (node (node (node (lf 1122313) (lf 1135006073687015468) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 1130533264412213352) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564368537) (lf 9076770962947600744504) (lf 14564368537) (lf 14564368537)) (lf 138551552507920)) (node (node (lf 783713206245908618) (lf 138553499058240) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577454265) (lf 8781695088973470040072) (lf 16577454265) (lf 16577454265)) (lf 16577798375) (lf 117660831105102)) (node (node (lf 48932092846101) (lf 891797947900542990) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 8560036929110215540756) (lf 4362592303) (lf 4362592303)) (lf 139104664461493) (lf 123158993698832)) (node (node (lf 1384489) (lf 882796796832153638) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 13153992772) (lf 130305886871749) (lf 130305886871749)) (lf 3359007) (lf 1008900885134540830))))) (node (node (node (node (node (lf 90119) (lf 1008901984646184990) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1044926383417786406) (lf 3825541159) (lf 3825541159)) (node (lf 112713499443340) (lf 135253084520516) (lf 112713499443340) (lf 112713499443340)) (lf 3227941)) (node (node (lf 9740061028098481635332) (lf 1008911881190506540) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664260774) (lf 1130538761970434152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056415) (lf 8781713129760258621496) (lf 2056415) (lf 2056415)) (lf 864780748853870616)) (node (node (lf 1140973581) (lf 117661972922454) (lf 1140973581) (lf 1140973581)) (node (lf 16577355943) (lf 666609716033650700) (lf 16577355943) (lf 16577355943)) (lf 16040911015) (lf 138552827732054)) (node (node (lf 101715094462613) (lf 1130485979774369812) (lf 101715094462613) (lf 101715094462613)) (node (lf 516127) (lf 972858889278717972) (lf 516127) (lf 516127)) (lf 1103514964915290292) (lf 138552693358608))) (node (node (node (lf 7158066364012550996100) (lf 138552693473310) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 1071957876786708536) (lf 101716168335525) (lf 101716168335525)) (node (lf 16309182611) (lf 127557845188696) (lf 16309182611) (lf 16309182611)) (lf 3227973)) (node (node (lf 11342585993) (lf 1135006073821233198) (lf 11342585993) (lf 11342585993)) (node (lf 4362444817) (lf 5534689829625983565832) (lf 4362444817) (lf 4362444817)) (node (lf 17181712600) (lf 1108004263508508752) (lf 17181712600) (lf 17181712600)) (lf 112163273637928)) (node (node (lf 1543675923) (lf 85221278613512) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 972854491232206860) (lf 4362543129) (lf 4362543129)) (lf 1941613) (lf 6346391609265000529936)) (node (node (lf 1288063580368977934) (lf 882790749182656534) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 140750441906360) (lf 7969822184643240591382) (lf 140750441906360) (lf 140750441906360)) (lf 7047159865) (lf 756688305516773400))) (node (node (node (lf 11074117765) (lf 7896017203845363302440) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 1130537660042870852) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 135255903092846) (lf 48934106488855) (lf 48934106488855)) (lf 3408249)) (node (node (lf 112709673787531) (lf 1135024765519183918) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 101164197019656) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929278100447367282850) (lf 1153056760509939822) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 138550009159724)) (node (node (lf 954846693886673028) (lf 16845471756) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548459) (lf 135249460641806) (lf 1548459) (lf 1548459)) (lf 16040935654) (lf 1008898685171728400)) (node (node (lf 88255274414891845003001860) (lf 1269840) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 11006509092) (lf 1630279) (lf 1630279)) (lf 25636487230) (lf 7895990173451506008088))) (node (node (node (lf 9597689991) (lf 963886879764824104) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 130852286480464) (lf 130304812884109) (lf 130304812884109)) (node (lf 9076798002144061472918) (lf 1071947978161913894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 878294295977984016)) (node (node (lf 81605370723237347941498886) (lf 963882483328925760) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6936804533563976614036) (lf 1153012773199069192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16443547813) (lf 123158188548160)) (node (node (lf 14429642887) (lf 1130537656284774412) (lf 14429642887) (lf 14429642887)) (node (lf 532541) (lf 101165002326036) (lf 532541) (lf 532541)) (lf 16577896691) (lf 1135002773273034768)) (node (node (lf 10847144907794660253730) (lf 891802896575283236) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15637979273) (lf 135251071254566) (lf 15637979273) (lf 15637979273)) (lf 3326217) (lf 1135024764042788888)))) (node (node (node (node (lf 1204357) (lf 1008905283181117470) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 1130534359494672422) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028331806791) (lf 127556637229126) (lf 61028331806791) (lf 61028331806791)) (lf 3211559)) (node (node (lf 92918464454791) (lf 123158993928236) (lf 92918464454791) (lf 92918464454791)) (node (lf 8781505959233624260750) (lf 1130537662727225452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728667) (lf 972885277557784644) (lf 1728667) (lf 1728667)) (lf 756694358199435294)) (node (node (lf 5435957263) (lf 16913268814) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974287270054) (lf 101164465455116) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1908841) (lf 6198790635077291409424)) (node (node (lf 828746454143238280) (lf 828747553519894548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564847) (lf 140747421122580) (lf 1564847) (lf 1564847)) (lf 16577880279) (lf 6346391613663047041048))) (node (node (node (lf 2483101701) (lf 7084324435803647606824) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 140754334187576) (lf 128105521160359) (lf 128105521160359)) (node (lf 117112149942421) (lf 135254426697816) (lf 117112149942421) (lf 117112149942421)) (lf 3211591)) (node (node (lf 1006739467) (lf 7896071250339426730030) (lf 1006739467) (lf 1006739467)) (node (lf 532521) (lf 7305577260705321746440) (lf 532521) (lf 532521)) (node (lf 1990885) (lf 1071986461069115472) (lf 1990885) (lf 1990885)) (lf 123158389915688)) (node (node (lf 12013723795) (lf 1130531058946473992) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 8560262104693537964044) (lf 12416622745) (lf 12416622745)) (lf 139104127590605) (lf 918821195066097680)) (node (node (lf 999903581552459926) (lf 1044920335768289302) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 891795194960723990) (lf 1630403) (lf 1630403)) (lf 2072827) (lf 1134999475274973208))) (node (node (node (lf 13221798021) (lf 864783492666884136) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 108862053679174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415303) (lf 6789149506826970382372) (lf 135804250415303) (lf 135804250415303)) (lf 3219847)) (node (node (lf 112711552868493) (lf 7896071253637961613364) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740181) (lf 127552476479496) (lf 101716973740181) (lf 101716973740181)) (lf 7315693605) (lf 112163273687086)) (node (node (lf 954862087250813060) (lf 828747552983023628) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564843) (lf 1153012773601722382) (lf 1564843) (lf 1564843)) (lf 16040902830) (lf 918828891647606800)) (node (node (lf 99517145063557) (lf 16846225512) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 130852890460196) (lf 15503909063) (lf 15503909063)) (lf 17249042624) (lf 1008905282778464280))) (node (node (node (lf 10134610055) (lf 138553498861608) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674252) (lf 135250333057104) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709622509781) (lf 1044936275599687736) (lf 123709622509781) (lf 123709622509781)) (lf 864780748316999696)) (node (node (lf 96216999387271) (lf 123158187851840) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 8707691939896383438856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7047274535) (lf 13691805774)) (node (node (lf 31337759301653) (lf 698140415144149006) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 127553281785876) (lf 12953559213) (lf 12953559213)) (lf 16577880243) (lf 1008905282241593360)) (node (node (lf 11745435815) (lf 1130531060825522212) (lf 11745435815) (lf 11745435815)) (node (lf 127556637982856) (lf 118759604551736) (lf 127556637982856) (lf 127556637982856)) (lf 3244303) (lf 954855490582806558)))) (node (node (node (node (lf 1204359) (lf 954868684722536478) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 882806692436803640) (lf 7046766629) (lf 7046766629)) (node (lf 1504262754050629646) (lf 17181491270) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 3391797)) (node (node (lf 84122371432581) (lf 138550008463404) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362461225) (lf 1130538762373087342) (lf 4362461225) (lf 4362461225)) (node (lf 15101321431) (lf 972886377069412422) (lf 15101321431) (lf 15101321431)) (lf 107212987547678)) (node (node (lf 5435957257) (lf 10402988040) (lf 5435957257) (lf 5435957257)) (node (lf 1107989973884518550) (lf 129751768203276) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 128108541542568) (lf 7084234350616960499728)) (node (node (lf 972878684850651272) (lf 85222083919892) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047702584) (lf 10066984982) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986913369) (lf 711652309242986520))) (node (node (node (lf 2483200005) (lf 7084333443002902364200) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 138001863278660) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 134155988795496) (lf 134704470204565) (lf 134704470204565)) (lf 3457359)) (node (node (lf 11476787339) (lf 123158993944622) (lf 11476787339) (lf 11476787339)) (node (lf 1482931) (lf 82472499068936) (lf 1482931) (lf 1482931)) (node (lf 1990887) (lf 9076843038133824847960) (lf 1990887) (lf 1990887)) (lf 810742501865848876)) (node (node (lf 3556974613) (lf 1098963530357309448) (lf 3556974613) (lf 3556974613)) (node (lf 106115288703145) (lf 90169483231246) (lf 106115288703145) (lf 106115288703145)) (lf 1135037413930598604) (lf 1008893187613507600)) (node (node (lf 1351843) (lf 16845668388) (lf 1351843) (lf 1351843)) (node (lf 178125514752004) (lf 140747555340310) (lf 178125514752004) (lf 178125514752004)) (lf 141304224653501) (lf 774702704026288152))) (node (node (node (lf 2617319431) (lf 1135012670488444968) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 1130531063107223622) (lf 7315234829) (lf 7315234829)) (node (lf 118211661586583) (lf 8560118002699601379364) (lf 118211661586583) (lf 118211661586583)) (lf 3408255)) (node (node (lf 918828891648401546) (lf 138550545334324) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103916265447589) (lf 17180983304) (lf 103916265447589) (lf 103916265447589)) (lf 15906709733) (lf 138550143377454)) (node (node (lf 10268893331) (lf 85221547048972) (lf 10268893331) (lf 10268893331)) (node (lf 1466523) (lf 140747018469390) (lf 1466523) (lf 1466523)) (lf 909421) (lf 1008900884195016720)) (node (node (lf 125905692565637) (lf 16510050422) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253893) (lf 101166210285606) (lf 14564253893) (lf 14564253893)) (lf 3350935) (lf 954868684319883288))) (node (node (node (lf 13355901063) (lf 954862088592195628) (lf 13355901063) (lf 13355901063)) (node (lf 7449468967) (lf 1071975468972752984) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509721) (lf 8560262128882793775160) (lf 123709622509721) (lf 123709622509721)) (lf 963877532305375248)) (node (node (lf 6420178585566483398790) (lf 138552693751872) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577405107) (lf 972852292208951304) (lf 16577405107) (lf 16577405107)) (lf 7986798631) (lf 16913105059)) (node (node (lf 48932092846103) (lf 747682759824424974) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091053) (lf 17181081620) (lf 16980091053) (lf 16980091053)) (lf 139104664576213) (lf 1008911879311458320)) (node (node (lf 11745419399) (lf 140754334023716) (lf 11745419399) (lf 11745419399)) (node (lf 15772262603) (lf 134152767569976) (lf 15772262603) (lf 15772262603)) (lf 3391773) (lf 6641602572536254922782)))) (node (node (node (node (lf 1335435) (lf 112160789872670) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 972878684984377400) (lf 3825541129) (lf 3825541129)) (node (lf 16309199059) (lf 15972810832) (lf 16309199059) (lf 16309199059)) (lf 3408193)) (node (node (lf 10268778629) (lf 918833291707449390) (lf 10268778629) (lf 10268778629)) (node (lf 532527) (lf 76974940848136) (lf 532527) (lf 532527)) (node (lf 140752589668568) (lf 9076843028238220197958) (lf 140752589668568) (lf 140752589668568)) (lf 774711505823563816)) (node (node (lf 79724123619464) (lf 1130494775062216712) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638497305) (lf 7969822179145682452492) (lf 31339638497305) (lf 31339638497305)) (lf 16040943819) (lf 7895891089861657165840)) (node (node (lf 156134677839884) (lf 1130538756333289492) (lf 156134677839884) (lf 156134677839884)) (node (lf 1153027620231151800) (lf 130851950936086) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986683961) (lf 6420223625954293252120))) (node (node (node (lf 10000343173) (lf 1008901985317273640) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 1130531062973005892) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098995421161226388) (lf 134156257230956) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3514795)) (node (node (lf 1155085) (lf 138550142681134) (lf 1155085) (lf 1155085)) (node (lf 1990835) (lf 675614716265152520) (lf 1990835) (lf 1990835)) (node (lf 1925315) (lf 1153056759033544792) (lf 1925315) (lf 1925315)) (lf 963864889196724268)) (node (node (lf 117108257235077) (lf 698136016963354636) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845361676440) (lf 9530114062) (lf 864792845361676440) (lf 864792845361676440)) (lf 1135037413527748780) (lf 7084306408210998558736)) (node (node (lf 1351717) (lf 16845832248) (lf 1351717) (lf 1351717)) (node (lf 15369609413) (lf 91270471270436) (lf 15369609413) (lf 15369609413)) (lf 1153060609606910140) (lf 7084333434206809341976))) (node (node (node (lf 4764852231) (lf 138552156684328) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125901) (lf 118757658394704) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571270) (lf 8560118003799113007142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3539327)) (node (node (lf 25840603766799) (lf 1135024765921837108) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 7305658325498614562824) (lf 134702591025301) (lf 134702591025301)) (lf 16443613413) (lf 123158390014004)) (node (node (lf 10671546515) (lf 1062934733606715404) (lf 10671546515) (lf 10671546515)) (node (lf 2056347) (lf 675621313334919188) (lf 2056347) (lf 2056347)) (lf 7315726417) (lf 783705505234534416)) (node (node (lf 8412526037914533249156) (lf 747687708499165220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564253833) (lf 127554489745446) (lf 14564253833) (lf 14564253833)) (lf 3178761) (lf 138552156553240))) (node (node (node (lf 22541666230281) (lf 918839888643096620) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105872015) (lf 1071984265065775208) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101272217) (lf 8707908139066776682552) (lf 15101272217) (lf 15101272217)) (lf 878288798956634136)) (node (node (lf 783713206245908614) (lf 14228750414) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416508055) (lf 1153049057083326472) (lf 12416508055) (lf 12416508055)) (lf 15638257863) (lf 16912769102)) (node (node (lf 48932092846089) (lf 85221681266702) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592287) (lf 828743700665794580) (lf 4362592287) (lf 4362592287)) (lf 139104664330421) (lf 138552156487696)) (node (node (lf 2751782949) (lf 891803996086911014) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 127556503011396) (lf 112713566560397) (lf 112713566560397)) (lf 3440927) (lf 1135001674700914718))))) (node (node (node (node (node (lf 155655) (lf 810734799580200990) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 1130531060959739942) (lf 2751782921) (lf 2751782921)) (node (lf 129756131049612) (lf 17181474884) (lf 129756131049612) (lf 129756131049612)) (lf 3309861)) (node (node (lf 9740061028098951421958) (lf 112161729396780) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1071952929991475342) (lf 140754334580840) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1826971) (lf 9076897063737167347768) (lf 1826971) (lf 1826971)) (lf 107212584894488)) (node (node (lf 44531361898509) (lf 123159665279062) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577454247) (lf 82472767504396) (lf 16577454247) (lf 16577454247)) (lf 16577781959) (lf 138552827994198)) (node (node (lf 101715094462601) (lf 10403086356) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581247) (lf 1044916484390387732) (lf 1581247) (lf 1581247)) (lf 1135041811574325428) (lf 1008923973939544080))) (node (node (node (lf 1089541) (lf 1135024764445442078) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 1130534360702631992) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929188018558074372242) (lf 129756868477016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3293509)) (node (node (lf 11342651529) (lf 918839888777314350) (lf 11342651529) (lf 11342651529)) (node (lf 532525) (lf 81372987424776) (lf 532525) (lf 532525)) (node (lf 843877) (lf 1062977062656868432) (lf 843877) (lf 843877)) (lf 107213658636328)) (node (node (lf 10134659219) (lf 137997836746760) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 1062926485121794060) (lf 3825541145) (lf 3825541145)) (lf 139104127639757) (lf 6420178585559972954128)) (node (node (lf 105014031999119) (lf 1130511268676403222) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 7305793441184017317910) (lf 565315) (lf 565315)) (lf 1693418338862825528) (lf 954855490180153368))) (node (node (node (lf 13221601413) (lf 1008905283852206120) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1107993270875504708) (lf 15772000427) (lf 15772000427)) (node (lf 65426915254295) (lf 17181818990) (lf 65426915254295) (lf 65426915254295)) (lf 3424633)) (node (node (lf 112711552835723) (lf 138553498910766) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 108860778528776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7047258181) (lf 810743601377476654)) (node (node (lf 954862087250813074) (lf 738675560435449868) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548443) (lf 17181032462) (lf 1548443) (lf 1548443)) (lf 131407344877742) (lf 1134999474738102288)) (node (node (lf 88255274414894044026257412) (lf 2056272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664488512300269574) (lf 118758262374436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 210014640652350) (lf 1008901984243531800))) (node (node (node (lf 10134560903) (lf 138552693555240) (lf 10134560903) (lf 10134560903)) (node (lf 846771849111306380) (lf 138004682096720) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076798001593970114710) (lf 1107976775717748774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 774708755769425936)) (node (node (lf 87420906365067) (lf 123158994092096) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 828737103596027912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15369543845) (lf 123158390112320)) (node (node (lf 7895918115861830975622) (lf 1107970729880502284) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 108861583835156) (lf 4094074925) (lf 4094074925)) (lf 16443662547) (lf 7084360451406527102992)) (node (node (lf 88859811084653856798556166) (lf 1130512369127571492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143113) (lf 17181229094) (lf 15638143113) (lf 15638143113)) (lf 3195149) (lf 138553498730520)))) (node (node (node (node (lf 1335429) (lf 1135006072747491358) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 1107976778201088038) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523106831) (lf 129755660517446) (lf 44535523106831) (lf 44535523106831)) (lf 3309863)) (node (node (lf 9731907719) (lf 138552156717100) (lf 9731907719) (lf 9731907719)) (node (lf 4362461229) (lf 1099009161364930670) (lf 4362461229) (lf 4362461229)) (node (lf 2056395) (lf 1098986069003206724) (lf 2056395) (lf 2056395)) (lf 878294296917508126)) (node (node (lf 1140957193) (lf 138552828133462) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974287270038) (lf 107761535320076) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 860201) (lf 6346364587667236257808)) (node (node (lf 972861642219094152) (lf 882790749048438804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564831) (lf 1153056754470141972) (lf 1564831) (lf 1564831)) (lf 16577781975) (lf 6420178589958019465240))) (node (node (node (lf 4630585349) (lf 918828893258219560) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 891820488761327684) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704738771141) (lf 17181638744) (lf 134704738771141) (lf 134704738771141)) (lf 3227975)) (node (node (lf 9597722763) (lf 1008911881324724270) (lf 9597722763) (lf 9597722763)) (node (lf 335889) (lf 666607517010395144) (lf 335889) (lf 335889)) (node (lf 1876163) (lf 1108016358136594512) (lf 1876163) (lf 1876163)) (lf 138549740724264)) (node (node (lf 14161207443) (lf 1130533257969762312) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 9002983962463372509196) (lf 12953526441) (lf 12953526441)) (lf 139104127590573) (lf 711647911196475408)) (node (node (lf 999903581552459918) (lf 1130531059885998102) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 8560181045397803286550) (lf 1663171) (lf 1663171)) (lf 2056435) (lf 6420241640352802766872))) (node (node (node (lf 1105927) (lf 954868685393625128) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 138001997496390) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 8560036937906308562980) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 112711552835717) (lf 1008911881727377460) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 129751499767816) (lf 134702591025331) (lf 134702591025331)) (lf 7852564549) (lf 95668451000366)) (node (node (lf 1237015) (lf 882790748511567884) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 891790796914212878) (lf 1564827) (lf 1564827)) (lf 131407344877742) (lf 774698305979777040)) (node (node (lf 125906229469349) (lf 15838961772) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430036103) (lf 134151425392676) (lf 14430036103) (lf 14430036103)) (lf 141304157438144) (lf 1135006072344838168))) (node (node (node (lf 11208351879) (lf 918829993038299180) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 138005219033168) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564384981) (lf 1062950674377605176) (lf 14564384981) (lf 14564384981)) (lf 878307490117713936)) (node (node (lf 96217938927759) (lf 138551350640704) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 8781478916191355863048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7449927751) (lf 14228750531)) (node (node (lf 48929945346069) (lf 10403037198) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980123837) (lf 129752305074196) (lf 16980123837) (lf 16980123837)) (lf 16309182643) (lf 918839886764048400)) (node (node (lf 96218610196615) (lf 1062939682415673380) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044953874094915720) (lf 127555697705016) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 3162391) (lf 7895963155152276619294)))) (node (node (node (node (lf 1335431) (lf 7896071241543333707806) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 891813891691561016) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465169) (lf 14496235600) (lf 5436465169) (lf 5436465169)) (lf 3424565)) (node (node (lf 92918464454789) (lf 1008923975818592300) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154452497) (lf 140753461534830) (lf 3154452497) (lf 3154452497)) (node (lf 15101321375) (lf 1071965570347958342) (lf 15101321375) (lf 15101321375)) (lf 123158389833758)) (node (node (lf 79724190736521) (lf 738675560167014408) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 134149814779916) (lf 1515577) (lf 1515577)) (lf 16040960235) (lf 918817896531165200)) (node (node (lf 1302683) (lf 1044920335634071572) (lf 1302683) (lf 1302683)) (node (lf 141300197744825) (lf 118757322850326) (lf 141300197744825) (lf 141300197744825)) (lf 7986913337) (lf 7895918115857467949080))) (node (node (node (lf 4630683653) (lf 918829992769863720) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 972885282054144068) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098997070630109380) (lf 135255500439656) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3178833)) (node (node (lf 13624270987) (lf 116559910125614) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 6124994647185017716744) (lf 12148170899) (lf 12148170899)) (node (lf 1892547) (lf 8781713147352444665944) (lf 1892547) (lf 1892547)) (lf 864785697394393132)) (node (node (lf 99516071190675) (lf 1130538755527983112) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 91268994875406) (lf 106115288703129) (lf 106115288703129)) (lf 1135037413930598572) (lf 1134993977179881488)) (node (node (lf 1368227) (lf 11141341222) (lf 1368227) (lf 1368227)) (node (lf 1459221259480481796) (lf 8560262110191096102934) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 139104664527037) (lf 7895981166252251250712))) (node (node (node (lf 4764803079) (lf 116561924128808) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 1071965573368102982) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804653068487) (lf 8707691955289546227748) (lf 135804653068487) (lf 135804653068487)) (lf 3441023)) (node (node (lf 918828891447050372) (lf 963886880570130484) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447573) (lf 8707601867903835865096) (lf 103916265447573) (lf 103916265447573)) (lf 16443580645) (lf 864790095440904244)) (node (node (lf 10671562903) (lf 972862741059141644) (lf 10671562903) (lf 10671562903)) (node (lf 2056371) (lf 1153052356020912142) (lf 2056371) (lf 2056371)) (lf 7449944145) (lf 1135001673761390608)) (node (node (lf 6641602578041397330052) (lf 16846340214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15637995717) (lf 107763280150566) (lf 15637995717) (lf 15637995717)) (lf 3449251) (lf 7896071238244798824472))) (node (node (node (lf 13356032135) (lf 7896017206044386557996) (lf 13356032135) (lf 13356032135)) (node (lf 7449468943) (lf 1130538760896692312) (lf 7449468943) (lf 7449468943)) (node (lf 15101272277) (lf 8707836081472738623544) (lf 15101272277) (lf 15101272277)) (lf 123158389719056)) (node (node (lf 711647915559436422) (lf 1008923977160769600) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819308711) (lf 1071931485487497224) (lf 12819308711) (lf 12819308711)) (lf 6912794663) (lf 16913105091)) (node (node (lf 31337759285257) (lf 828747553117241358) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898681516) (lf 8560027921910960783380) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 139104664576181) (lf 112159850348560)) (node (node (lf 15503581351) (lf 828753601303609382) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 135252279214136) (lf 13758980235) (lf 13758980235)) (lf 3440925) (lf 918828892587130910)))) (node (node (node (node (lf 1597579) (lf 123158993813534) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 1130522266074546232) (lf 7046897705) (lf 7046897705)) (node (lf 14295916691) (lf 16375513168) (lf 14295916691) (lf 14295916691)) (lf 3522881)) (node (node (lf 11342520453) (lf 954862088726413358) (lf 11342520453) (lf 11342520453)) (node (lf 385041) (lf 630578719991365640) (lf 385041) (lf 385041)) (node (lf 15101313240) (lf 1044953867785797712) (lf 15101313240) (lf 15101313240)) (lf 878296496611885096)) (node (node (lf 9731948684) (lf 828747552714588168) (lf 9731948684) (lf 9731948684)) (node (lf 3825639465) (lf 8560117989505461846028) (lf 3825639465) (lf 3825639465)) (lf 16040943787) (lf 1008889889078575120)) (node (node (lf 1302559) (lf 10403102742) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 135249997512726) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7852597337) (lf 6641584554839210524696))) (node (node (node (lf 11074084997) (lf 7084360464600666636328) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 1130533261996294212) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1098997070629994644) (lf 135255768875116) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3482023)) (node (node (lf 3020038157) (lf 963886880167477294) (lf 3020038157) (lf 3020038157)) (node (lf 1482805) (lf 7969669054559328321544) (lf 1482805) (lf 1482805)) (node (lf 1925283) (lf 8781713156148537688168) (lf 1925283) (lf 1925283)) (lf 963877534184423468)) (node (node (lf 117110136316053) (lf 698139315498287116) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 127552879132686) (lf 516147) (lf 516147)) (lf 1957999) (lf 918826692624318480)) (node (node (lf 29140078370853) (lf 13154607172) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931077) (lf 101166076067876) (lf 13758931077) (lf 13758931077)) (lf 1139548161054703804) (lf 918829991696121880))) (node (node (node (lf 2617434119) (lf 963862685006020648) (lf 2617434119) (lf 2617434119)) (node (lf 103915460010125) (lf 138003205521488) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191327264458147414166) (lf 8781478932684030279718) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 878285499884830736)) (node (node (lf 43432789811215) (lf 138553498959924) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996881045) (lf 747672310303211528) (lf 103915996881045) (lf 103915996881045)) (lf 15906676933) (lf 138550546030644)) (node (node (lf 14429642899) (lf 1071941932861472780) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150015983770) (lf 7969669061156398088212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 893033) (lf 954858788178214928)) (node (node (lf 8412526040113556504708) (lf 1130494776941264932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637995657) (lf 129753513033766) (lf 15637995657) (lf 15637995657)) (lf 3211529) (lf 123155503497240))) (node (node (node (lf 79790579942186610048679940) (lf 864785691690139692) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384938639) (lf 1130534363923857512) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008925627905638552) (lf 8781695115361749106744) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 878294296514854936)) (node (node (lf 783713206178758790) (lf 117661435084878) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16577405095) (lf 78074720927756) (lf 16577405095) (lf 16577405095)) (lf 15638257831) (lf 16913031246)) (node (node (lf 10330573028832560988180) (lf 1044920335231418382) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532543) (lf 7969822183543728963604) (lf 532543) (lf 532543)) (lf 1135041812513980628) (lf 963849490866487312)) (node (node (lf 31338833174565) (lf 1130512369261789222) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 129755526299716) (lf 130305886871693) (lf 130305886871693)) (lf 3490079) (lf 7084333437505344225310))))) (node (node (node (node (node (lf 1106053) (lf 954862087652671518) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 1062940781927301158) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 13288210502) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3326245)) (node (node (lf 9740061028098951421956) (lf 116561924161580) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176664260750) (lf 1071986464089030764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728715) (lf 7969885260326791331908) (lf 1728715) (lf 1728715)) (lf 123158389784600)) (node (node (lf 1140973577) (lf 16913268940) (lf 1140973577) (lf 1140973577)) (node (lf 16577257623) (lf 90169349013516) (lf 16577257623) (lf 16577257623)) (lf 16577781927) (lf 16913268931)) (node (node (lf 101715094446217) (lf 738675560972320788) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 1098959680724140052) (lf 12953575599) (lf 12953575599)) (lf 2023543) (lf 1135024763505917968))) (node (node (node (lf 872488965) (lf 138553498779678) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 1130537659237564472) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311307530437) (lf 130856380121176) (lf 119311307530437) (lf 119311307530437)) (lf 3342661)) (node (node (lf 6198790635083801870468) (lf 864786791201767470) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 368657) (lf 6124985639985762959368) (lf 368657) (lf 368657)) (node (lf 1892581) (lf 1071984262045827152) (lf 1892581) (lf 1892581)) (lf 116561320149032)) (node (node (lf 12013707411) (lf 972862740790706184) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 1071933684510752780) (lf 12953526453) (lf 12953526453)) (lf 139104127639725) (lf 6641539514444890226704)) (node (node (lf 855771350710796430) (lf 891797948437413910) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 7969876227838769135638) (lf 581699) (lf 581699)) (lf 1693418338862694456) (lf 7895963151853741735960))) (node (node (node (lf 11074183301) (lf 1135006073418580008) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 1130538759554515012) (lf 11745452171) (lf 11745452171)) (node (lf 65426780905495) (lf 135256305746036) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 95117487743109) (lf 864790089736650804) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 9127460872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7047258149) (lf 864786796906020910)) (node (node (lf 7822230218758660702340) (lf 747682759690207244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056381) (lf 6125057700878335901710) (lf 2056381) (lf 2056381)) (lf 131407344877742) (lf 6641602564839673528336)) (node (node (lf 99517413531813) (lf 14496784472) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736546106338197510) (lf 127554355527716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141304224555201) (lf 1135002773809905688))) (node (node (node (lf 11208302727) (lf 1008923975550156840) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674276) (lf 134150821412944) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1777753) (lf 1153049059096592422) (lf 1777753) (lf 1777753)) (lf 783715955024183312)) (node (node (lf 96216999387275) (lf 116561118085184) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 7969822176946659196936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892455) (lf 138551351337024)) (node (node (lf 1253401) (lf 1130538755796418572) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 9932767252) (lf 499765) (lf 499765)) (lf 16443662515) (lf 918833289694183440)) (node (node (lf 10847144904496058220550) (lf 972867689868099620) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127557845958852) (lf 108863999754296) (lf 127557845958852) (lf 127557845958852)) (lf 3244301) (lf 6420223629252828135454)))) (node (node (node (node (lf 1597573) (lf 918839887703572510) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1130538757541249062) (lf 3825541157) (lf 3825541157)) (node (lf 61028331806735) (lf 130855172161606) (lf 61028331806735) (lf 61028331806735)) (lf 3326247)) (node (node (lf 10268778631) (lf 963864884029276204) (lf 10268778631) (lf 10268778631)) (node (lf 3154485265) (lf 1130537662861443182) (lf 3154485265) (lf 3154485265)) (node (lf 1663131) (lf 9076770969544670511172) (lf 1663131) (lf 1663131)) (lf 774708756708950046)) (node (node (lf 44531361882121) (lf 138553499238486) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986675349635222) (lf 9395896332) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 15638257833) (lf 6420151563962208682000)) (node (node (lf 972878684850667668) (lf 1130511268542185492) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819226783) (lf 101165136543766) (lf 12819226783) (lf 12819226783)) (lf 135805928259798) (lf 7084261376612771282968))) (node (node (node (lf 2483134469) (lf 7895981175048344272936) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 1130512371275055172) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311307415701) (lf 129757942218856) (lf 119311307415701) (lf 119311307415701)) (lf 3293511)) (node (node (lf 11476770955) (lf 112161863614510) (lf 11476770955) (lf 11476770955)) (node (lf 532497) (lf 7969660047360073564168) (lf 532497) (lf 532497)) (node (lf 1876131) (lf 140753461166160) (lf 1876131) (lf 1876131)) (lf 783720904101576748)) (node (node (lf 7748434236364146507923) (lf 1071941932593037320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 9003056020057410568204) (lf 12953526425) (lf 12953526425)) (lf 130307497500845) (lf 954849992085061648)) (node (node (lf 303139) (lf 1071941933532561430) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 972859988790345750) (lf 1728707) (lf 1728707)) (lf 2056427) (lf 7084324427007554584600))) (node (node (node (lf 1006706695) (lf 7896071247040891846696) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 1130522267014070342) (lf 3020201997) (lf 3020201997)) (node (lf 135804250415255) (lf 8707610890496253411364) (lf 135804250415255) (lf 135804250415255)) (lf 3359103)) (node (node (lf 774698310208405636) (lf 138552156782644) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 130851011411976) (lf 99517816152213) (lf 99517816152213)) (lf 7852564517) (lf 107214061289518)) (node (node (lf 47830836387863) (lf 1130511268005314572) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 972855590743834638) (lf 2056383) (lf 2056383)) (lf 7449976937) (lf 954857688666570768)) (node (node (lf 99517413499013) (lf 15973179502) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 135250937036836) (lf 15503777927) (lf 15503777927)) (lf 141304157438144) (lf 918839887300919320))) (node (node (node (lf 13355835527) (lf 1008901985585709100) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 17181139024) (lf 1433647) (lf 1433647)) (node (lf 119311441764505) (lf 1071957873766563896) (lf 119311441764505) (lf 119311441764505)) (lf 112163273441296)) (node (node (lf 96217938911371) (lf 963886881375436864) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416606375) (lf 1153022668803866632) (lf 12416606375) (lf 12416606375)) (lf 7449927719) (lf 15034056867)) (node (node (lf 31337759301641) (lf 16845488142) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 130851816718356) (lf 12685058221) (lf 12685058221)) (lf 9224480056519836713138) (lf 954868683783012368)) (node (node (lf 11342766215) (lf 1071946881670430756) (lf 11342766215) (lf 11342766215)) (node (lf 127557845958792) (lf 129754720993336) (lf 127557845958792) (lf 127557845958792)) (lf 3424537) (lf 1008898686111252510)))) (node (node (node (node (lf 1597575) (lf 1008911880250982430) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 101165472284728) (lf 57728185999397) (lf 57728185999397)) (node (lf 184723389923344) (lf 15570108496) (lf 184723389923344) (lf 184723389923344)) (lf 3350935)) (node (node (lf 9731907717) (lf 1135024765384966188) (lf 9731907717) (lf 9731907717)) (node (lf 385065) (lf 1130538762775740532) (lf 385065) (lf 385065)) (node (lf 14967038111) (lf 1107994367903793222) (lf 14967038111) (lf 14967038111)) (lf 138549405138974)) (node (node (lf 79724123619464) (lf 1130493675550572552) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542169) (lf 135249326424076) (lf 35737953542169) (lf 35737953542169)) (lf 15906726091) (lf 684626313432203280)) (node (node (lf 1269907) (lf 1130531059751780372) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 127553416003606) (lf 141300197728441) (lf 141300197728441)) (lf 7986815065) (lf 1134993977716752408))) (node (node (node (lf 4630814725) (lf 783718699374067752) (lf 4630814725) (lf 4630814725)) (node (lf 828755251310133384) (lf 1130522266879852612) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 972894631594852500) (lf 17181769832) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244369)) (node (node (lf 13624500363) (lf 963865983540903982) (lf 13624500363) (lf 13624500363)) (node (lf 16308936883) (lf 6789077433839769534472) (lf 16308936883) (lf 16308936883)) (node (lf 1892515) (lf 1153052360986968152) (lf 1892515) (lf 1892515)) (lf 112161730093100)) (node (node (lf 117108257235091) (lf 140747891343368) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973658265) (lf 101164599672846) (lf 101716973658265) (lf 101716973658265)) (lf 1067481769849749676) (lf 6346436645261274316816)) (node (node (lf 1400995) (lf 16845684774) (lf 1400995) (lf 1400995)) (node (lf 1459221259480481796) (lf 9076843001849941131286) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9445872513900345131196) (lf 1008900884731887640))) (node (node (node (lf 1543626759) (lf 963882481718313000) (lf 1543626759) (lf 1543626759)) (node (lf 95119232770189) (lf 1130534361642156102) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976533143) (lf 8781478931584518651940) (lf 122609976533143) (lf 122609976533143)) (lf 3473791)) (node (node (lf 918828891648401540) (lf 138552693653556) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973625493) (lf 8781388844198808289288) (lf 101716973625493) (lf 101716973625493)) (lf 15638241477) (lf 112163273736244)) (node (node (lf 10268893319) (lf 1044920335097200652) (lf 10268893319) (lf 10268893319)) (node (lf 1400987) (lf 82473304375316) (lf 1400987) (lf 1400987)) (lf 909417) (lf 7084333429808762830864)) (node (node (lf 8412526040113757855906) (lf 2097307) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13356277897) (lf 108862791794726) (lf 13356277897) (lf 13356277897)) (lf 3514795) (lf 1008911879848329240))) (node (node (node (lf 7305658333200028598407) (lf 1008905284120641580) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 1062977065811017832) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709622493337) (lf 9002983986652628320312) (lf 123709622493337) (lf 123709622493337)) (lf 138549405024272)) (node (node (lf 783705509597364358) (lf 1135024766727143488) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819308695) (lf 140746615816200) (lf 12819308695) (lf 12819308695)) (lf 16040927463) (lf 14228676686)) (node (node (lf 48929945329673) (lf 882790748645785614) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 747678907372978196) (lf 1564735) (lf 1564735)) (lf 139104664461525) (lf 116561923932176)) (node (node (lf 8486285992611741450374) (lf 1130504672680280102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053954476615417994) (lf 17181376568) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3490077) (lf 954857689606094878)))) (node (node (node (node (lf 1335443) (lf 138552156602398) (lf 1335443) (lf 1335443)) (node (lf 7046766601) (lf 1044936279022436408) (lf 7046766601) (lf 7046766601)) (node (lf 16309215443) (lf 16509747280) (lf 16309215443) (lf 16309215443)) (lf 3178821)) (node (node (lf 92919001391241) (lf 7896017207143898185774) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020234769) (lf 9076428662987640897544) (lf 3020234769) (lf 3020234769)) (node (lf 140752589668568) (lf 1071975465952673872) (lf 140752589668568) (lf 140752589668568)) (lf 783718705078321192)) (node (node (lf 9731948680) (lf 1130504670667014152) (lf 9731948680) (lf 9731948680)) (node (lf 3825639449) (lf 8707691942095406694412) (lf 3825639449) (lf 3825639449)) (lf 15772246187) (lf 1134990678644949008)) (node (node (lf 157234323775510) (lf 738675561106538518) (lf 157234323775510) (lf 157234323775510)) (node (lf 140750441922748) (lf 17181098006) (lf 140750441922748) (lf 140750441922748)) (lf 7852597305) (lf 7084306412609045069848))) (node (node (node (lf 13221568645) (lf 918833291304796200) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962452104) (lf 1071964473856475204) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1761367) (lf 17181802604) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 9887652990688889487364) (lf 138552693604398) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 90169080578056) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990851) (lf 1153052362060709992) (lf 1990851) (lf 1990851)) (lf 123156846370860)) (node (node (lf 117110136283269) (lf 698140415009931276) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 129751902421006) (lf 1564861) (lf 1564861)) (lf 909391) (lf 756683907470262288)) (node (node (lf 88253503491431971867082756) (lf 13288824902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295801989) (lf 107763145932836) (lf 14295801989) (lf 14295801989)) (lf 25636552814) (lf 783709903281045528))) (node (node (node (lf 4764917767) (lf 123156577239080) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 127553751547984) (lf 130304812884133) (lf 130304812884133)) (node (lf 9076798002144061571222) (lf 1153022670817132582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 878288798419763216)) (node (node (lf 43433863553039) (lf 112163071574080) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460757) (lf 8707610875103090622472) (lf 134702859460757) (lf 134702859460757)) (lf 15906676901) (lf 112163273834560)) (node (node (lf 10671546503) (lf 1130534357749841932) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 90169885884436) (lf 4362575925) (lf 4362575925)) (lf 893009) (lf 7895990169053459496976)) (node (node (lf 1368103) (lf 828752501791981604) (lf 1368103) (lf 1368103)) (node (lf 15638143173) (lf 130853024677926) (lf 15638143173) (lf 15638143173)) (lf 3227913) (lf 138548666286104))) (node (node (node (lf 9739988966106397196292) (lf 954868685662060588) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131404458745999) (lf 1130537662458789992) (lf 131404458745999) (lf 131404458745999)) (node (lf 1827027) (lf 9003056044246666379320) (lf 1827027) (lf 1827027)) (lf 774708756306296856)) (node (node (lf 1187857) (lf 15034056782) (lf 1187857) (lf 1187857)) (node (lf 16577405079) (lf 81373255860236) (lf 16577405079) (lf 16577405079)) (lf 16577847527) (lf 15034122435)) (node (node (lf 10330573028832560988168) (lf 1071941932995690510) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228243487) (lf 8707691946493453205524) (lf 4228243487) (lf 4228243487)) (lf 1135041812513980596) (lf 123154966626320)) (node (node (lf 22542605918217) (lf 91269867634726) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 130855037943876) (lf 130305886822541) (lf 130305886822541)) (lf 3178789) (lf 783713201815928862))))))
set_option maxRecDepth 524288 in
private def p24879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37de2b18df58a0e163a324c621010511566b8807c88a3115422845e98c9217a26f9c1b1020e09c40008d7103c1371e0d882051b8d37ae2218dea810b134c0424df189da10441e34deb874e082427a8dea9bdf00ec0534dc180c237026f6c4d51ab137ae6e48dbf079137a61e38de781c617ac3164de589f2144a6f1c351050137861a18280876f0e1418483410731048e01a8123076e054430f85ed8c9217b26e7c2db06750b2e16a82cb06b937066e08dbf1b9d377e26b83e89bbb12d425b80229bb70bc41ae4dd984de03da6ebc3a71b5e37246dfcdbf0c5d37561fd849088a311442484dcd80aa3702182c5b10b950c0e181830506b9021e0d880531b99021628a85368003021400080869ba70e9401683b69ba313dc2a34db79b6e14ca6b2c24906b918866b286209b9f06c46e6c4f303cd372e2b1858e9b9306c427a81e69ae706c40b78d730109371e13881e49b8b07ac2a44dc384de03f26e0c3a709e211041e446298c5205bc32485db010536fe31c860c9b7b12042004dbb84e607926dcc5351b6f12e42be4db5874a13341db44638b660d72230c46108fe118a6d9c46f0832117a6d8c56309c2130a6d7c4f1088e0f222f0c083062318e42f0430f861e0d2418842ed83620bb22f5c63f0bd536b6003816485db13ac02e81e685d30bb41a082e89b5717046d4c63b033d369e249849c9b4b36945b1817717d536960ba817b16d1368e6d18da5178e08545f64da5843208845de4da395962b0c10b8abe989331245e882c316e536860d9804303a91f2619283210f91367e6cf8b6917d605ac5ca4d9f9b3e2d8c0b98b569b3f05e40b68b8e8b0b04940a0458188ea127229dc5850956160229cc53b095214e2636c5cb09452cbe27281dc965b14542a24b21815a033a58ec38b06112c6e092816484ab2c8458d825516392cae6358c6f0a9e31b2590cb21165a167c5954b218b46168459742558b3a2c820e0c1af005e09540e04d9d815a03ca6cdc5ab0b99366629885c89b2f0e1c6914d958b1e0c1c22e4d93892a12726c8c0ad01a1363e0cc80d09b1b02b407a4d8b859605026c4c1b70486008a6c3c59114cd35ae02a8d6a9b0b0ccc19c81409b0713dc2a14cb9870e0e62642c4f5078f0e9c1e34c79990a167c2ce8c78990b32142d18cb89b0314042a14d7f88e217426bec3a700c20f226bdc2b306b935e62ca859318e535de1a2835704c935d60da8503098535ce0f38d718cae176a224c12d089210926b7c26f0a912a7e0888113153d35b604086018c02359632585dc8c2318fc30846098c12359404046359aae18d26b5c3a7078e35a60408d678c52359632485da9ac7004c00c80f49ac316445364d5f84820a026aecc1f0b2230726adc4c30b5a15a42484609836218240f34d5989ee144a322c1af1a2a07122eac5d50c890ed61d283b4960300bc01b8b009aaf19243144d559aaa2f6c0fd8bc69aab084c1038bba9aa7123c2014d51835e07026a7c70b06461cea6a3c2810a8d07b60f68546859b0b3426d85b10b9234246a34d458b5a35126a3c4750af90b3626d85b10a6a172c2e4836b1a8e127412d8483090a15246848cdf1a0615fc166835c938f274c4e38597139135361d284c50769352e60f8c170b2e30526a4c24106b9351e2e5836b0a92342466f8d03048215fc16c82649a8b15942484d43848202cc0794d419a8204440818b3a9a832bf40858b0e9a7f15ec2dc40d7824a050a069c0d30012035a672c38d19c934f61dc84028c8f0dfc07081a08aef15dc2b984c28b7716242df41ab832a06aa0a5c5ab0b7216ec2b184db098505160a2800b02950e8e0d9803d09c60b6411781da87430e8c19f83a08bdf0064009849701e90f4603983d088b3191c2f743d18756116428283d09a77131c0e04d39886211f269bc4d50a2534d615d835c9a670acc1854d3180320592697c3a90366012c0114d2d848209924c0c98112fe1242312c6390c4934ae32586008c0f04940a3c04705c2051a2e9c5d30c0d02e60cc80b89a530724011463d8a7a0a1a319c63d0c65349e28a8542827704dc09d80229a4b12e42bf4d2384820a1a690c5051a3f0eac1e84d1d875614241e845e78c7e179a68dc3711a3316ac2dd4d178c96188268ac6250c72181230ac36b19f117d630a86470be9344e0ca819901e9344628a85349a1f13fc2a14d0d84820a0a685cd0b0b3a167c5f54d0b97da16846114c3397e630a42d18c329a1312cc25c85429a0f129c25485429a0b14fc2df4d0386d60e62680c335199133fe1a8828a99fb06dc0dc835c99f70df429f8cf799ee0e4a67cc24104d533de2fb85c299eb16542c98bea99e70fd4248464d8b560dcc29885bc8be719342f94cf1838e0dbc13246138c9a184a677c3ad075e1242676c2b319d709041b7835c99d30cc40c84ce7827a064a672c19502aa06aa671c5ff0caf1924304454b81c233522a4c5490962152a30ec0dd19a903ee5a080f981f2004407d45d98bb2187231ec63d0cad338629f85c299bf0e1c2e54cdd824a008a0d6c1950359336e20c843899b3018c07a4cd78342194630c85f98ca217e266ac53f19a70e0c668c5c3199f068431dc6590bfb18ec2fe464f8ca2193a666c39919970d041854333866633261b483988bef193c32886188baf175c2fb4b27964a154c5934cc7814a064a662c3f30801) (q (ReplayFast.packedGroup 6 0x13fc2a2433d83ae138c26f85bc858b0cf41624f3d8926128279dc1f316393ce61be8f1a9e6f0df42e04f35870a3972799c32d07313cc63278f2f87063c6a793c0c71e4d3cb61c18ce09e57071c1714f298a82170a793c0c100453c9606585311e253c8e24084049e43121c2024f1f8196048220ec41d025d3c760f980eb05013c6e2c485c09e33137c0ed4f17838e3c542d882669e2b071c1724f0386d63c0a789ce3908093c4609e82e68b4b14342d24f0f80da008a786c06301f93c2e24a8ce49dfb0db47814ccf871e3bf2319c383199e1702209c5c30c66104a784c2eb06a2099a783c5a71e0b175432a4f03870e0e7a780c387050d3bfe23f8434893f124c24f4efd81da37ca24fc46b093d3bee07682869df3138c0eb4ef787ee124277ac4db0afe12e42994cc9870a0c9c6644ba1808e075256dc14d0b0e0c3255cc1eb05012ad626c81d6873b0e14197839c80bb2e8402e806100be2ad202ecba115b6017455c4ba180a2014c02a8ba09de7014c27a80831ace0f22778c4d11d313bbe0c08b1a9ddb1c5c38780e10e113bae26c8ee9807a0762773c04f020e01f2772c1751d2e18040004ee39cd2176a66ec06b19b93b8608980009dbf13d40f24e078b0615f41598e069adb3a640868d6c9dbb0c4400041478862051a76dc10d00013b665e285dc9daf0b5c0a24ed582421cf2769c43f1b7d398e0368e62837f0afc0df4ed18c1a0c440404ecf8422133c161807d0c02070a758c0471d6139b62688e6c9d9b125c0d64ecb89b23562764c22703b53b1e126811f01a539e6272804b1cf13b1600981409d87011c27182e103b53b0622b8d1e9d7f131c74c4ebd89ca012c1e04ebb805a020a75cc4b90952160a702c027009e381275bc17b00013ad60258e7b844e39ea6ddc4ef1b753ace12780be9d6308c426c8eaf85ae076a756c4ef1a753aae16084cf03853aa626883b49d4f13b4013810f081635aa290c3f30a413a96159830c9d4702046b881e49d4301c473d4e9f8a1207da74ec04f1be23a6e6b3807e84bb0b4c12e4dd980c604540568dd89d3300bc1278d509d2f00d474ac2bf03853a4e02e81e69d23138c0ed4e8f86de33e2746c0cb08113a2e09e8cda9d1308cc01e80671cf53a1e26c81d89d0b10dc741c47f09393a0601b8e7f89a20ed415f86270ba6070a12ec25d03a939f66a88d15076939ee27e84d91cf307dc0ed8ced03b139de27281da9ceb0dac1cc834b04d539ce27281d89ce300f40ea4e6f9a56070a736c037076939ae275820d03c939a632b8dc89ccf13d403082730816375a732c03503d1376627a80610cae37640f2426d824a09b458d4e6384fa371a730c38d0619397e211856b025d380602f8e009cbb0cbc1cc40af84b614640574e5b870a0e6a72cc05b1be209d46f34e2b85660b8a6fbc50703ed2f1668b83b48c1f092426142298c1e2f0c6fb822905fa2f3c71583e509fa2f142c98e589bef183c5de8df707ca08b427e8bc50b42396669b8bcc9bef2ef45e385990b3e2f3c6fb8bcc9caf18d41e34e5588660f02728c2750eb52cce2588532815f02bc125460f96662eec5e18e5100b6389c318860f09ea09c40d84e519ca20f745e04e539a0e3562728ce2b1785393e27b8e4d89a6144a725c4dd0781392616d84349c8f0e1c1ce4e0f8a02347a02cc0591c1d39160188d4c9b7f079c6df83c89c8712042504e418712069a71fc4f91b9538f60da8023189b0ae40974c4b989a314c1038c4a9c7712941da4e39890212720d4c495035138de1fa80b893cb278c4f284909c6b0d441894e3380b209c427581e498b315842ac8c589c633214717cdbf1b9138b616f84349baf375c6424e2b8ac22f1a707ce2709ea09c46eb4e0d9a12384a6fec38d1be712540d64deb89ee349a6ebc6310c1e0792626c21d040631326e3c50303ed048e0b681229b6313cc3044daf99de38326cac5071b29362e1028df29ae708246b94d79832a383a685c0611bd50b3628a82cc9867342c6194d3f809e37f269dc0531b8d192e1d48db08c7f01846eb43a7874e36ba31cc1271b15185e2c88d78835f06bc69d43b38b5634fa0e2c1af038906fe0d781be838706bc0e141e9874a0eca0d8c1b103d107860d881e087930e9c1e441e5836207920f1c1b103c50f161d383c48bc7185c2f1462f8c7218ba31bc63f0c6d179632585e49b7316c426d8db89c5312e429a4e2789ea018420683c69be3016c6f84e2588d6369a6e4c0611b912cbe0d98b2e8383132c0e04449875e1122642c06119092c060198b009c470e1c681412f832e04ba2b7c5ad0add092e0db824a83ef06d40fb43f7875a0fda0eec1b303b9076e0d981da83af06cc0eb41d9836607621e0c3a9078114862d785208b7316ac2dc45b78b5616da212c3af084907560d981d4835306540d441a7832a069a2dec5ab0b792d1e02d8061168d38861a8834b061509b6072802284d309a41a1826c9c3f01a468f4e1d8032033a70dc5150a6533b61c58cec8c1f185c3074e1987ea101270bc2ef06b9385626084b70b1d384e27f858e9c23029c00480f69c1f0e340d34e01874e3802706cd45092204b42124e0b80ea34720f3c1b103cd38260d884eb03cd381e1b8835c9c0b04040404e03805205dc0414e0188860f226ddc1b11b7537fe2848dfa9bfb13ac6e34dfb80de347a6fcc10d0101) (ReplayFast.packedGroup 6 0xf641ea8199032e0eac7d581b50046249c2ac8a3e924f249c2ac8a72924f00942ac8a2304363b9c2ee8d171d5239944f78047133124761ec848f07aa100c00184d31f5614241ab8345123a249c49b85a10a2624cc11385b11f8f099429c4fab9f9a3eac00184d30756123c0cb848b03323f1c28a8fd7036634bc0118403008e14dc1ec81c9086e21527ebc0031f563f1c28a84d3091e0d5c1a2826507aa3f4620185369f8f3f1c491892f8ab224ba7e6cfc712323eac001848f06ae065c1a6848b033207e41018915123a34bc75883d9080610dc7278283125e09cc4584fc79f56123c0cb848b03323ea47e38205043624544fa8d2f1d620f64201843702421dda7e3cfa91f56000c26983ab091e0d5c0cb834503323f344a380531f8e100c7e180810bb6195c6dd8fd112b93f560408d711b753f4e024899288ab014c22a8dba9f9b3ea47d5800309a60eac2478357032e0d140cc8fc708063f347e8c5150a6e09940d980230392393a7e6c0270756065c0cc8fc90366008c0238fcd00a602042ee85db1a2e195c6dd8a3f1cca26627e6cfc90332065c1d581b30046011c4fc89891f9a17747e7cd171cc93f36000817707b228027e4c0271f9227e44ed8ef19de23f2e68a8ea89f93009c02980810bba176c69586571b7627bc7788a3e9f8f0f547d5cfad06ae065c1a2819912ae24a45018027021a08140298fab147234bc13289e90476093c39b811b1ada12947c64fab80a608140868027010217742ed8d170cae0ed42528d3b03ca3eac4be4a1f8436287a7e2c947141227ec72c89729f270a0c7c94fc3804e00b44a64fbb89fa3eea692cd250a693f062768d6a9f7f13446b64fbd8422086c4ef4fbb8456144a7dcc02b004e25126e6c2111de135a602a8d691b993ede0fc85129f6b089c2894fb38aae273a7d8c55714a93ebe6b48f9c9f5b15844e14fab84de3e4a226c44d13453ea6089810d12a53e9e0908d129cb302ac08184111cb13e9627f8d269d7f084c75f4fa3877a008a7d0c5011a4d2a46548850309fe2832548ca910a0e28227cec05507913b9e016817b1db63b9a7cdc5151ae939260cb848b028639240a04e9b874e05a474d444d832e065422681649d3316c41ab83451b7214ec6eec1cf04c91b2e02a82150d95244610486cb82f6020a358c19703323772322c357069a06640ca84f709fa0a0c07e43b187623e6c32283b480072734358834506ae09ac247848b000624443658e99007e00ec20384371f393e7e088874a9f3b094c44340bf8156040c05f4e998006244a365c34506ae09ac35886cb0006244c488848f007e101c1298e989f13157c4c94e99807a2a1c416809707ca1d2c7c181030222398c4bd4a87812a1d2c08889c29223123c488803f007a00ec203895b0aba255c1f2848b086e221a001c0031281262e02a8199032a03f413e8947040a180e27a8f8c8007000c03ec55d1391000e358807d004a08442658e990c06179c08682531ada000c05f407d821a094c3588025068a0d5c135848f032e06645438f891f1e34bc02381cb0462101c0fc88711f3626244c6898b00a6132418f8ed900f93e6e2458133110e1ec423c84369f330ed47cbc62101013e267c48f8f8abe2f0a7c4cecb0d952a1e3658a871eff06640ca827d01f92a1e0868253150d3df626c8512950f01e41a2835704d6123c202811b0e9529de0ba816913be0bec4cf4a078092261a4f6c0fd13011b2e2a989ce8d7313f40fb46b1868a0d5c135819703323e244f681b31a5e3e2c01186b10d96094c35c46cb891e101c1ab834d150e29dc1418a0704e61b2a53bc2270aae29da358c9cd068a0d5c135848f0332065c4f68d2f080e06cc01181bb1f120d347bf82830d6127b61a2835704d63e3c4ad86b68d73154c4ae46b18d6206640ca80fd032e06647ca81b50d71256e4f68f7d12b53e3e7c4834506ae09ac2478197069a066420383a9004606d41418f931f2a1ac44f68f8f12b527b6127825313d93e567ca827504e228227cac48f090a122c4b9827313013e4e0cc819501f93e464fc827112ed3e3e4a3893b128a09c412886b09f17065c0cc8f8a9f1b06640ca80fd1a2609bc07f8ea29f1707640d984ad00453e260cb81991f12008c7c0c4b51f013e2625b84bd0a853e1e1bd83928d6f065c0cc86b70d731ae40114f859f060f8c48ac91503f6084448c491593b6081448a4f839f06084c10389da9f0727a40fd8a029f0312ec2a14f7f895a3dfc12986b89eff25140ec82270aba255a358c19703321ac435780229efb09444a24ee7833206540008ee701fe03d449d43b386e20eca7bdc50900ea39e27bcc2d903ad3dde26e84db08693dd62d7851b09213dce0db81b505013dc620c846d086d3dbe0f8823a9edb0ea41d684009ed715d42bc84c29ed30e3424b816103553d9e25984a70b053d961f883e91ec713ec68f4f61871a05540d34f5f871a057c0d34f5d890e120422f4f5b81b20472144c51707ed022e045811e83470e0c0d1428585120d2c1424f598b0e0c2a7abc1eb1eab38841414f5389b20772239c49308e612727a8c421025d0e761b685c707393d3e1b68d189e9b0db47a5c5c7073d170e1c185c29e93137c0ec4d01870e34027a3c5c71a3115a62b484249e8b169c78285c0834718ec0d1463d81b218f27a1c4df03ad3d060f582829e7f))) (q (ReplayFast.packedGroup 6 0x103413888370d9a1d6c04a802281570d5c322848f0c220d143018265138604fc35e84030d6e02ac12786d7812e3e7a055c11113b62d1c4b884f5081a02ac1388de88d6f065c0cc80230d6e1b5c37446bd869a0d5c1408111032e066401f86b1004612f435e854d1f291b5e127840d12e11af633380a31f0a1a7a322c611068a0d5c3018265138604fc24789410c6e191436b84031f06044435e86ed813a025c39e46bd9f0604440cb81990d791b5e7c18111032e066401f86bd804626c4127869d83d2028c332464580060d141ab860304ca04fc04283e31aa518de1ab834d1f2518461a283570c060994001848f075212b425d8fd08c07270c0cc81971a5e123c201813f128206640cb81b3007a008c6978111091619bc05186a3136a081c10189c913720f9475884370dd90ac61d589be83d3065c0cc869b0d3a008a09fc357069a06640ca813f03d2248c5258fa90c06298c158828313fe03f4139811b12f610443ad42b183d2248c09f8a4b00aa0ac47d489531f5a249c1ab8197068a06640da86110c6e09945e186bd0456285c322802307523efc518464580aa191235ecbc3049e292c30881b5032e121424581990d3a008c35e82fb05fa11944d48a6b088e20ba35ecbc31496015450b8645849e02046b685dd09a234ac51881bf1fa518de7d6813f124e13f43018357069a089c0fb8fa7050d184602a821104362f0c50b8eb105f60bf44c989a91d3629aa301c1e91246000c7d6813f124e134c30181f9040a2a544ff4603800614547d6813f124e13dc2a381e91246292c02a82b106ae0d3430882810c0627fa308c0031f5a04fc4938357068a18dc30882648c6f02146e68d528c23089c72745df840a13d46b543bf877e2542158c19703323ee46978fc283d3000c7d6813f124e07a46f5892e83d33ea40018fad027e249c26981e912a20ac40fc8205152a251a1dfc40b12b90ac602a819703320ac44a28d2f1f86253404085dd1a2e0ed42ac84a512ba35ac206898b12750ac602a800306ae0d140dd802b04ca02042ee85db1a2e355c754894d0ab225740428dcd128e389c27a8f8d127507a67d6813f124e000c2478357068a009c0f481bb0422247413282b1080628b40428ea7147d0ac649981e9068a0d5c0dd826505621adc1df888685630ea41a28357037609947d4819703320ef401181210cc907a649980271f523eb409f89270006123c1ab8197068a1214245819903d209944f280550562086c48a8fbd1d3206d417d82fd0c62267c23289f10bc6111c03f86bd111229dc0118a071aa50ac602a80271f523a9c04089ef0bb602146ab8d531b9a29ca0f4c933004e3ea40018fad027e249c269848f032e0664697840303d218dc0fc8227046227ec50a8053010217742ed85df0bca195c30880bf1b760ac231bc199032e34bc0d98637105a1a8c1f48023008e073c4c8883f02661e8423c88548c6f081454a89fa83d306640cb8d2f1266009c7d480550c8a18ac31686311a2e179431b85e3017e02040fc8205082e102c0f48a3f141a25da322c055091e06640cb8d2f080624cc0138fa91f5a04fc493800313ea086c0408ea70bba177c2f28611017e1914158c2270366065c0cc89ed0a2a13dc04285470392071c13780230dae0c641584645891e100c0018fad027e249c269873d023619142894a0d9cc627e24fac0550332065c697802714de27d45068ed51dce32141e38e3b13f13b9e205840d1c9e27b62478357090a0d342458199032a0a0c4f64a0d9d62015431385e3010201fc1028ee702ce065c0ca898902d2268417f8165141a10fc2788f9c9dcf29bc76ac4d3152b13f428949f580aa009c54a820513ea3b5431185e7017e25d4731855914453b560cc81971a5e07a45094a958332065c6978a13151b020449bc9370bb929be02a81f9044e08c44fa8e2709ea3e344ba4933804e000c7d6813f124e134c24781970332093412789330bba176c68b8d5714de3a646978403010a2a340fc8231152a2852546c199032e34bc2ac8a3f144636d47bc8a8c9d33123c242848b13ca277c02a8a7305f60bf44cf83a713e129ce02a89151d3129be49985db1aae1774127824d004e000c7d6813f124e086c5378a731d4e2a544f780851aa6373474cc9db1c4e13d47c689709b9b0ea40cb8199036a3e8a54acea7049a009c2478197033234bc2018085126e28fa539c24f032e06644f18d2f126e28b2537c21b1f523eb409f8927091e065c0cc805500a627ec4f18d2f044e100c76a4933849e09347d48fad027e249c499805500a601444fd89e3134e089c7c582fb008e28544c8821b02ea0002499c0271f520a840404927832e06644ab8927049e24ca49bcd1703d1249e4ab892914be29447d481970332249c499c9e91a5e0faa493c055004e06640ca82111d4e02046b68a7b0bba12942f280bf12fa3e3407e827d140504fe7d6813f139124767e58dcc827f3eac0018357068a134c09f85151c9e089c132853707aa354a09fcfab090a122c1ea813f05f60f6417e845f1ec904fe09f8a6f0ab22a5209fc91d07b2123c1ea84030332065c1d58fab036a008c01280030916249c4a5894d12aa086c77385dd1a2e36d44b085b11d323bd409f8436924f24741ec83d50006134c7d58509124e28c450b8a5b04363b9c2ee8d2b1b9a3ed45e14927923a) (q (ReplayFast.packedGroup 6 0x104432588b5135d192e0268015074e35340ef8a91139a28c45318a6b0a2a192c533859f05fa285a374c4e908ca24ec37485db1aae0f1c2068952928b11944a280271276251c02c8952928b000c02680ab08ca02042ed8657128a37244b949458006013405584650102176c32b834d06ae0a042328e330a923f1203bc003009a02ac232895712fa009c04085db0cae01dc4d58071140624be27a8d3a80ef25f44ab8003107e01e40a6892f00ed24ce1378b2c925f396453d8503124f349c4e6491d83e60a02444c9711be227ba42ac4111ad520fe1a6800300de0d5c03a8281139a04fc232883f12fe155c4be483f8dd2176c32b875d1a7e3ab453d475d9406155c50441e192f627fc374827103c11ba6702894088cb27340fc869d10aa07a4444845b000601d40fc869d10aa222422d80030dd207a4036807106ae12141a6848b043e29444d5897d123a20fc17e828714f6119454082750eb92476528841114f622d62818d269113087c10889e890ab0efc489483f8a2a1a740fc8353091607a4374821f042227a426f845b0006005c0038d7503b60b6417e856e8dd3087c50f469d8d3a07e42698de48d3b1ba41df81f9107e116c489800300e201cc0358e4f0d3a222442a820513f52226102897290ab000c035834d00e20d5c14080ab08223e5408b875a8dd31ba41a9834d09fa0c4a22dc04308b520fe1df891509fa1ba62698fb68233010408c46038302029a22dc4df04c207621dfc45b136a019c1df81f900061ba4301445b877e080c4dc43bf83f20efc0c4845b05fa3b544e347e19a261ac608a800288b7116c1df81f90762026c3588e4c88b7023c1dfc1f906ae0d3424583bf08b6018c033806900ca0a044d0896b134e081c0fd82711356267c7278eb1074626bc1f1843b082222d222dc3bf03f2065c0ca80030dd21f844ce816505fe116a3f0cf8305f6267c10989aa8dd30984374445b890a122c1ee83e508b50efe1df8775800e00e400146b7832e066425d84bd00450efe1df86b70fc2018c03380691f060f940a6848509161dd23f0c6b7077e05340fc84850916029c00181150fc23e0c1ee83e50eeb1174724877503f608a23f0c6b1029a07e41ab8197090a0d342458199036a0bf40fb8023050e0eac23282290426393c4e446b7877e1f8435b81b51f091f860338f848ebb111c45b43bf83f2137c0ed81d904c2000c03383bf07c60ec21dfc2610006018c1a6835700ce0a0405582d7074607e4245843b077e393c7ca808d0eb90efe1df80028eeb122c21b8485029a117450089fb1312110c0b687e08e7f09bc32b81e483c335c40f046ed99c63542375c357068a066406880d30086099a36fc197033206d403a80228daf123c0cc80d3019e011420046cd83fe0202354c00701f91a9e03680fc8d47298c6dd89fe8d3b0814504468d8c8e194632883928cfb11b4207840d14a9189603a8e9e8c23103c4ae446d891e1214245897b1302102c4bc43bf80ce0ec64e48207136907a6102821f140503860ca8721091e0d5c242834d09160a1c39f873901c225ec4c08f95081601d44bc413f8a022cb2081c17108863bca055c0031282040c086896d00c6244a001c13f000602ac1df83b103d2297c1168e4e83d304fc05581b50d6e0ec44a983bf032e066428586111cc625ec08181e9007a008c236821d142e0bf41d18d8714d511b61d58197032a1a3433180a107ce19f4353846d02ca1aa40a789a883d30ec44a980ab077e1844731897b020604fc0da86b7091e100c1ab834504ca18945e182130dda07a2308c13f015606d435b83b112a6000c1df8515091e100c1ab8197068a066411282650c4a2a1c01184ad0a6d0ec609f80ab036a1adc4a083b103f208b41128561147227a4018c0311de10ec62b080030156123c09f81b50d6e100c1df8e4f1cc625040888357032e0d140cc8a39006218441d58023007a00ec13289e9132a093c26883b08c2325f40cb819914a210343758775012e008a1dfc611077e255c322c55712b90efe09f80ab0c221a7411286a30c8a123c09f80ab036a1adc20186110d3a0d141ab822504ca1a8c3668111000620fc04a83bf0e991b360da819703320eac04e80228d47298c2ab8a5e8d3b270c09f80ab036a1adc001819703321a7426f803d03b6008c664848f08061a8c15586de8d3b04fc05586110d3a123c0da86b70806000c1ab834504ca20fc36b86cc877f1b5c1df483f832e066401184ad097614da34ec24d0dd21a7431246e9807a3e2a366c56112ad1a7632289570aaa2572322c24f0ab227ba312c953049e2f0a308c0ab09fa04fc1168e4d0005180e4d8820f137102ae322834506ae180c13289c3027e000c1a682810c2202ac7ca82b11f061af412786cd1d7e1814312869d1c8a3e4234ec111007e1a7435b46cd92fa09c450146bd93b609c44b842b18a2a3742055c611069a0d5c14080ab068a180c132813f05621abc12789e30d920f5c6a942b1827e0ac435bc19703320ea401f80228563270c30881110156180c09f848f032e1214245819908060ac401186ed1f060f744fd81fb13c918461a68357050202ac30189c3027e25444a3893b128a07ec08582710756065c0cc861100461a7c05186668c23025c04e87388157180c4e1813f06ae065c1a681990c22191414080ab128e24ec4a281fb0216) (ReplayFast.packedGroup 6 0x393c07041e1809a005c52586df00de0782217cd5303be01dc4e683d51bd6156452a41df835e01dc0cb81df004e00a42178fc31f7224f41ef8eb112aa252c236814905c21132236c077085e077c0138029127a3f0c1ef89551f723ac44a58433089b16844b0442f83be00ac4d889cd035e077c016819904c2191406a41df8e7e10bc02a83c3035e01dc23289cd03be1134302864b0102176c6ab8889107e11b433e8df114c520fe02a84650102177468b89cd033235ac4b284ed049a03541ff8ea9147d18164e6844d036a11940cb8199032a01b46c6802301fe0ea44a9805508ca02042ee8d17107e28c2226c22708b5077e02a8357069a0654141844d01f203fc04085db0cae077a226c6050786192c6b5846d0cfa11344ff464b8226192a39fc07709ee249a31bc531019d10be4e680771bd610ba0f6c4f70a2a0d5c1a68d471c9e13dc28a81ed000510be02a8465015602042ed8d570cae273403b84d30c6e10bc27e873f094a13b44ae8d6d1f6a222239fc48f090a122c6b5873f13021034531473f881610444bd4637800601b40ca8357069a0a0c07c80790241181627684f5141110be1e18fc51f2a3b7a0efc9cf1b7626d20d7c0070006010c0208045004a01dc2328357069a06bc0ef84fd0c6e255c14381f7045625fc02a8605085e05d439f80830bc2176c6ab88888e7f28fc4bb81071d3910be0038003008200944cc842f12d213b442a4605944625d427689468bc31cfc0ba85e10c0925fe516899113c625e450a84d1020e3b924b2c5dd0bb634ac6ab83c7094a13b46a889ee92af06bc31b8007004a119468980ff137e270c4a9c9cf129b102c7e0463780ee077c27e892683bf077c0d789cd00ee11946f5800713f60094504863709da25cc4a3c10710a9077e0d789cd00ee11946f581de8ba713d46eb41df83be00940038637089a25e44bd8e6712fd113602981df020e02042ed86571aae36ec3518e2714a906be003800300ee11341ec805309f6010c0208045004a0034003800f139a134c23281af0ba6261c4c98113128b02042ee893f9a2e3aa22e9c053004a11942e985dd0bb6345c32b8dbb076a010c23289cd094a13440f2893313dd20fe7548bc28ba70204701811314b5115629980cd0a6906be0298465139a26344f08a31146a06bc0898e0308aa3b3c2ed8a3f1482195c28a84c30ac629142798d3b1f1a25da226c9b500ee13ec0038003008601040228465139a174c089844d0dd308ac72645d380ee001c0018043136a0f64022802508ca174c374883f02ee00042ee8d171a5624fc5098ea913bd24fe0038003008a0104021848b086e009449f8e6513c124fe23289cd0e7e06fc755824d148236e4524483f946a279c50d875d89a23b9239fc4d11d2d1ba62458007090a0bec17e845f1a39174e003800300822612226ca3113262f0c7408a16835f05dc51a816702d2113209fc1b30086008a03bc077139103462068d6a80ef01dc4e681990ac20344012802d0056174a068c56101a211940d7813f009a01bc37489fe827f06bc2b080d11f6627fc02984eb027d1ba64bd81071da234fa09fc465139a0d5c1a6813f1f1a0a02304c107010106be2b080d1035e182403a8f7f0c97041c4bd442f820e25a20d7c46501a20eac36f8077008601d42b08079139a10bc2ee8d171a561d743048f7f17863b1c0d7442f80ea02042178f7f0c1110be027897a85db014c4da40d180ee01e44e682ed01a20094016802b005210bc322c3ff137910be0cc80d504c227844c384dd078210bc1f745d38c8a192a068c465139a066439f85610dd203fc06880cf0eba093413086270ba62f0a374c5610e7e11944e681991496015404085dd1a2e34ac3ae80d5049a06bc6a686e88ebb3534322473f939a14542328007008220fc39f80c90eba345c6a685610c8920fe0218041000e119412680c70eba34ac0d789b08ebb1d740cb81950bba18ac0408083020e059c4df84e9079210fc689816512d205a44b5475d8332065402a8053009e27ec4bc827d01e51cfe0218041008a119406980ff0e7e1774040805500a60144516899113c627ec4d384c51dca0bec50a473f88ca2734695873f131a278426381c30a6e0b0c26d8a408e7f345c6a645d38ba606ba176c2ed022618262ab8a6285db01dc3048fb108ca27340cc80550102177468b8d2b0aae1cfc6a68a3f05da0ffc0d7824d01a91cfe0228043147e3aa44f746e98c8a0664325c0d504c22f0a322c3ff146118264e68025005a00ac2ab82ed833228fc4f783ff04c2035203bc00300ee01b4176875d08ca000c03b806d05da192c30480270c891826001804d08ca13ac05586088c97000c02680ab12ae280c53d80271fa90bb603b89cd0a2a000c035806d107e013405584650dd2192c4a889fb134e009c04085db0cae0bb2325c4650156000c026883f00ee01b403589cd0a2a1ba439f8fa50c951cfe23280270102176c32b8d570e7e26846b78e6a8e7f11941d38dc90a7a27345488d268dd329444ab8a031356009c27a863f01022a042ed873f1e7d192e49f89470c7e259203bc83f00ee29444bc846512a2273470285db0cae38cc4fd88b51f6101de41f8003009a02ac232807709d225143748027010235ac2ee85db1a2e355c4a6864b0aae25fa325c07112d614f42b0864a929b000c03889cd081a)))) (q (q (ReplayFast.packedGroup 6 0xd4413241ef855e0dbc07f83990dca1b8c4568a17142a071c15981ef03e2252c1718a1f047e13544ef88171312036c550896d12de04344f0835d15fa130c02085631b12049418649df8566252c0e3823f09aa0dbc17182af07321b8c37281951ed2277c4f088f51a721f5c26184690ac616246154a1f855e28541b78a1703de0e6445680ff045a287c40b898901b62cf459b85990c65287e0e3836f05660b8c4a582af07321b947b488f513be1f5c69c84690b9a30b24efc195056604d4672848313bd28561b78399142a22b250bc36f073222b437186e5142e071c11b823905660c2c184894b05c613e44fa80650ac6135401d8023098606644f04a1b814a08da50bc36f0732285614a8850942711f465d49f383a21354172421794562a1410b89f2941b141c03681f6941310942484a078bfa196435841fd83fa08541048bba83fb2b040fe8abe8417281c10582091595281e5ed8221158101ee03d89388a9f3094613854f18450b3e167835c9407018c708437f86fe261a500c0ff19da276c0cc804d0156008c29180cd0dd5277e1b7835d13be04e46c44455839e099c22a826493ff09041408d0d01b214f466849878a82261c31d85c293f70e3c67549ed826227b24fcc24504cd27d615a812505c527c62e68bf693df15042a48c4493db02ec0cd49e986e23c5a4f3c1eb0cc5196e02284368bb3176432d49e58d622b6c0cf49e38372268231ec5c30c7a06824f0c5af048a0d724efc36f06ba0b8c0e78d8893b7065c15a8cea935303c44d449cd87723dc24e3c1ad015a25fa4dfc07103ed26f61bd83230ca219f24dac51504cd26be1fa897e93570d441a183570c1d26a60778022934f0adc2b749a385ca0b9c02381d88d7f1afc36084c293430ad4011428b848e0a2a4cfcc17178608045ec4999808a0fc2307ccfd0c1e0d724c8c0431d0d26360218b2093172f6c5f1859117c126266a18d9d19e1261e06d81a093030d7467e8245098525d61b7897492ff06ac0d6806b01ed25f602283c092f70fc470f83e692f30ee4200424b8166092a4bbc0dd034125d6133897385920d724b8c41b0869148612285208bb317641c9496b871a0d724b4c487080107360e6823e92cb091c3344961856639824aec24104cd255e0198ece9223014c4884955844e3a824a9c0531b1525461c08f2888db01d4236408b81d6022a4a5c36f1e2906fe01981be928f00bc754493d80c23b7a49dc0351b69249e2808ec091130194777485589b23b2212ec04304b920fe02f83a68fc30e246f9477598f216442cc859718ed181626f860483db13840f646df87561b7a3adc04b1ce51cfe1b68f468e7308cc77546bd80962cba35bc3830bf2193c358819f0b0e053422f46b187061702352c1eb16391a8e1a5833f04cd19f60a7819e8cd30e2c55c466382aa0e34184464b85060a1c0568f0e8c8b14c468c4611838e08fa302c04304c20772277c3f90921131626d8f9a88db142468f8497089b0e340d542ed9a2e39b20f6c0491ca904fe0cb8199027d078626d8db681c301ac07e404d809a038448941af867208da070c0e1035e077e03186b0835f0384232808d0eea065c0cc80a3035e008c1d581ec835f0d340da8f730d3e26d4138896c81c31dd423289cd032e066407080031b1e033c27783ff049a077c0da802305da1f8411681af0cc5077e0708003032a363407080030eea27342778d8f07fe0664067824d08ca0d5c0cb834d050206bc0ef86bd0cce19a401141df88ca27343ba80e10006363c1ff8199019e093423681e107ba113451c41af83be07840d740e18eea038423289cd090a122c03480670122023c031806508ba13140558d8f09de0ffc2368228898b0d341ab8281032a1ce438587210e82053c4d0827112d511b60cc80cf049a11940f084c485db27340cc80cf049a13bc232846d13d228e40f0c4d105d9038607083db03c1174e065853283c307842328197033203843ba8fad14a2297c2e98605140606d401187e112fa042c20686a5014619c2302c5d300b21f844be45d380ce018c501805912f913be0cc8261019d13165168a3113f201644bb446d8332033c126844d098a0bb42b08bc2889b1584518442f80c2174a176c0371cf907b635289c3137e10344b641e1809a0f9448941df9462042c4bb41af9786042c4b840e1809a244a03bc03709a23542026c1df137e06bc03b846507561b7c1ea804d01c2344c07f82ed137a0eac36f8199032e008c0d981ed005a02042ee8d171c763e32070c3ab035e1b7c0708053009e25ca070c34d075606bc36f8357050206640cb804d004606cc35b807707aa13ec232854703c101360708077139a0f541d581af0dbe11941ab834d009a01cc037864b050210bc0f0845b046211340168a8c889b268c4fc8a3f142613bc6b9442f89f62cb20f0c64b03c2156451886a3005a3b420f0c9ef03c228fa0f6c9db13f20786015894481c3077c0d789cd00ee01e42328357069a000c055801703c210bc0f686df00de0f540708281023635dc0428f951f921d6c308893a83db11940d781df000602ac0f0804d139a01dc03c8951004e02042ed865703da01b44fd8dbb1bd629520f6c0ab06ae0d344bc811b03da295433e82871ca103860d78003002e01dc03c86df00e601bc08d80e106a60d3418440e1800602ac23289cd0462) (q (ReplayFast.packedGroup 6 0x12bc4ef4e9d840e24f231ec64f0bf209041c5863c9d37004c00381489d3312fc25685829d2f2ef455a8bec9cfb138c2bf45e1805a1782739c0830c023542735c06b02c92c8e35e81dd09be100254eca9d164605dc5814a77801229da732c009000e03d26adc03d014d072e19b81cb013208da522c1531489350e78285a89463350c077c0ef1461350e6ad80ef1e06350a730c4f71aa927961c589e49cb314fc4484e51837a2f426adc0ef14f516de77c8f430b6d03be0fc80ee94bf14146ad49af890226ba4bbc38314be3c6a078c38b03d60e0c35280f1061519161b986448ca30dec32889769573006c00a8ab894830dcc1ae45bf89c2160a10bc4df0a6503ce00d801501e503be2df8217048201ec0778a4110b233de1b985311aa61932520c86b01df085c2df8e5101de01ec4d48e550a7a202c40b836706fa290467b4e5583d60e2c4ff49a983d6173e1c58d0c8b9b0df467b40ef8b7e17341b98341042e0e3c12089a90b9e072472a82231a1a0a04077870715020c4c7b48e0c8b9f085c2df89a90b9a0d041c786e301de173c1348e591a1a14547c0854309ee13fc11d8313013a2a0272cc1eb042d39561c781eb0d4a0c2c68681611c191b8e12086688b9f16fc2e682171ca20dcc2e7834101de26a41c781eb1a1a3e047b48e0d06262a0401c86e293530e3c25b84bd0a862afa2e6c5bf042e09042e68265039206cc72885d1135117360ca8217071e16fc2e685ab19fa394403d85d11a32149c302838f03d626a468680390a8613dc11d46e395a6044c61045cd9ca2173410b85bf0dc60e3c0f58d0d1a0e26a40e480cd1c3625724d4c2411caa0e3c12081eb0cd20ae46868f8113511b8e15786e29cab0e3c0ca89d906b9394610b85bf1c930dac6164e2786be29ba10bce27053a085a722c3851e65389e71385d10b7e39141b986451166389c2df8e4505320dcc32288e49c8b389c462829911f138ee0d981b50471389e7138d429c67150429f88b89c4f16fc1c4836b1e65387e15c830c9c230e24702c36b073d29be1be8a6e965b18643278f1a94970d0c66845bf8b7e2cb2520c319102d16fe53d85bf14962902616c3871e65292e1c3836d1e6517d62fa819a948329041538a4a87370e14196839a94a313ec2614a4194822942535c38d1d99290652085bf06da0e2479945bf90d616fc6168a6b104e37c61c581eb065a37c42fe86590d62170c2c3853d1ea937c619683830342067c06c814d0cd20d4435245bf8b7e30b6616889894df0c641c94a4585721a922dfc86b00f623741b38a4507120cb453788c503d633346f885870fca04cc0cd85f10c9e16fc29e828306860e62666c1eb07123332701c0d90cd137c60aa83b69a4b136c6924a0d9ec2055450686629bd3137c6d44dd786020a026e8c2b906b937361208cf91b6f099c6d9c0431b5713640ed4da9807a076a4f2c5f90c9e27941a8863c9b3b0c7443b4d9b8a26135421e4d8b89aa144c259857e9b0f13641344d778b0e36ca31ec3830c7935ce253857e9ae3012c73b4d6d89aa15fa6b2c00b0026029a6a9c26b04ce351e0218e909a870a74156883a9a7f1204201407b80f633245964d3b808601041714d2f882a308252dca5b0c3134761be8ce093cf0cdc4f34cf1800e050a4d1c371134616f2672cf811ae93346143828300da363263cc383033d31de1b8857b0b7906861c181a0985b0a8c47c4be1807e10225a3c9e50c312cde1b48cb8965f136426a82e8965b0abc153888295f714f406c828495b70ee421b4abf836e06d41414ab981ea3dca548c0631b192a3626f8534950f16bc6b24a85896214d2540c15f02b6008a4f3c2b313cd29ee15682a7106108065658ac104022afa53bc00701ed29ce210849082fb17ec22c817c94df0a3c44c46ef8dde1bc401149e587062792535c899051e23124f2c5f90c9e2792533c38d061525ae159896a93470b9426f89a28b8b19642e24a6381b618ca10bc2171005297e32c85fd0cf9296e32786b094ab018c0534a51855e220c14788ac94971fe41bf886e8baf175c32c4a0d941a0c32522c0bd1131082e1058ac317a608345f64a4194820a3c14a8830948320ec14f886e80f70abc03d8a410c9a33244724a4180f615ec66482af11e128e62e88d1894630abc1568850943f018c03382809403055c79d49e186a20b44133457986de0b24518445586de15e429685b6842f187445c40f18b0e05346d5407b80f60e2c15780f1053a22b20f7c5890c6503c61c2807b842e03c41578a1f0dc61b940f7824101fe0cac19481f30fae28e442885cd00f6280210bca1f055e03c437186e503de0acc0f981f503d6280452088511b3607444f0821681e30abc50f81ef149607bc1208d0d01e20abc50f8195148a1b943718d0d04820a042a184ff08aa26a415a815b062503c61578a1f03de03c4525c9ff102d03c61578a1f0dca1b8c0f78d0d04820a040788d0705660c2c27f8a4094930e0c6d485c2948b16bc28a897494730dbc4f98a38948328042d685af0985115625884a706de11524ffc38313fd28fe571820715f528e66ee80a6946b0acc18441ef855e287c4568295055e287c428832903dd28c612c835c945b07ec55f4a23835601ac0d64a1f86de285e2e4839e942b09cc62149f38072029a48fc91f043a24aa4f0c36f13e5277e2be82e49313) (ReplayFast.packedGroup 6 0x87448d860713ed20fe10386048c0f018c08a86071ab518c610389488c53156427482170abe2a22303c18907cd181627480870b56216a10bc5af0b56085a2cfcdd302263e5a2cac21f125915360238eae89d3021c24684898806116c200444b8ab2295a1aac22506a90b865498591151d08960d984d914a1021e11280870446089c0d9822f09c6272c22589d0844b08944e0422f8b5e16b41d58b3a844b08bc112808704463e8c49c422f810e089c11785af05c2139c2768a7d03d61532227cd6707890b860438227044608bc510805503f20b8427184e514fe28ec2ca85a1005a2a0c5388921087e113c7ce862913590b860438227044608bc5108055078607e42d68483091213a451d802d05c229fc2ca8a83124210fc7ce86310bc6020c6ca844f02de26b2170c02d010e089c1118a2103f216b42d58e7d05c2265c0ba8937010513a60438227044628842d685ab1b02141c7d68a82845f021c2748d810a0e08bc2cf85a30b3229d45138a96845f021c2748d810a0e088c1178a2889d3021c1118a2b124a021c11184e90c0a3e8c54c460580aa021c0fc860505c2181c75d85dd1a2e254a303c17502de260c1838599133518162d685ab1cf913a64928a4309d2059c0bd817502de28dc4c789a50862181a274c925148613a402a81f90c0a20fc7ce46058c62178c0418edb0aba00a44a78a3d131e0b84302483f810e20fc4d283071f4d20fe21f85ad107e37d45234925810e088c22549218b5a37d2225c59f145510be2d6844a810f021c4db41618ac22492043c225010e0584217893888971414225858e885f16ac19685ca82c3021c33d842f12421574306831100a637e42d785ab02c216444b18a0f15150586217892103f227f402980870aae157430683111bf205844b384ff06523e7c302895e92cf16bc2d58c3d12ce283e1308a8c82c316bc2a18161152527f62178087036619ec4fe83a909ca15842d7848d06b6120c5268a6914be35824fec9210c16345c21789530ac228ca4a9c02d1a99248621781f900a6382233dc5ad0b560b6473e442f810e08c44e543559b02140453e855914c105862d6858f087e2482043c087044a08f2043c50f03661364528835514563ea42d785ad1b02130c2178a2f005a27f40a681f90b5a021c2c3858f089e05840ac8a4f02f6254c33d893583461ac2043c9fd00a62964043860d062202040898a4c885f24d421781f9141e3e8c5084a0f8b122482217c1f9141e3e042178a92926b07e42d68347069e16ac2c7843f12423dfc50849219c5e35f21aacfb1044a06cc49584d912420d3c1aa84f906152486528892112363d6449a84f500c207e42d68ed30b1d3d661a783551eb129462d785ad07562942324c6491ba53ece2cf8a68944f13942d685ab1f5508be2d58591045e289c2168e9e94573e8c515410f804e043c040442f8a7e10ba7d8c2250a1608f27d6c5950b3629fc5388fab885a15f27d4c355069e0c227d1c347069e16ac7bfc3990b9528965368599143128762ab8a64845f16642cb8a1c844b08cc112822f144a272a74ec4a70b1d36062d785ad03660ea427284c2944b3a742d78f7f0aae36045124f7f875616bc24685ad06b6120c0d98f7f14be130c2808fa29f4f16645234fa38aae16645494f9f8aae2a227bfc4df09c615742cf8a8a9d3b16bc7bf854904de3e8c74e8d0f1f3d3a7674e856114993a7674e860d0c5e35f421f85610b3238345364fa38ac228627cfc599141d3dfe2ab856114c910be139842e97770db47bf444d84a2354210cc2fb089908361008219041a2eea08cc03b023117162fe85c49baf0d446eb4f95892a0e240d54e7384a208447394d4785b2351a6fcc027040a37e2366c02b0d9935f627a8d7c98e32f0c6388f9385862dea7c8cbbd17a607fc56141c5806e07127c6c48708693e2e03381f699e3004c6784f85819609a27c1cb5f16d22dac10883e515493dfe2e385b899b711ac66d4f1185660cac7884f7986d63cd27b5c5d10c893d1e03686b8999b0cb466646cb80561b2a522c33114893d0e26a8fba924f01cc4934abf86ae0134291834504d5192e0158bc2874b2afc325426d80d609b2091c3a5024536c60308db09e7f004400380d49e7713841e0467d86f619f2772c011000e033a59dc509098525f61ff897c95433b94550811316753cce1b885bc9e530d2419f82e4825304a40a14f1783f6084456e4f0f83663c3a78ac3eb07520eec261496b832a25aa48fc91f0436087c5104f0f836e099a784c52300992c96128824f1649088660b8221158d3c1626a84d905c927861b789e09df31a6c15186a09deb0dc47b585bc9de70ad41aa82b714113b1e0d98ec68ccf3bc4333828d0cc93bc615182990d5d3bbe69d80d49dd703240114ee789be3ba2772c10702162b1a76fc2e905ce0dbc0ec4ecf8c4224424c0c36f13013b3660a856118453b26051811e9d8f06d411b4ec181aa048275fc36f1e1125f626e897c961f00ec17541059d7e04145878101158d0416082810915353afe59d8afd021e2a82756c37b19ad25ce16989729d5713842be411182222c3c0868ac6822304440898a9a9d5301ac0368a34934333f44d0835c9d4309d41388bde9d3f12cc253857c93bf06cc0dc89de852b3a7c14a829905521f9a74fc7250e520a4c39042958ffa0a543f449df8982))) (q (q (ReplayFast.packedGroup 6 0x1a4c2dc8e99061e0acc73d82e28d2712d425f858f06820cfc18645e1842a17821d7c60508e21a4c3708495075d1a4e1a785ca875f008400b816518422e7c34c83af0d25017602e83ab075212d4256851307d501761a7805d125a1c1c33785ca925b3e046228559184101760fc805d01fe3e041d583a9188a30146098ad3005a253461046ff8aae30da02ec6ff069e008400b805d1afe059202ec4ad07560ea41f58fbb00ba07e407f8f8107560ea4118811f125a2f645ea8ac117ae2f7c016894c925b3e041d5892d12b22b1c5628e67159d25667c083ab0d9a176c32b89591b76303a4acc017003a370c49e492d9f020eac5e58bc31cce2f02383c34f0ba11bfe30283768df3172470846e5870a1b9237ac3271a651bc61c38d0c8dcb0c9c75246d18da2315410d8ad48da3083c1088aea8d83312c107821303f6316a35fcf810d821b4234ccf810756304c2058c448ce7083c5e146718aae32aa25dc20f15c90d3e1bb84bb095a1afc2e3834f0a6a3db437a434f8d320dac7c086050d7e12642e3801d0ce6148c0268cef069e3e8c3388f9512fe0bec68646718c0a3e0425a84bf08e219c2339c6731eda1bac30d8cee8d330dac30286bf0932171c25d84ad0ce6032c299861b0cf6065434c461b86b2186a34cc60508e21afc7c085c70d311afe35f86db870a3d32368cf810756301c59c840f181d1b06206840b16811afe7c084b5097e128424984950ce3163c33846ab8196100a33ccf17178519ce00b800319de0d1c1ac865f810e099232ec3630c0a19e4337847b08e2197c32e89bd0ce51a560768a6a8d0f0da437f468581b2334a33ac0bb023901f603e804c8c37021c1334607810e0d641a382668a8b301c60a84431725101e0ba8b5c875f1be40a78684842f084c10b43ad863a2ef21bbc3af097612d425683ad097e0ea42a286e506c61c1c34386070cea0c641bb861b0be6066c05d80bd0de2101c29886be8d0f15143728707097612d42568021002e003c25f801d054a1afc49686ee86ef12ec25a84ad097e0a6c1c98f870da20ddc34a82af05560a9433a86ab0d7e03b40f58d5e8a8b151436086d1065a0a5c3554545896a12ec383836d0d821b4466486db075e008400785450a823cd43438141063e2e02360ccc912b21c1c36d86ab063a12b400781db096a16ac1b685130a1a257c7118c53037a1b024afc50d075e0084007832f054205043608b75132a09040fd82f516f125661c38953865a0d6a382c37d12a51bfe1938e5a875f1c1434383af02661b6a1d7c1310dfe0ebc38342e786d20b9a1d7c3a9075e15ec21d495386be2cb4537494986da3cd2382c6ff08f21c12496c3ad075214c406584068e0b04c438286fe907f02840c9470587520ebc21b42e785660c9c17346e193b2275c67741fd83fa3e42367c3851c091a6641f86718dfa1a643828589183e310c20786328c6f08cc0ed46058c6e252425a84ad07560ea4302466f8b560eb41d7892c8c6f254c00783ad075200743378f6d0c6e100a337c4bb096a254c2a185ab129212b41d58017075a0ea41d7801d0946171c28983e903f208b44af84911b26124c41f80f5050a19bc37086930ce21b3c1be89868cdf0eac337895892bf005c0078d8f0005256629f8c95193e32b46e08c628cdf105433746058c0a0fa24a9c4bb095a0eb41d486fd0dea3db42018d930a6a032c34c861d0cf1253e20a8b50925b0654496494987560ea41f34939885e2e5249bc49308b924c62d585ca89970e1c6af444d89961132496c49509212496159836f1e55247e4e189c50cf6308241fc4b5097e163a33dc49919dd18a61be83928c0f19d403d86da8c0b028c2894603807226622cec4cb1ce50bd617a8e168b2b145428c82868a0f129c258853689d30144015816f042a020a225c57b1e2110be2178b91088a3042217c44308822e721adc3a107320d561b685c885c3084c1078bec842f083c63541618096021c36f8f7a810f0b840b08a5d042e36040438d7106b6286416c8a690b3a164c1aa435b8b36168c1aaca6d09f22982170c35502c20b84530435587be085a170c2e102c228647d98a27042d0b860b0821705c20f7c53042e185c20584043821714da35c416c859114d10b8610b8d8109fe13e40b08a1d14c10896065811c82c315840b0821707c6272a0b0c161042e36042b0835514a613dc2254161844a085c6c081610b5e0ea42d684e51aea13f4170891f0ac2157c0438a7914fa116c753895885c3021c10b8d7105b205846c084fd1396085c6c081610a0e16bc1d485ad09ca35d42aa82e0844b085c0b08d8109fa15844954161842e360411281610ab224ac27b8930844b157c10b8d81010e044c2b08559085e29f45448a0b044a0d6a217c2171b02139c04384f714f2281422d8959004e35bc217435b88b613e41ad8a93004e36c21adce6712bd08961028a0a842f085c11289cb0ac20d6a271c0650c05085e10b89c0885f081408680531d450d6e10b8a4d044a29842178217149a089453083ab0b5e12341ad84830366138c52f867b144910be53485910b3a29b42178a5c842f27142d786291b0613a410b85950abe29e22cac4e9042e18a4302808706b20d1c3188607017609ac2ca803d1a0e07622cac55b0b2918c62d78359069e150c2a485030501181e30283c3010e398c318883f043e) (ReplayFast.packedGroup 6 0x10c41ae81b3136209443614431872e10c40d981b503f910c61cb8ec70d590a8e0768280835f01340d78cfc851f31541278b1e835f06bc106c1f9096e12bc0da81b30a2635520d7c1af0d5a0da414784bd036a00340db84c10366006c71d820d1ada1884067811517de2f245ee8c3b05022cfc16082710d890a3e1b4800d003e0e5c6c286dd095e13042bf81b3189106be1b481b5001a007c0d986ad046e06bc6c286890dba12f425781330a6a2db20d7c1b5036606ba106c4bd0c4213040d98b1317de2f244e78d6d0d660b0461d4201836e06e41b58f0f1e120d720ffc53106e63c3a0f1c1b5002a007c0dc8a6702c90706106820117b607fc5e3417d813e3b1a086c37d0c32193c67086fa81e7053c0be402f81fe12f425781b5001a06e40d9801b005e07040798571021a0a8c18481e305ca0ba41b88369019e06045838b0b0a6a2c4c12889d083c707040f182a3037206d418586b3051e3da470a428f851e03fc55c428f851e1b12151c1e301e615c40e081b3070a3ca436a82a30d65078e07981c1005e03fc00681b30036033c58382c11615043608681c11d8d03ce0178431070a0e341c580ff01e606d4006801b019e2c240f18afc886313ac0e0810d03f200bc07f84af001a06dc26081b30036033c4a18b0712822c2c7038433086210b457f8b0d160239fa219c02f01fe003400d84eb019e25040db84c1095e250c08681c1037206d4184835d1c0e2c2c58481b3160e2c442198aff057e05e466386810af61a22219c2df086616145868181006e134454d8ecf1ba513ae01780ff001a006c0678b1483c7199c13886c6838303fc006801b005e0434194832d0662033c006801f02822bfc0e081e302660a8c34141e385461b520e0c6b3026619fa086c10d055a1a6a086c02f036e06e414f810d1286250415186a1070a0d741b686ac821b03fc006801b019d00be05e82ad01fe1a6c0178329065a1acc35a810d03c6070455c41e3855a1a6c017832d1de21ad20e0cf690e0a1aea086c0ff0716199a017c02f053a1aba017c1b312da2ef401781b517a626e44dd82ad097a12dc25784c1037209bc1c5860f021a182c69581c11aa22fbc2678bf30b6a14d2086cdc903c62f9c275810d17da0f74561496d897a12dc25784c1037206cc18a80bd13b225b41c5896f0d6a14d418c85ab0d660dc430782e50b62275a4b7c4bd095e0e641b6853492db02f418a81b5037225b43478f69071a3854185496d817a1abc06d80ff033a03cc4b6896f1de21ad41c28cfd06da1b0a4ecc0bd062a03fc0da81b913b20c2c1c2838b0cce1ad24ecc0bd062a276425b84c10b1e161c0da81b90cc61a3c0ac8b1d14c61aba4ecc0bd0cfe0c54006801f037206cc4e8831f0d660da4171814318ee1b0a4e8c67f06461ad24e7c253049e2f224e5c33f061127260fc833a938b2ef40fd8bd2813302640e48236938715ec745461b89f637ea262c2b30cde16b4043861b098a0b924e0c3891e99165e5fa8beb0b2e2fb24dbc4950941069e1c780ed034d26ce1be83230bef3c6c2fb83a8896b090425a47078482348c25ac28119f212d413246ed810e186c4d987070426272a0bec37b02fa067a0f3c02b03fe014c37681e684bf096412f835c935b00ac0898fae8ad713e42b584c29357026c0478022934b08146dd49a1805a014c7cc499b815a0104007414b89fe346428a814a8c13013c30449998a2a14042614997983e2d0c0848ad0931f01144be83c109c216f228bc51701620fda007c00f19b926060078980930f003c77a4983801e278a4b3c00f1341258e0078a808c1f003c307495f801e26aa1d2c00f074904fe007813e92b3003c7cd44c5801e131209dc00f027524b60078f2684db003c136491f801e38f248ec00f1b1115de00785768297003c0a544c3801e130a011c00f0045246e2e48a3081a3042406848b7808e39ea31bc03d0c6d20f66fb830c8f3b042c07147078b5e16ac37fc4d30a6518862698534821f251c310810e8d9b014c36646fd810e084c10f89168def16b42d584e11f551b860438359091a0d1c2d584031f8d1afe0fd821112351a6629f8541116d1a4e27c858e8cf7003c1358267015a34a2337c00f071609041598ced13b6066455f8d3b00463aa448e466d80961d6c7478e7689bb14e426e84028cbb003c0618eea8c532e3c561816916c5046608c81408c0b18143cf83190f39181618f8323107912fe0998840896b003c26f8f9a895b003c09f800286ef002c6d6434f83260bc40c6415582aa2b2c1028bda82ab087c1038ac0801f003c1bb4021888e302200ec38d02aa0cac752401781da3d82007c00f08f61812007c3770c0a247c1a783770c0a003c00b801d08ea12b433780f5004112b620a86fc869f0ddc007834f0cba19b21d5c38f1df50ea61b1862880431afc37b400f801e0ea430283e51f020d3c010891f0b9616ac33d89cf0aaa27221d4c34f0ba2008600780a31f0212d425685130dfe3112007c00f01fe0eac1d4802107d50ebe563805d97d205d45b34021869e3e0425a84ad07560ea42e88513188a30146098ad318421a640fc84ed005a35aa007c05d096a008400b84bf0c0a11c41d785ab0cde05942c7800f0cf60d4c1a6830c801f0ebc02e84a1090a12d425f860508e2163c01080170cde05942d583ab07520fac23a800f0286)) (q (ReplayFast.packedGroup 6 0x38e13e82b1089a30f2068c05917c606d401985e1186a0f7c6158055005601e4024812505f601c45fa80230d9602a42ee85db0bca34ac2f48c1f0b3a2d0c4cb840d01a2038c25282911aa116760da899b162e2a7c75941bf80b22f3a085c05917c5040e272854c80671b143648c1f00662d0c02d8b71021610341e189d307c60f7c5688c2b0052177c0bb8be300fe17742ed8d2b1aae0f1c1e284a5085e01c417d867f17ea2f3c1078e9480672dc4019806b00c601bc0368b9d15a230445f18029040a040c0df4033837e0f546088033179e0f8c56889d30cfe2f8c5b88177005208140298ee3010500ce60f8033037f0f7c615403380b22f8c2338b710b3a00cc1f183d515a23044108811302ee3b844a685dd188634ac731827d0456331c5fa870f052206fa2cec4fd036a00cc26b80ff07be30ac1f183d515a20484608821102ee01544a6859d12ae310c61e8c470a2a25f41ff85770a6501663668ad100b2304460f856107ba30d2366c6cd180613440fd8c1f02262682366c6c500b21b261ea8c1080b31b2402c8ad08d93307c01586c509ea01840fd8e670226310c36684f70bba176c6958657089a07944998c3c8d8b30d42f0c561183d016660f80590ac230d202cc1fb00b22d0c3628b171bb2187c73685e08d8b07ec01885e187c6300a087c10f0bc22c5c4cd8b708d77120423f8d3d13da2b6a16cc2d91d2119260168648800b00b400282ed0bba020a359c2fb05de04ba262c197125a2afa15dc38b1ee6090414081f30d660aec35786690d762afc1ae836b098a29ac7b087ab10a626cc43444c587163dcc12086af0cd21b143f8838b1ee6090414081f30576348c26286af0cd21b2200dc01b1f0d1b264238b471c4d1b161c58f7304820a040f982bb0d661aec55f835d06d61abc33488528d770904334838b1ee61abc065885a8d6f054c48f46b3871609041408d230b5a16bc6838ce4842f085c5e142bb87160d0415c82bb125a1c1a357c38b04820a040f985ab06e61abc49681971ba11abe1b985ab0716090455f8d350e0d13161b784c48d2f2df40b48ae68d031a04026425f810e097a237c46f13851a4604388b68d1f06544fd46898692375a342c0531bf119fe0438eb48cef021c4aa4665810e39ea2b5c053134906e60dc856a89c700ec271463b86d6391a31bc3850de9112e1b8844a838b13440e2417d869605f22fbc0871d11145e1fe85168ba7136431b422f836a08ba290c5290a4115e604389dc8adf021c48b44af810e27aa218c3531de50a660438578842b08543ae42939b0239e20dbc08712e505f61ac895e821b0aec2b7401b93ca186200ac17d036e06e400d801506d63c3c291804d021a07fc25e426388622d541388c68821b1b4c257829d0ced005600d817d0366098c787826906e61b9c08686d3053219dc065801484c7006c0be82630ba607fc14945d38a4601340db81b9052612f62d58a4085270a6c369426382fa12f437382630a4601340db81b90b560a4a25ec17d036e06cc132817d06e61b9a257c36b095d12de0db81b90b560dcc7878523009a0a4e0ff835c803712f425b81b5036e0e2c2a18282802b003400a801f00361bba0bec1af0d6a05f434d82a90526199435781af0d6a1a6c36183630d1e06d419085b58d8a3e1a1b0c1b5036e0a0c140853d0d0905f62da817d035e1ad40db8329005e0d8433285d30cd21b0c06c868f06f6335c7c345d386521acc0d786b506c205f43578379072618642fc864f0e0a1aec7b4868f034209d42e1417d862a174c33f802f02fa19922e9c323035e1ad2257c4bd095e06dc0d982650ba63c3a275c47b093907fe1c6838b097a12dc2a181b5002a006c07e81ff05bf3a8416f41ff840213ac0ff86c8898311ec25142e383f6084c63342018b560e1410081ae85bf2cd41398b4085533be4154829f0d69078e1b8896a821b078c086846b0e01043608685f703c61a2419184c105be277c20c837d09260d8c1c982e30c311306257800d003e130431d42df868e0d142fb81e309261bcc380841905be1242086c37d062a0d8c08683928c7715fc0a08cdb0e0117de23981e285c7364c35b869683c70df426084b70b1e06d40dc85f7062a0c64187830b029a078c19f838d05c61a4436c8f1b0c7631e2171c1b903660b8a2fbc37d0bee1c0a36ec37d0bed0b7e006801f07722b6c7c682df02811b1630c85f90c9e1b12171c2e3027a277a363ceff09391b160d08afb0b851b0e0da81b7071e0a8a1b0c35f06c21aca333c3e9046a0f9a2dacec7035e028c2da82af054a19922dac66b054e1ad2275c4eb0d5e0a9436344eb85220a6c35a41af870a06ba218c27504e62d2a0d7c1af0b560d1c50b81af0b56120c2c08700835f06bc1b68431064e0e6221ec0a31d8d10c60d7800d003600540db81b906da0d7400180d5009a148c2de848f095e13044bc8582835f06bc21884eb0d861b141b4843d0cce16d4344443d886213ac36283690cce12bc0da84c10366062419c857f0d5a1c0421e83e31aa91b1636181af036e06e41ae81b30d0309444d84667801a007c0c3814089d713ac0d981b50d8207e425b84af0a2516d60d985b50db913ae21881af0d5a38ec291800d00361bcc05183e3019e1022218c1af086213aa2dac133086513ae0d986c304a22f42219c25116bd10c60d781b70372) (ReplayFast.packedGroup 6 0x1cc4785878488670f0c39887850f0e27043b883630646173429f877c87870f0c3af854b0ef91066159832901e10f0e20c83c30ee110663c38efd0b8e1e12209c5b71ca1102e2e38f0287870aac15287411caa1d421dac3bd1ec906b61ba81ac871f1114644437586ea0394011437581d23d7a1b0c5710c990c462c4831f0b4d0c062e3864480ff124c03f42e38a7e104a154cee51ec909b62e384a2849f02840c6422d84ae06da115c38b03d60a0c2da8351062a03c2113c52501a1085624a810f821e06aa106c38b065a3d5a100c247017107fe1a48cfe83cb303c2208c2683c303b414241cf822a27ca0dfc2130385003600686ae836b003426241b3801a266a0d7c00d135505460068998829700340a54147801a19ba09dc00d0cf5048e006865c801f00340074119801a261a089c00d1e29043e00689628217003409d4109801a24b2083c00d04d9038e006857681a300342614023801a008a05fc25f03b100be02582d8801b0834006401f84222b8a00ac20515b100360838015017e1b9c0d984b70d6a1a042d581ff19fa06bc017866b0d6a003400f81b3087a0cc419486830daa0dd40a0813308662dcc2d98b6c817f041c07180d1017d041e06881ae81c71ab407182010d41038e071868a802b0a9400a40e381a21a6c146869f07160d82068c24d002902fe34d86a105520a3433086c30d3d02a61718bd081071624002407f883211ac22f4059871e12f202bc4711b4d014e2c48f1b08d2350a028c1cf1305013e0398d1e800b001436240498b620782019c2b91ea100c625c8536800b00145f181bf00622b44054803316e23ac40274033983e012427b8c4300622b441ee8c11000a2f8c0198c03081632147e7862a809301247be404f97ea012476180d0809300c4568800500922f8a018c04f17ea00145f1805100622f3c26c82310ad635646214051800a2f8c0df860d0622182c68b800517c6013c5fa803318063ac41188b711276311c6a38685162d013e0028be300a600cc601802d041200c45e7804f0c16183468b83111222020c615816702ea05bc5b88b9d024a051c6da8c46809f00145f182090066300c016804f0c3e189c2f1891118560f647348c10809f00145f1820900a600cc601802d00a2129426481e5009e30f2028c033076a300a027c26f000a2f8c1588a148063042c002c033180600141138bcf009e01445b88033180600141168ad1005a08ac5fa8227179e07e40da860909d22d0c5ce899b00622c5a028c033180600141168ad104562fd41138bcf00ae085201dc0750cc9001601d805700a22fd4568800516e200cc6018215179e136454a4057983e044c568405180762b4417d8b9d00a200cc6018057000a2dc401a807f0bba345c49d8f43188d015e01d8ad1000a2dc40ba816917ea0bec5ce403b8066300c0028b71006a274c2fb8bcf0076015c5a18b170066300c12780bf0bce188c4a340579cc6310c2ac8c1e807700cc60189d30bee2f3c26880670d720e2c0028b71007200ec7318277022a0e941ee80a718220f940a98c2b173a017c02c403b968600ec02b83dd1821015e5ce80570066300c4e985f7179e13440028b7107860164054c3e51855016621781228077274c2fb8bcf000a2dc417d8bf50066300c1078e80800b06d401989d313aa001421f805915a20f94033803b07ba30ac35c838b085e04940c084e311120c04011826d035a091c23f835d023238b406b40598066300c4e98079005a01645ce805101522f3c75886911d862fd40368c4702de265c2668ed900fd02a61088005183e01645ce80510066300c016843f01522d0c7318c43022625347058c10815300cc601802d0212251202cc005087e13f403880591a3e304202cc9d300e21a445e782fb17ea086c0198c03183e00b403c81b500aa043c4cb8944809f0bb42ee4005983e00cc60180051d622f3c268803705f62e740278ad107ba304402f8059168610341e28bc50c55016673185591885013e60f8033180600147588bcf09a200dc17d8b9d00a208442cf400580b22b445fa81b50066300c4e980a918220f6403a8c2b183e1a4410d817b179e013c0188113162e3adc4cd85db173a17b4028800502a1013e0198c0309a22b440bd8b43009e1922054c05915a201545fa89d3043602a40368e630d22310c5e784ed135a307a054cbf500b22b4410d8b4315a201540198c03005a307c4cb840d089e020202cc1b500ce00ec35c826f00b2049427183dd004603fc0738c1f182202a45a1805b081a379c1e2405980ce1ae4137838b13a617dc5e7803b17ea06d40198c03173a0c3415c802301520f7460f8c1100be01645a180ad162e083c0184059881a0f1431685eb0f3900ce2f08c3500660f8c5684049846606fa019c5e1186a1b2401985e1186a01645e78eb117ea274c02480e3173a19dc5f1820907be30ac0bd81b3020e2d0c4cd8b171dc63b6a083c059179e178461a89d3006601240718b9d0cee2f8c1ef8c2b1d622fd4104817b125e041c76e860c81c700cc2f08c3507be30ac02c8bcf1d622fd40bd8079029a06440718c1108c210bc6858be3044e086c3d340e38bc20f5461a40d18b42311a02cc5e1186a1b2410885e1186a0f7c6158055078600ac02c8be301a22e742178171010617742ed8d2b1aae38041e284ed1886038c5a1840d183d))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c47a813308d2174470685890b7232ec69c8b8c81e31b8c45685d113dd02ee07886e311060db479a80ba81e3163407880bb0dc6205c68086748b1b03c405d86e30b1a340420c87ce81e302ec37180f1102e0db44058e450fde0cbc1b240f1817616344a486e3119a03c442881bd0dc6214428685d117a22ad461b40f18dc60cc407888f711d5163605d89490de90d960de831d0a1a3a5a05dc3650ff202ec3718cc9110502ee3db88771cb2170c1b381330ca619642f985fd0336068405d8f5a86cb0d942c682a10fdd16362c6836d1c8919d6148880286cb1634664858d11c637c41b282a110890d966f887a905420d941c1813310be338466a865301b217cc33a819a8f530a843d448e38b1a0db47228867854222da3ecc291114116362c686e311c6205c20c87d88deb1b8c471458d8dc6219c3eb88170ba21bbc47188eb0a7e33546228a4901b23424683814d0cd205f42c686f491c70a444564867902e1f5c4bb88f48dc7238c15286e3002e03b43db8a6b13662252371c8e3054a0d8c3fc886710ee1064371486792221edc18b886692231b8c198889101e223de66a83511c05238e152829b10dd23561248d0e91970dc451c48b7852220ea440c52b0231219e72c85cc8deb0e2c37a485b9bc60c4a429c5891e0e254240ac715102a239414d88b30556026442c4815902a23923fec8e50e2a1ff440e8017108f0a6c4594815854a222a3fec8e50e2a0a94445829b116602643fe47ff90a20a5c45647d98fb2220a3fec00d01b23354155885e8dc70a94155883082733d9c69b409983d62914371833101d6039c04c8022826b04d409c80228fb70aac14d883a8fb30a943e7c2a110a1037e06f87bf01ba1e323e4c5c709411ef614d82910f5d17662ec8f368f631c7415387b68f4303b400647158e2a1f623bec2b305d51c563ed87150ea2171c3be47518b8e3bf238ac7150ea21f3a3c8c2a5055e1c323a0c2a50f151c5638a87bd05361f3a30fc61f0e251c563a087150f9d1d063c887410f9d1e466678e550f211e7660b821d17d114b609081b50a591e4e60b855d18311e1e1b985bd18ee354a3c2c559186114b62d9810889ab0dcc29684d50b791bf637e833a8b6709041c585b28efb152434f8c448ee30fc427d83e88c0b181418e87c88ed33a4c5cf475f85360a5c3cf469f8a821a7a3aec61d0fbd1d4615287b08e830aac3d04715855e1c52398c57b13451c6e1948a348e1f0c9c715468f84463c6232fc36f0482197c347470785fe020a15dc0d905751c0e05181208e0334743a646fd871635ea37dc0e701d6008a37ac1eb1c6a19a2379c0d900191bbe19d8bf704eb181418d87c884e309c413a82731691192632483f683a704242db826b04d2091448e81d301a1192628f835c898f14fc3ff427198c609c45a840bf89be02fa16ec55f0c910b3e16e82ce837f131c0df4215871a08520e7c063039d00ee36f803a8d43388c1208387157e0dac35046eb8c0e25d20a3c36f028d1b9e286884a8d5b01343568abe8db31dd465846238c46317c1028aee8c47086c31146d5807e0f02369cc17040e2f62361c36b1c891796361854689e703442db85e483cf13cc0f346cd843e0814633466f848207d433782f48d9713f41f546c995ee2ecc0b48b8a87970f2c28946c5923a0992361c24513691ad61c284c285830b047c946af8a4e3bda356c5230dd51a860db82648d3f14fc3df469b82de2eba348c4d31b0d0f2e1e584f908c11a2e105862507dd1a161f783e909ae3562341c55718351a0600c81408cff051472f441f8b160342086c41f021919ee1f483ef008a14441e0403382ba00ca086c58b021904ee48e813a81c7143c07146719b6e09aa337c5ad0a52181a335c1c91a5919966d28aa5158605e45644661894e2cca104cbe9158e08245ec465d8c9219c465246498aa6157465340df81b6037c3c9462d8dfa24aa313cb8315e605a45d7462384062b8a30fc7d10c3a1e3a2fac61f0bea204230fc0dd01be1ff2304c3e7007e0fba2fac0db114d016612080588bdb065c53945eb883e14a22f0c5e1018a008a2f4c71902661da22f3c3ef07d2135c1e045e5848a09aa2f1c0b507ed058e0b1815d004514be15983128a5314bc29480d08bc3178401143ed9b5635c41f642cf810e0b3a080caf716a6040459445e1923a38da2edc01908423bda2d9c2b90979167e30e88de8b3b0d2c511891c803f007c62844c5878606ec26485c7098a0a9c44a44c5837613242e384c51c460f0c19682ad10cd13160dd84c90b8e0f0c14e88c0806312ac018444f897212c42c741bb898a06ea163c3b908ea0fa20ddc5e10bb613241e1844f1e161f542ce85b30b3e0dcc326853112ba15c467c81bb038e02ec465836702660c7c2fa82c68bc3131447145218a4203422efc2b90625176e1e182af11e9113e22788148b6f14b429380d08b6b3834141459f854e167a2d9c2af055a213a2d3c2ad054e20ba2cfc2af1101167614e82af115515de6e68e4d1c9e13f4378456b895638a2282c477093913b6190884289d30ef420444c987860abc15682a7053a23dc43488971c92230a262c2af0785130e2d68d34896f38740b244a5870e0dac1208ddb1c4511ae09988d4889f1874474443f87ce14144bd443d85662832219c38d042a02b46f943c3878610cc38d43c38786) (q (ReplayFast.packedGroup 6 0x262228fc0050b26310228ccc230886302a0fbc5ab06e225ac1c68495032a0acc25c84b10a32147c2c78f3318ee12446d78425061a14bc009832903ed19061b189bc8c7b01cc03283ea8b6f084c108892a89db0fbc27683ea8b5f30dc2b08c208b5b30dc2ae8c3e89db11d475e44778012001c2db80fc883b05f4143428f89a6386a129c8f311f211d463642518b5a16bc068410b89b23ed204cc28f04a2094c58c409397d62b0c5c7819102e21c52006c2a5001902260378e0e804310bc0108004801b00340498705121e225c7858319104a0ea414d80890c31024e00688dd001a024c43a829b113e026415588428127172c43c89b706fa3c6c32c85fd0b12234c4068647067a228c319831506420aea044c63d11850036044809300ee042c23b8f25001a0a6c44d410b80ee3c2c20e88090536227c085809909d9107603b8f0b083a162440386f30c65107614d889c86bf119c429400d80ee11dc20e800c812719041af83190e0a024c321810b875218f430c409386320d7c67d8820801b003437d80eb012606d408546438d321732320cf0b00ed0226320887510e60df478d86590bfa01dc23b88711b261fcc0d080d9083a0222320c35f06321c1467d888e8c2f0ee44bc85b1086916862d086d90eea31fc2cd8cc08b4315c430b87751966168464046138ed60c643b943118b120e0c7a2403180621092181c54106050b1618886410c86193c30982c50b81197e120836f0cbe014413248a19c1e0f9a44ac36d0482391467b475d8eba1e5a181c53f114d07fe18181fe91230a7415382ad1051220e032816491031f4c43bc133119121be2988e8c90cf07ac3d3434f80ca047a085c2410716003425e80e701d6042c1a748318656051a371c38b1ea907861b481e08607248418145b7818e1b8a2d9c1970b6501660ca8058818b03142db46af8b561aba345c1f90d150c0e1a883028bb7065c2ed46ed868e1bb223cc0a108f20ee441883e90c360fc242fcb2517851dc63b8851307e1175e2eb86b0898f150426346758cea064a41fc0a10cea20fa428c11f03660482423c33f149520f66f2831285c70e0c171441d82a61072115c53d045520c605083b9139a0fa41e6810a903b0a943fb48178e0a1d223ffcbb11946110c64b431d863a16921adc32f06b50cde05c87fe83970cdc15981eb148a28040e5802301ce259240ac59917d1200e15282a10e751d061c581f30a5d091e3a0878e8173091c07383f5018602e23ffc0bb023e048407581228ffb00147068c268ff3129c25488808fb733142a147d99ac639aa3ebc2ab05421d223e7c2ab05421eba3d4c1cf17c11e8601e8b0e8d9b1b3451f47698a7e239a383cbaf088e324a37ac067014d14461098c168a1f143c28880d08a03382c28082848ddf323c2238ba68a030a046848d070a0205f2371c24106de3772354cf690375037e06f8eec880f101c55e4089823e047404481228ceb06cc0c8466b823a3c34090465b8142048232bc2a50f59194e2fa875684b3096412b84088c6f0dac1cd45ff896635ca2f9c0bd10e113a60748375024613a22dbc2431c6d149601c8b208987054c70f410f871a043a22acc25159a05dc5b643b380d634c4070430996d22d5c0b88aa485cb01cc0b2423980121aa205dc097011a008a03bc0bb00ee17cc05d8f6b00ed03c641e830880ef03c405d8239199201da11cc5ab001a33b407581b480ef14940b385d101e202ec03b87db0ffd01de4eb83b308aa0acc1b9824d0b5607e40e3832917a238ac172857503da301403b85ff0cae130c1a5898103e2388427c8238898707e41b9826704ca16dc06384e703e2035c3b48be481e302ec07887a1017618dc07883870482003407581b506e616cc26181d303ea27fc40e40f18c6e0e1405d852506e6194c7b483991c8a0c5432d88c1107622e42c484690a1a03c232dc0bb0c6e194c7b483731c8a0e141cc852507020c5442c85c31209194e459881d0a9623fa31bc637017614940b38373001a039c07585d1036a1bbc2d981090cd6008a31bc84711c916360c882db0319055e0ab815302111496292858d017617ce29880cb04d2193473a83a30241163605d852506e63cd438a452581763dac3fe40c98192048223ecf3f01aa042c32d443d8682272a20ec2b9026e107219eca5b0751092e2f68122822f3684738811683c30c9c1598f050a262a5427c863681e3350c682409f813e33a205dc6e3017603c4441836d071222440f0832f002e391429f8549087a2fc46ce883083c303c405d86e311060db40f08cb90d2a069c383889483c303c405d86e311061edc437838106da3da472288950be620c2078c0f1199203c41b880bb0b5607840b38815119614944b58f61002e092a0f0c0bb0dea03b437180f10fae29ac47a88eb0a7e17440f0858908d20ecc7068a1283c323d43eb85d108d20ecc23e8cb681e307844a480bb03c2005c07841e183c202ec19e80ed034e057c0ad812302390cf62c680bb0a920db47b48e45067a1f2c45088d9108a0e042f9c3250b871434029433d86da0cf47198bcb037a22da0f0c0bb0b1a0e241b681950b8632e407681a70d120bec7228a8703c2216419e8e610a85170e38a858d0fb2152418f8e3317e20cb4433458d8dc623342c6833b06ca21422c6c6e30fae233405d80f101da07ac3348a6b03c2) (ReplayFast.packedGroup 6 0x17e609988728be716241e142698cda09a22e0c58908d23d12162c31f08d2162416245878b1206ea03fc3830bf2193c63c85c11e5e05342c3807f037517662f9876686130c2438a45d795562a8c553863f156115de6678016882701ec0f8439b86d615da0d3c1a7024107c62eb81f10bb21e24307875306da1dac1cd84130e85183e2eb81f10d9d17662eb81f10d0d175e00e8773075218643278d1d0efd07c62e885d703e21d843998df10b921e042ec82410f0e36643bc45d98e860a843a941f18bae07c439945d78b521dcc1b1801d0bb21624354436986d21c3a2d4c3890b520d6c38e45a999921dac18f85d70efe341432a85d51ed20f0c23485a90a1a0d543a145d78b121b62028c1b500a117161b38363119902de05b835c8af30e440064355865a0e841aa8e448adf0cb435243b187721aaa1d6c5590aa630621cbcb930ac22e5a1b2cc3d05eb154c30942f387c61682076c4ab1d39007e07683871e9a333c00f858705ea0d9417e82f30502036405583970de20eb431982a10fe10eb631987fa872f0e1c27f8e0d1a0e342479e8251072e183a140c28111aa0a121b2c38701da0e641a18e2305ea3d3400f83651c1a0a0c0fa858f095615ac28982dc86cb015c07642f581da007c1c38e4506863d0402b8e0c8547094430741bd88f6196c05081a7907e047a0cdc2e1177903b603b80ed10d60cb40f5801f0b0e0e1c72283b70686053433482a301b224d4413418b8af208142b740ed999201dc46e801f0b0e0e1c0cd834306d622640de818b075a0bf407682810506209c06c853d070617140d0418b83360dac0fc80771992237400f8ab5174239c40aa830705fa062c3f2831b0c51066e0fc80771992237400f83871e6a0e643f282fd05fe0bcc09981a7104e066c04382f502aa0ec46a48e7085eb13646f2419b83f223741b385871aaa13e47268dcd1132273c2eb819a803f007c03b8365065a21ac664838710f222641b5824111360bd200fc3871e9a333c1b2832f065a007c3d587f112ee015c434401f86ca333c1c38f4d065e007c33746ed8b86236a337c0570756229c4bb82a1112d0eae15087b8803f0d941c3801f065a33241b582f5836a0bd46868e531a0e35546d4815485eb090433786ed05e90d3e09988d6803f03ac1a783aa802b007c0fd801481db0e2c0768e4105f60a8a2e1c3830b850eae0f980eb10b50d9644f889d19720d0c78080d907160d04186814d07560db4711820d19920d940d187f1114f0a843fd436591260d94430489f913a32e41a18f0101b20e2c1a0830d029a0eac1b68cc9101a234c0d1c1a31e5922761c58cc919720d041b6830b03d607d413e889f1139228e1708228913f047c6848d071ca607542bf83e10b41227665c834106da0e2c44e8ccf061a207c29e814d1491227665c836d120d226e1c58f1c90b70e2c42d488f855623e237cc17917cd089e29582268d2b0ca449240178df201dc47c86d700ee1be434a890f002e01dc47c89b30fc91be61c4895300ee1be444c8879854221aa37cc0770df1156e59588791906156c63e4879965621e42aa8c7a90f3154459548758a7e150441b48358a361012321c40d1cae190a217c849053620d2079c42f01e5214e6138acf02e22e6a421cb9b184e05cc5f848258872392c2de477d8fd220cc2a5884a86df0dbc3be482198262f946108e671889201e40387d4901311042218bb6900f0a6c3e147db97321f6c56647f3885a3cea3edc16916d91f2e5cd816916dd13363e58bcd099a2efa3e5c4d1099e30023e0c17b17290c2618487c102d205dc5ca47c1959205b4559477587aa01cc7b246258c4a3d1c1f747378a8214fc45741a986ea06a2379cd3f093917661be85d88db33da41e146d785362312309c55f195903a621d861300ae3e540ad87e101ca085407483a50dad03a63f080e5017603a44e084e902460ef413384031bf60fcc31083ea8daf0a4444346ad808a0482309c7e101ca3e54309815b0175198e726897a8c271f840748f950242056c084443b874a101c4e08ccf117d101e7858ccf1ed20e943e088a9136622f21d2c4950b010d5e44c80770ea50d1664f8e0d19450c9e22482510921099e2538a8482eb18a4559817516ad07a60f4840702f605e455141e9956e2e8c0bb8b5883bf061c6e741d59a4e1f6a055c0ab068a3912055c613032e0d140ca838701561bec07581df00060e64020804502461c540e8816503aa0c9c17d81e91ee212fa0eacf89009907464c2891302d22672055c345070e0e6402685230c260d5c0cb8345070e02ac3568abf04ce03340e78d47095a0e9403681d503a2356403e41d5957e0334026852306ae0d141338197091637346b8814103d210ec0ea84bf0f490756026855d132902ae0268523064e344c003806d00c63b940ea89150156256c39b41e9922a07a400384ac8cbb000c256864786ae0d14026852304ce1b5a309c345070e39720f4c9151b5607a4494820712310a3603b87e4803b1974323801d0e3a0c6403d87ca803b00740778612803b197403d83210e860c5400e873308321d840f8c54b0efd0076159801d1ed2198c4f381f10ec20a346e5894b0ea5197607787728c8f0c8c18f88cd0c8e01ec3b94647864601dc1294643881a105a028c36f06ba259c02880c70c850b7616e865d0ab2158465e46438682))) (q (q (ReplayFast.packedGroup 6 0x14246fd8509026e3c84791840508be0fcc20f413780ea02b423680fc8077142401d815d1bf500ee02586df001e3af4043850900ea008c0568e191bf6114c22b84ee801f0634043804b0dbe0f5c0ef842b00760794007403b83be10ac043804b0dbe0ee40c683d302c2088c27283d70076079c13e827b04ee0b3c0ee81a7026e05ec38a41a78dbe01d401186fb016a07c40da849082f7049c12f855b034e05ea0f3c075010e012c36f81df085606341e983d703ca03dc07e8d93002d079605680b5092206d409081f083bf058411183d707a60ee40b5418d87ae044407f804b0dbe142403a84e5010e0634056802303be26340f28dd50bde347a0f2c4210846022429041df81fe36420dac50900ea124c68f418d87ae2a820bac0651bfa05920b5c1930cca1c52071c0e302d605d2094c06b1239024e0c6830880671f2c567400d801a028403b800d06e616ac019812903d206d412087870a46013437e80930b62077c36383e31865077e0f38032812700cc0498076836b01dc019847500ee15240f48129006638940068d931d06074c1f184d50a262a5427c84370d8e22240ef830e82af15240e9412980ee00cc2e3809388ea128a019c0770db601dc1b985ab036a1274242809303d200cc12086fd03a613542898a9509f21b8a019c1e9012601dc0da849d0926364c0ab8715001a01e40e984d507ba144c27c80050066079442b8297055622aa019c129006507a6051800c812700340518077001a055c68386d5036a12742498e53012633c4450409380ee055c38a8d93093a124c04941b582ae01dc00683730b5611c404680a307ca06d40f441ed98fa156463541e98e2a074c7068549000a090437e81e917da33b413a41e98ac220520e9c63f0c1d05fe2b08c1c821304243624157801a01dc79283e110dd031e05a811c812701dc2518e830b8e10dc04982ab10c625dc3f54093909a23bc40983250b8500ce1818699098e19f42fd845908d20c8c0bf400d80ee00340498033018e3a12071c1e90d2e05b40b88aa8818f003404983f109aa1dc406380330cda15cc4b840c7801a024c0ab819103a600cc1f884d506e607b407184b9096213cc7b280c71d89038e1f8823b01c610d211dc41b0a1d07b663b857b038e252c29384350ada07b20d3c55f0ab22ee40b98cb48307157c2ac8c8282f717140bd869a82af024c0e981570306069a0e9c0331c4a01da0abc0770126364c0068b1b00e60fa2019c00d01260fc411d80330c36047a09dc6270c4605b40bb8aba8067024c03b8493093600341f884d5047613ec1e684730a2621bc2d5813b0bb600cc15c84b9048a051433689e88277024c03b8493093600341f884d50a26364c1b9810903a6046c0ab810d0b6204ea11dc00d07d2024e049811e842b14243654093812603ac29641e788ea01da049c07708ea024a094c4c7029e1a62049c00d10de01dc1b985ab0126041c09481e7042a16f42dc85230a4e126402683f70242124412d84bd0ada015c2124215801a024c09481e701fa01bc1f584d50d4e038403b82150b06158c2b38312842b0fac2388e3f0a5d04a609481e781820482094c093020e08e407080fd0d4e01bc1c28129001a0fac1a6807703ce11ec2ba807709aa0d34006886f0b56050c34a851308e212c421283f70922126416c842e83cf01dc00683eb09aa21bc2d585831d723d9c2b283f70a2612440fc84990a922082094c00d07d613541a6834910de01dc1b9824d177616f42dc849902421abc130821508f604a417581e6842b08dc6f2830e83cf0be423d8715067607e423882150bae13340028b6103ce2d7a10ac08308d5041e00c801301f9024e03b80e50242031c10a400d801a08ec2168106801b00340e48093023d08fe5758b7f02ee31d20f6c50f047d072603b85c70741024e049810782420dcc065898e812701dc6c9800d012631dc2bd852708ee041c4a58611056e143a083c09318ee00342bd83730b560484291804d0182116c12d8f291d52259a049c077001a07b46c98373039235c4079812101961c54712866504ea041c04940f3818e03ca0e4c077001a07b46c983730392031c0ab41ed8cea04820e4c0771b2600341b981210182032c38a849d0cca12140f681410b7a004c093826104b603f425e827b046d0036006812082af0724079cd2d04710036063811f001a16cc37d400d823e055c1b9823b0c9a031c03b8e83104a06cc2de805704b6263c0608d930a4601345dd80fd00de03cc09e800d013e212414b88a481e7152409883150e2a18e425e82f910a60c0c34c80f3098d08ee1b985bd0a4601342dc864d00ee126409080c1131e109c357415786e6055c2168f1f131e04820abc3730242032c4c781ed085215ec2b9823b02ae063211dc26d067619b41f7823b044619bc08480730ca119be62682b905ee19ba11dc37304763dbc03a86b303a509b613680768cdf19b41f7823b00e6095c25684bc8cdb0dcc118850f0a4e27e2328c0cb0611188e5c18b5b02e22ab225fc877055612fa2abc5610aae31ba16cc01505b2188a0b5c16b02e605bc557463f8ac21a0a319cc190ac230ba314c55f182d184e5f6856117d1183e3c28c168b8b2bcc0b98aba882701dc209401d80f6007415683551089007603d80ff0b8a2334307880b003a1944468460f80f623344d98f6911b1) (ReplayFast.packedGroup 6 0xa4400b81f1031a3664156885885230d540ffc01703fd0a367b480cc826f386433540b7816e04da131c2ab056d097e0158211010108962a98c1a84470e0c029415982b221ea106c47b0c360fa20d1cb650df2302205bc0b70921062e5e1864b006e2bc20afc495071a37cc0d5815b09d1052e2a5890a82673ab41d4407780ee07c208bc133003903360af8715019a045c3d983010fbd045e06687df019a045c11182a70e2d045e14887be819b057c0c581a3022e03347ca87150a7e16242dd86550baa109c5dd85c70e7e14ac2b882a702961b9466187111a4e34244ac8151063a3d9c187870b08ea0ee4333414b86da057c2e38bbb029638fc6578561197d068e0c581a30522083400f87c6841b057c5dd85c7044607242b884a30f860c5423383108347057c0668f950f2a1e5c5dd85c7044607242b884a3041a1e320c5c15f0e2a062c3da83010fc5062e0af87150316068c5dd85c70602088c0e4857109461eb4106c31506bd068e0af8715031603347ca87b906d6007c065811d0cd6048411c81070022386408480a319923c620c5c15f019a3e5438a818b06021c7c0af80cd1f2a1c54180861d0f2d062e386861d0f15057e3f2815f0f6e01dc15381f082bf1c543f2807703e2104c44a828c819b033411287dc822f13241e189c10c3a1e52066c0cd070a3d343ef41138766047a080c6bf0315033638a8225019a1524080811301d2032c1d9811c82270dac1c2853f0e2a044c0ca84950fc2364c0ad815f135e160453b891d0e321ad420a844914ca1242089c53f029a0ecc06f81a316a210543844101819a1c5411281010b8e0e1408983b30a92045c240849904be0d2469e820c84bf3b2408f811d04be10041f182dc84bf099c1ff8662822f033438a82250202171c1c281130766152429f849d0b020834764811f023a332408b87a511060f940cb812d05ba099c1fe89bf0922267c2b08a7c841b14fc06f894f0e31044e0ca80e9092a364c2c089af138e101426e856b04ce0c9a066c101044a033407484950b021c6424a8581070e171c1bc8c2d199a07ac1a185b4819b0334080822506ee007c3ec8349003e1c542e3811308120ee4217871882270e1c280801f0ad6165413386211a4e163c0898285041a1bd2066c01f019a1f643448d97099618c40f9865d02c10336120836b044a0e1c38a81951c46108c178825f04ca033421942258e2a089414e8263082622543d8429d844a07c4146c29d0f89098e2e48100844b1c5400b801f07661f1414882250f6d04060808a31051a07c2080c42d070a040400f83a11e9a0e7c1d9854905f60cb41b5826307561e6a080c42d0fb210a41a48100885f187416141018e2a128c721847508060f8438c8415020110b607489b7146216a2086c7bd021a1eea215c38704820dac6cb86f119a202ac7328cf904ca06dc34744298e2a1914213c75d0e3d108e711860705e2058220fc33f1bc1105e3c88713054e1eba134c26908110f4e1e98b4e880f1ffc383844508822eaa15fc2bf170d0f4e5a6844316610f3667a8bf30b3630a21dac0050b2e166c2cc8c2286f30ab443240838ad2020a1b9c2ad054e0abc415433d80b6103412683c4865702940c240f781f203dc0358f94849b18d420b415982b20abc3a541cb80fe18620acc159049a1c520acc159053621b20acc57703961fd40ac832b06c6006a0acc5770fea072c4458579067a124c0ac8d77110d072e18c832110e2072c416424d86460e441d486190c9e0dcc12687f51e5a22121b9c88706c6222c1b983a50fe90dce1bc83230d1a22121a9cbf1159e05bc5cd434d95862fac0b88b8e86930ddc77284b6868b1d6c24442f988b6100a161c2c310260d143fb86c305f10d1616c82a70e5d0be63f582d9055a1cba16cc2f90fee0b0c16c881285f3003441142d98522007c40042c3903a208c00682af0e5d0a5671783c685171dbc0f8847503e21db4240847f04a6185c251427589260d120c2c32f05b206120d7c729055a1fa20c2c0a1030a06262c38004830b09d47858184830f06640cb81ae830b0be417e80a1058609d40c28189030e3a0c62681af1c1a0a2c07c80b305050a2e145829485870b0c05082d9069206ea161c1870312026c05082d9058606ec0c2861d0b1200141a680ed1bca1b9c136434d87ae0f7421f42c383760d241c1873b03760c5419587650b12143478d80050caa03b42ea81db1bca16945e382c316d50d2618a86dc86130cf439d42d980ae09d2100c6fb04010b3e3778c86856f0adc39d82970ead0ade156829d106509d619780a103fd09b628c8b9683ff03bc0f8417b86a607fa0aec17b02b907b62ab81ec81e703cc73241f783ee104a130c16704e9096e08a8524849b101c00b410b89fa042a074c0e9002d08ee21d801684471d4403b41e9800e0ed20f3c88f10d5079611c81070285077e15582a5053620a20d3c4c503763d3c264418d946207c20bdc809176a111c6594021804224e20b0c24106d60e1c1ae415d975a32642228c9a826f1924248410d8f7a195a01dc10d0b1635147ae83f502c5003e007818d07ae00ec08f81f0807701d428480571a3d003e0b081eb001e3af40b08223010e012c36f850909ca00ec09b83f91bfe11440ae849712c212442f581dc82bb003c09b80f912fa1c0c0b0413789ca003c75e803b07a6)) (q (ReplayFast.packedGroup 6 0x7ec56f446f882a2042236c19919e511ae0e5841511bd057e32d80ad023d005e0af8016841b083400b427584ea005a22fc4c1002d116649b801681ef03dc00b43018602005a0dac1b5002d05d60ba801680ff01fc00b41bd837a005a22bc9c1002d06a60d4801688a71bcc00b44519d06005a223ce39002d0e961d280168877141400b443389da005a217c7c9002d102e2058016885b13ac00b44298866005a02bc057002d109e789801688471b1c00b44219f2a005a209cbbb002d0fee7a6801687f31f8400b43ad88e6005a1d5c73f002d0e76636801686f33c2c00b435f9c4a005a1adcd93002d0d5e2c0801686ab124c00b42cd8932005a163c475002d0a762388016849b11ec00b424b892a005a123c5c7002d08ee251801682ff128400b410d893a005a054c49b002d01f6283800d0cc100ee291804d01521b3401e8f19056602fa000c001007616bc03e823a8077005c38a8057019a00ec3ea80010686028c15587a6807700040e9810d00763e847d28247000a1104766403b800216bc00b800103a6015c1178247021a3e940028447072e005c00081d300ae08bc1238fa5000a13c401d82cd13160184125859102fd092e00b800103a60d5402b822f048e03fc60b824d081a01f41d98b3c845f0f6c09bc089023d043600b822f0e2a000402b80cd02be16bc03e810d026d08be00b87150002015c06683431e26028c065835680fb005c000871503a6015c19b80131c1e0ae41c580cd00fa00ec24c8e0d06260c2c0968931092208bc051870307f60faa117c33b19da0d5a01dc01700021c5401d84711c1608bc24c81d300fa140c7068005048e092c0af829d088e0e5c0388165025a3dd42a1429d819a1f5440382ab10cd092e00088b503a5091e6058561180d08be00085ae82c7181419d81ec807700040e987150a06075401d80a3011a025c38a8dc70172008c0cb801f0a060eec1498d0912b23e141ab41518a06256441a80d080eb005c0b1829c8077005c000871507e20fbc1de83bb036a142470580750dbe08bc123803b02a2034428d824b0809091e00b8e0b036a000438a82dd07fe0fe408d85ed0df608ea000c715000213dc12380cb0a86349c41a4247802e0d6c06c80010a7a08ec2bb8cd3058e091a1adc0010e2a047c1f18320867b37ec70582848003005c11d871500ae0cdc0098f63002e1c5402b80cd047615dc000831d0196091c07f835b1836309c6078a4919a6110c19e435b8a7e1f4415287b3001a1f7a000c01706b61c5407f83e508ea0f7c23880cd063a032c3e78379183630845638bf9075a36e4000802d183a0d7c2ee43798ab2157c5ff8acf1872311401680011b721774620835f9a2e36d21adc71507be0c821abc7cf0f320a943cf43558aee15221a1c0170242047c1f7849d07e201bc24983ff1c1e0b72198c4f7056233142a343279daa0a12190c4f703a90c7600b812107ca0f8c379423b8d3e0c740868121023a0c8406c823b19a61e32190c0a30ebd0c7600b82c780ae0332086c715019604320f8c017008206cc09281751c4a035a0a5cbeb171e110c5f3407b80d2383a03bc561080d006e1638017803601ec0f8807b00ee231400b807b00ee052c41343199c160faa18bc4f70bc90aee1c28ccb1e6907c600f81f084570484065899083cf1b046f4820a831b2b541028c4e81f7047c09080ef815a3bba00dc07b00ee094c07788dd00361f9418b89f100f601dc07788dd04a6006c3f2831706c6005c413890b01f621ac2a585cd0456231207dc0ef1392006e03d807704a6006c19882ab10d5006e03d80ef00ee094c46e8363002e209c485854b0632006c46240ef80f601dc12980ef054a0d5a077c07b00ee094c0f38329002e01ec03b8827121607c436b8cd505560aea06dc03f0d59025604a86ac80f701ec00b80ef01fe06342e4836d1c8a0ab43f7407b81de03fc0c680db0b920db47228a7b01fe06342e4836d1c8a01ec156831d112a20ea06dc19d01fe09bc06d85491c6603ea18ec0ff031a17442e4836d055a391442c417b9c1a05ea188c4691729011e11b823d008e3d4a184c46909890b1603c834d02de1f02126c24d078d0ade05a80ad08050166006876f11ce10bc47082b70fa61da43268531058a0c242a489e100b10c26006876f11ce10543b48c1a858b051443b8eb91ece150c5b742b79e1623c214ec421126d0a461b98803022d07fe18487208397072c3b3829d05221cac0e5876703fe0c8439e841905361d620ffc2910e560d8c1c881f11f0e186403f877683971ddc0f882910e5607fc0e5876c83ff0e140ff877a852307c4148876d13821dea14eccc90ed90a460f882911e161c52148c9b30db1045e3a7811707860a343a4829d0e1a0a4423787471c4e1864327870085230a342e58290853b0a343a483230e9a14fc14ac3630b990a4608b83c303e2127c3a741cb8396389a146c755070a07fe1b68f4b03e1045e08b874903fe33243a341178eaa0a343a38f390cb217f408b87230cfa1c34225874e822f07c47858116851b205c0ffc75503fe1c341ce81f083ff0c7c23481ff03e21d544e083110e4507fe0f8857117761d5208bc9b30e1900760308294802f07fc1c6835b0522005c0ff81f112360db42de8571051a007408b83671ed20b140d3428d851a07fa148c291002e0a7453d81f0853b) (ReplayFast.packedGroup 6 0x2561d68093008e03bc7118b37074212041238403084e34942b582670b1e0bca049c3ad008e028407783a1098a091c04a80930496350406c81ef103d025602380a11ef2034a049c047013610ec02380a50126025402380ef0742091c664853b04aa379454a82ba812b011c05080ef0742091c7bc809481270eb402380ef074203b4052824701420e1479a8cc909860dac29d81491ce214e40548d07178604242ec8b26808f011c1d6832f03220fbc1e88e0b0575013e2ff85a0808f0eb40278047070a0cbc4a484c3037a064c79a8cc905760dac085809301a614e4054811110be0a32049c01b03d20522023c4f9075a0cbc79a819303220dac183804701da144a023ccc9008d013e27d83ad0126013c0c84093875a1dd41ea8339047202d4211844709f639342008335075a024c74d8d1e81df0ce40c2409381260cac0c7409999da0a42024c049013202a45f44049869a1144024835508ba0f74309404981de08ec1a680fb000a2fa405180990b2e0f346f68049030503be1a680ef06be2fa405180fb0ab22fc46838d590b2d03ee5f485591c1a2fc2073cb8f029611141ee83d701cd03be11d835f0611039e21f80048133015c11d810d0902026423f861712f23ddc184897907622fa42ac8d1117e10266086824b0476015c1848d9f171e2fa404c814f05b102660b3814519920b6448488ef0266103c14a40958ef602f4446408b87ca0432042c00d010a0264729808b06520222045c057001a021404c8e5309ee038c2a185490a3a02540458f64812b0254006866901ce3b02071c3ab046a028469b8f330675026602b84f7001a021404c8f330232346c2bd8d370a36028c071823701de028c0868121036a19ea077c371001a0b34090811f086203ba071c3711e66003416880fa813306f438a800d010a02241ad80990ba613640858ab503ba011c0714099801a021404481bd0e2a071c0ac83ab0132051411f84950abe2dea0acc0a31ca50266006808509ee022404c816b07c6028c6cd4099801a02140de8715038e0eac11e809902b108f6020868101a9071e1d582610146371411b4045849a0a7403983df008901ce163897c808b01cc02281c709c20eec11e81b3023d08f61b781cd81aa3cfc6984073808a0654125811f015a01ac0d98375130601cc0968dd501aa1fcc75f41c785660ddc16383c101ae01cc2d682cd02260cdc0cb812d1ba901ce1a3824480a30b1c090816706ee01441f58433002e032c0ec405182ce021c159837700e60b9458d8019039a035400681c704ae014417b8edf1d3e347a0e6c0cb03b2382c194823c802f0a7404481cd008a0f0400b8329047a07ac08942458dee0baa0e6c329039908ce1658144827b04f434941ab81a601040af80d48153099411980a91036115c0d540a984ca091438a826b015225dc47e426b8e2a25dc02b84c484cb10540e542458466093411c81ab835611aa11cc247047508ce0e58415120106ae15781ca827b106c2b1843882130afc63840f3871a04240d540b59b1634dc19a82c0816739343308f6708250046008811f023a028c0598cc91b6502ce008811f023a032c05183e3003e00341b58317016606141f2808d0d7202d46648d8b0846051205ac3e507c6114421b82df116102ce1b583990d46134c24940118d8602d472680b5016603e400880ad01c2045407e806f0196041c3038e530a2608cc25584a909ae0fdc0e883e8816b02cc07c8011047202b407086a7022a03f403780b50196041c25984a7096213e427b83f701e6181c11981d101261dc41e583c1027a0004239885283a30b1c1668497053a093467881d1141108ce11d838f08be125c67887db0d92154401940f3819601f205ac0cb06d602d4079807d0ce103ce05a84f906a20d2c18940b5819602d405785130112377a05ac0b5001a0dac37f8670816b0dac1228e4d0ce102ce008836b003e0e1c055824119a239240598e4f1b9902ce1208387166e393c375401186d6004400f86150482399413286a110aa37ac378401186d603e4083866b0d22048400880b5016603cc1358233089a124e03e8512889b0f8c35541c59cda34540e240a986aa0a74054406d80da03d218dc24b02fd097e417882b13661e62112cce3037d088e427814f0fd1022612682c7053a124c01580a307ca02241d5833b0c0a15742af8c6a811300044328089044a03a4411831b0a1a088c486408990ca000404485ac844b219415588f281130c942e580e90dda208a015c4930abe00ac24982251ca6157460b402b892600ac2af8ac6805709340008493058e00ac0a280890462157c02e40898056047c044849907d5022614e808905b900ae0fc811f09260a7407f855f17860894015808900aa301a015c02b089a180412f449988663c7c35e44938932125c249849b0b9630fa249c493053a093407487db003e044a24dc49709320eac12682c7001a12545b64499849a0b1c0a24497849a000224ac881054a17e2249c3e50c6512264c8875b081111ee1c5828088ef22ac155883888eb172c63b833a88e7008434c40e386ee038a1c7c2c704750a261be8052835b05d41ba888282130e340ad81ac818f145c063828881e703cc08442cf859e0e3c220844317510e3e1c78ba488e3308c2208c0a8583339c74f429b855e0a6c39242bf85820afa0c6c18d0422)))) (q (q (ReplayFast.packedGroup 6 0x19e10789c480c701a40fc800f0012015c1f1833107ca08ec01e8de5007e0004031806588e6210a031c1f9001e01a4004805707c60cc41f281cf0476043401e8de5007e032c6de845b0452393413382470b620cec15e80630d32147c6134063818a0b3a01fcd65098a220c010403d87ca0f8c01e403b861e2c7421e817a801301a40fc808b03a607e4034803b011a000c05c80bb00120eec1f08001007e003c045807507160ae4032806309fe034469382a307e610140e7841f04520c1c17e8213041e0124639406383f2002401d80b901760e2c032800f007e0f841dd8069011a000c03a83b9011635542818e6304a208a403182fb05c101960438d7113b61d6a031c27905720c3422882330d6500ee01d8009007e07e4007806901161bd40538a5507c2019402b81bb08f601dc0ae403b801200fc0fc800f00d2022c1c3801f0dea029c52a83e10776132c03281d905021184114821302ba169c1e1400983f201a4045808f001200ec0e780ab02121024370842108ae129413381d503a500ee004808f03f201a407883870482365c1b58a1f13e612d2004c08f001e07e4034808b07ce0a7400484090072073c4f986f5050a18f4709885a801307e4034808b0012023c01d8063039e0adc03381090cbe0a4201dc06903f2003c04583e70012019c04782c7083e0e2c159806d014e1e8426d857d0b6200ea036c1f900d2003c04583e7053a002414280670c7a384c3a0406783f20cec0f34009877e07e4034808f00ce27cc201848d001202640fc8069001e022c1f3808f00ce0cec14e8d5b114500260fc8069011e019c4f9840309021bd40048def1ab60efc007808b07ce0b1c036827704f6026c10c848d05d2136c703409b83f201a419d86050335023e0fc8069011a000c05c80bb012e003c04583e7058e0e2c00f82b9011e02fc74682ab054221fa047c1f900d2022c6aa800f03f201a404583e701360a740e7822903ea075404740c585420712047c01f0716003c0fc806901160f9c143817d011e1fe41138088811f172c047409b83ea007c2048403044e12042e5817e811f07e40b182bd0542084c0e28c9081170f8c047832101160a1427e838b0839022e0e784030902022a047c4d31b7a022a034c00f03f20934020806906b6023c1f383e909b2061c08485f701363564142409b8082011c077408f8082011c077806903f21d6c6b88087106101a602080fb00d2049c1bc806707c6042404d84fd011e03d429480c50bc225a435b412781f601a4020824d008e03bc1f1835b02120c841424109856e336207dc00f00d209341f484d703f23794020804700ae062207ac041008e07e41b987d680d3093400783ef00d2010412683ad06560d6c54888a280d3003c034832b0d82003c12683e7077601a41958151042e07b41078c5880d309341f7400f80d2003c07a83db021a06d46aa40f5801e03d414e8e0b038103d6034800f021a06d40e040f1855a0a8408b406989f607e428983d907aa00f62698dbd0219003e0fc803d01ea0f5c0078154807b07e407a806901e2129c1e7854d01f6148c22d84650806121c1fa810907e20cac01e80a71dd202ec6f482b5025e0bdc14c41098a120f6c0aa40fb8a9a10242008969008604fc1fa81db03b2008c164822d05ee04ba078c1f901e203d4034808701a2137c2048dbd08020974247810d049a0f6c14e8d1f1bf603ec705810904b2132c37e410989be102408f8ee481f707e407a80f101a207e426f80f10a8e0b7207ac4fb07aa136406880f187e60be4662406983f2042403480f5019603c434583d708a503d6223834481e301a4020810903f2032c13485290a12082c22380f080d3042407d81f9024e01a41eb8d5b075a0d6c705807b01de0a1415b80f4824f04241f8800f041503ee07d810987b60a74705820a81f7011c0fc810d088e06d410580f1868a01a41eb86ab1ab503be0fc82628007065c00181230cb9039e2db862d043e12ba05ac235067502ce46b835f11ae011c3e688db12ee0e9440640a1865a219415682970f06007c45f409f8826027c1568782813f011c0fc81450cf2055404a802b0abe115204ac0b31c9a3c7c13340939c1a0012047c181009d01061268047073a0934050865b0082180c0af800d06860352020c24d0142057c228811f0cb6011c0208479073a003423e4041849a02840af811f037a196c023808f049e01042c6813505aa01bc1f4897d0b7a0e72020c65b06f2015c050811f01260934047824f0142196c0208149024e3a6c08f815f088e02540d5840101fa135c126809f07162a5441e409580ae0934050808f049e196c020811f0196186c2f3408f875a023a049c97d0419023e050811f00d6057c0a9802301b60832027c04708be0284126808f014a0cac1d681bb073a013c04983b507ba0082049cd211c1a03b46f28c3304da16c42d1854e809f039c5f54047849a011c05080ef0742091c0278f3506d60a3405282a10e89013e2168f79008e03bc050824b012a03e46a08ee5070a3cd41a0804f014a03c2027c04701de013c1838093012a3324050824b01f2350401c84811646286c448404f808e03bc1d080951992091c15d804f014a3e2a027c4fd009d02561d683870126011c07783991c462cdc1d0824b0142091c04a825b108e107c70685031a0e34240ea857f05e5) (q (ReplayFast.packedGroup 6 0xa4603801707ca0bec01782f7004e011433c4027805e0bdc1f28029004e01160908043811e36ca017c23103f2009e1f282fb15ba0f941ef818b17860184578893f0c1624f46dd826f0a922bd200bc2c70082005c603802717860b1c020802b00c60f8416682fb133e00bc19d8bf917b2305c15e8037044a3722017c42f10c900ae0128ac6804f0b1c0208027002f028c1f5812100e6005a013c087053a0094014804105ee009c0908063012e0f840d682cd05e202fc204812d01120b4c05b40298332065c05d8922804f351c17f8d5d182d0096603804100f201740458027058e047c090802500520fac0288073032a06940158017008a08b43ad402980f2047c035812105f600a411880431d0e36cc25682f7045900a603c8bd90c960252012c0251725009e0128b9300ba01e41f783e90116301c17d807905ee0bfc01780550c96009c01482311d622a744c9808f1ae100be17f82f705f6135c0fc86791ae2012c758802f0eb60264245812d011e06dc094811a813310e44d380030781015607f805518c235a463240958cf2015602a80ff0101023e116899080a30b1c4be802b053a0114272805080bb01040008025172601e408f812103660172012c025011605bc5f440819da23722012c081058e00941088bc3092e05a40474081804a08445e181f9029a01e402083ef1d6204ec1158714804b053403c8041010200943258027005202541f782311d623a1c581813b01961c5204ac2c7011f010476b8b6681030204045c041000102060b88c1502d2301c5b382c700aa03fc04085dd1a5601040a282bd05b60b5c5e181bf038613442678ca907be323203bc07307dd01d608e811f00c60f941668075018201dc217853905b901de163811f00ea006408e80c10162066403182cd00ee124421284ab096612e429b80890232172a03bc11f1262018a03ac11d023e00e406a800d058e0f9405180770cc2116c03a801f1f1635544324077823e0f9416e4075801a047c2e5806280db15645ff40698c1618ac0d883c918c21104632406384760f942d7405b90ba0aac4744015808e0332009c05b0c85003e042828e80131574314400784fa1a9a001c0070006002400783ef03f208ac00380090006003c1f783e909ae07e454a867900c60ffc09040078012000c00783e907de135c00381f90d0a2a540fc80ef0b9e0a42003c06900ae0024001800f07d20ef4003801b04760fa41238eab07d2135c0fc8a95019a07841f6809e800f0024001800f07dd000e004800f00260fac0348003058e001c6648144800f002400980150006001c07383bb00da368c177807502a21524323816101e101d600182c700da0da42df8013002a01d416e800907fe044203ac4130f0501b600181f9058e0eec3ad8d71060215f417340078012004c0aa4003802600240aa80090026039c03481f9000e0cec00a800303f202640774003800607cc0774067849603ca00ac01303f2002478f811f0eb604841ff81f90382398c16e401380ea07e4163800900d20f7c14e8077000e0cec036808b011e040400a806709a6379404a852f071a004c090811f02fe030c1fe80fd020e074204ac449012a092c08940958922145c090408f80d207e403b800706762a543fc82ab04a5022e0fc83df00ee01b400380090116394c04d82fd042a39341b2408b853a161c03bc1f903c207e416380090272104c03b8095011101de07881f907360b1c09c8069053a033403a850b08ce00240a2809f1e8e2a842f48f8280eb01dc03a81f909b2356408583df00ee002422d808b0a62048420183f508ca0024047809b802a03ba047c6f101ee041414b8762811707e422d80f10012048203bc52309b207e41ef85131ab2102414e84f913220bd420480cb0b12069a03ac4d903f20a741ef84091bca264461e80cb055a17ca033c00f00120fac036801503f203bc746848900cd01b6247869d080100560fc8069000e0024007833b002a10240fc838b02020acc67583eb1322019e33c80638abe063200ac1f90012003c1f4829d07d6134c6f280150242062200ac009001e006c1f481f900d2001c19d82b307160fac2698de5062611240808ceb13220ff42488013859a0052003c0750012003c0fc800700da004c0fa81f30006018c0858e4d00cd018e0fc806280db002400781f900da140c0f9800300c607e40368e4f0216019e36882111f1d018e1f582931b45004e1c5820b03fa1b8c14184d909f205f2003c009000e152403a821b00ce018a003c009001e006c03481f900ee2a5426986b90026001c04584d701de02241f4408b82862cba03bc5490012003c1f58077024203ba03bc3ff05b901d6004807500ee15240fc8069001201d4302807700da398c3188147023e0a4203bc0770ab20824110810b0ce501de107821d04062b5c57c810b15c101d60048ae500ea1564576407595ca07e42b08ae91c9e157c575406d83f2082c76581fc80cf1564104406395da087c108820518fa315c0858c5c801301a40fc803d00c635940048a0300ae05d46bc4063807a092c034835b053a025c0318019021d018e0d681a8807f308c6138555182900f6004815707c60f94229803d07ca00240fc806907c6015c00781cf021a08ec24184851b7a379422d80af045200fc04680cb02461ae4031812b00ce393417b846304cd) (ReplayFast.packedGroup 6 0x342a4804100ae033418a800b10ea306c00b87ed0fce0e042b08052802f003400b804100ae0334015814f10d100ae43a8a4880531524012c007003f2b1c2ac8ace803b001c0318ad2802f0e141fd400d803a005c006800b03be1df200ec39d00ae002c24b82c7003a0b0a00bc01f002e018c01285ca802f001c004800b023e0484056845b0d4e005a012c00d00120f947738d55001e3e2a00fc009003e025c1ce800d1e92003c7268f8b1aa9007e0038009023e0484312845b002f28b4560400f8966000c03e400780ae005c03c811f0c36009400b8079023e002400380eb0562007c16380410002003c00581e5006500962ac8010803f01040008009002e01e408f800701d60ac4007861b002215644294007802e01e408f800909a6001c0078121015a002c07e801f1eca036c1ff84931bd626a406a401f823e002c09080ad01fa00a4090807309a6145c28a801f010a0092014c2c70716134c02085cf05060d4412483130a6e13e46f2858f02461c6c33f40258a661aac29a4017800e003c03c8121023e02b4005802507de180c0378057004603f46908016804b01e4090800900e60a741f5822f03a5005e1c585de800f01e40908009000e005c14e80730631005e1f780571c15001e0078009008213f400080070dd20b12003c0410002002426980790242047c056800b000e003c07f807307b23eec54a801100560d4c0fc802d129a2e440b78be6801f01e4090811f015a002400580e1002e0a74039800f042a382c0f58e4d07d5003e03c8009002e003c00f81d300f2002400b83d90022003c09085170082047c035800b053a05940968523009a02b4070838b003e0a0c1ac8491059a1564622401f824201cc14e822f06420faa007c121002e01cc14e811f015a002c070801f045e003c1f5401f801601041c583771a1a073200bc05708a208ec08f8121015a002c070806b03663d944be801f060a10e2004c009004a005c2af8c24801300bc045800902e2005c2af8b98801300240148016805f002404580250242047c0d984550abe005e0048121023e009460a8ac7011605c40bb8b9303662d9a004c00901460f740088e53002d00960128009801218ca012c3d90022009400b402b80da0042012c3e507b2004401280298abe2b32012c3e5023e0484056800b000e0f64008855f07be0f6407f8bfd17ba3034016820500c2020200ec9771219005e2ac855f1871002e0058067012e0322005c35b003a022400580e9002d007600e800b8016019a00eccc90636172c02b8cc9002e00741ad85770a9201d40fb85e2803b015c664831b074a092c0ca85cb0b563ccc24885750849005e18d8017001a172a00bc0c700ae0e9412581950a7216ac0188490802300440458017180e114400e814d08b200941f383ef014600dc0b98443009205b45b381031786144442e4025802e3054603801d00be0534008808b002e00940b98443009205b45638b67078a0f8c758862b17f20bb45e1401d80562e4c0088017180e0bec0148c6109ea00bc64e8207003900be014801700820094579809700ae06b40928b830022301c17d8c6100c213d41e3862b1a2e0f8c6458035005e24fc5e1402f99160e8c49d8ca08053005c17d823b002200940148c07158e2f64051805705fe0014220802f023a016c42e83950da607ec0218bc2805f301c0178017004a2b1c05182ff000a110402b82fb02621144008811510ba1b4c1f1831d086e240a017c025005e047c09081b3155900be00b84470082025c017812503e202ec0d6811d040203941af81e4805f028c17d8b77005e07ec1038bc3170a13641d18de5170e164c5c4402f8022301c17d8e3116ed00ae5c98be9002e305400b823b011600940bc8ac700962d9a008c02b1726005c0458011007a2fa2015c025002200bc04580170056012c0228be88097025c05180410b0a035c66482b30b9600343984045982a05e45b3403d82e63052017c06315ed004600b80111a96005c00883ef0c120f9c045803d0146018c17f806705fa172c006875b133e015c017403d802e301c01e835b003e306c20882e3098d00f602b8e0c806f005c60a4011802e301c01580630146004401e80371bca13e42698044807b028c7298c9f08222d3c08a831d003e1cda01bc02b07c6005c0088c8b180e014403084f50096018c0518041016a0af42e58e53001a327c39c8273178601a40fd84d1006e39ba008c02b00c6025c051803d178613640ec800d0b9603a4008403d80aa301c028806103f600f202ac469011501465ec804b8056018c051808d09fa1ae4726801f008b038c2e5403d89ea36fa013c4691945005e0128ac700c60b3424b83e5012e028c00b829d01e6009c18a803d085e33241c2801f076e340c04482671f1500f65c98c17043a0c8c1114027853a005c03180a3092e025c16680f3004e011401e85ca808b2fa41f28511182e1b4c5e182fd0746357201ec00d005f010412f8b93054a088a013c063012e0b3407980a3085e332400f80891bd2009c1f280a3133e3e2c259803d0cc1009e03182cd085e028c1638864802f005c5f48017005e125c0518027058e01140e48864808b0b1c191884c805f125c42883ae804f005c01280271786085c1f284ba804f005c01280290f3a07e414e804107ca082403886770d7215dc1bb4017804a))) (q (q (ReplayFast.packedGroup 6 0x5c67682430065003600d80090046009c02c40098b96007a000c00d0002003c4498009006e37c40188860801f003c0048247071d003e02b8009002a25dc4844009803a002402b803500920024000819d00ba008c01680110fa10026000802b003e24c40ce80570092006c021802f007a00e4014801901060022000c001001e1c54009839106f60d8c191839311f6015430c40138096067402f85490026091c62282470c6e1504012883680270c0c009405f8096102c72a80251095012e0008900801f0004011800e80030084000824d0096008c3e8404b80be0a7402582c700021904473400180be0c040ce803719be388c0008d09000627fc0f5886080bf191402f802311d9017e322819d00be18ec0008d09000618dc430405f8c8a00de01b88ba805b00b443e405980b221fa004c00908d90006000842a80bb00043ec405b8002105a02ac00100fd003630e800c80a7000452a40518002280a027c0090b3901360008a76809700042624049800206ea023c00109c50116000898c8087000477240418222003201fc0011ab500f6550800c80770024511403786fe003201acd41001900ce000800912fd00c614f800c805f00046c6402d817a0032015c00101a500a600080ce804f0a9c0064025855a0032011c2af0019007e004817e8027000400680f90a9217d45a0400d8002072c004810d001a3da4009400d80020f0c163801f0722093400640138002007c126829d07860a9408b83910026008c38483230e6a0d842e040238002007c126829d07860e442c4870503de25dc38880df08320aac6a781fe803f000400f8021058e1dba010c0090219007e004810d001210bc00082c70f050076004842c803700241ab40178b56078a007c047001d004e1c1800106fa1ca2005c2bd069e011c0a2831f01422d8a004c00100120d5400584c906da0e14262839e8017005c0a6800b003a006c524801280370b3400d8c20803b0004005835500120054125853f12ee1cb200dc0010012011c1aa824b0fb22d140a68c451492249c396840d1825005e000800b06aa002400a824b002e0b345cf814f0e5a14fc2c480931889005e1aa8009002a25dc009c00100160d54004801504961cb429f858908d21ff2005c35500120054005814f00260b3469780090d0e0d5400a824b100a162418f800518422fdc70680ed065a37946228555186d004e004800b06aa00540a7814d049616240028e0d01da005c2348c27007e131c6f281b90add002e0008009008e0d5412580130fb22a840008009008e0d5412587d900161b0c00e401786aa113a009c01706aa002418880148013000400d801306aa00240dd824b0906007c15287050e461c9c418829a803f0abc00dc0010012092c0098355049a12040d780a5058620644078d3d07720aa42988978802700040108619003e0a2c0048383049a0ea418a80130d6219642fe801b033d008600083551e6206ea00fc2af0c3a239c30e88ed0002002430e824d0896231c1b3807f0be21aec46f401b829a013c0c840098002006c1aa81bb12ee000401180250026007c00d83830012092c358861f0cb217f40cf82ab029a00840f5870b01ba1e8a012c00100360d540dd824b12ee037a011c01b0026281c0d0801a80430d5401d401f80020d5406c801b03de06ea00ec3491a81006e000801b06aa06ec2c4824b000a3834157878f102211bc234853f04ea0b34622401b80020d540dd801b05150026004801d04960b0a00ec00106aa06ec18a824b0dba25dc30f401b8002092c4d98708802f0b345cf40098002002423f82c7090208ec1ce86170152005c23a82350f25005e000847f09020b1c11d839d0c2e02a400483550376092c182843508720f5c444854480130b1c004401380020d542c34009802600241f883b900021c540548c15172605c45634013800200241aa81bb0026186c010800106aa004c30d83e9049639946b18355027a135c6f283290281004e000850b00120c541aa81bb049611fc0098e3f05fa10d41ea8e0d050a0ee438a80a907a609c414486528027004c38a801b08fe0f5400e8434802700041aa81bb001211fc00b83d5086a004c00ec48112f20c1411d40178002101c1f483b90151004e0548589004d00260008355001100460a78b04801f00040e583790b3e203a006c0010ede26cc38c400b80023594441400985fe0622003c09d0122008a000c00b03a60034003800b000200242698327022a0c74249400d80160092003c00b000e028c00f400b80ae002400b800b014637ac00e400b80ae005c008800d000209bc00380090a46013400580ff1bd6341c6848d271596302c4ac84e709fe01f4007809717b6001419b893d00c2004c305860d167a18bc13f83a707920e5c238888902560f845b580bf17f600d449f8bc6803b048403b83ea801b00342b08010801b015c00380170ac22b1c1eb800c802f01ec09b400d8002015c7058285067a00241ed811508a601f2000c0090052055c05184d31bca0014020800107ca114404686b907ba0f8c2a4800d00ae002c00b8889076605940d18437023a0b7c15c845b06160cfc1c289f508ee12fc2208b68802f0104004802902ae00041ee80a309a637941f28549001a015c032400d8012148c026800d003a0e540148097002e003c7268f8b1aaa3b9c14c8f18802f) (ReplayFast.packedGroup 3 0xbec00c80031ae2075c55a84a71a3e0faa00fc007001a000422b83850842056c1fc819506d61b0c1cc82fb05e2007c043835d094a0134027401f8a7600340018019813e2192008c32510c9002e005834f16c5000600082c28017059c003801b0289001e664800c80070004008800d0006115c00d800a8007003421083f908ae06540b380190036001c02981cf077a1ea42018051091a3324252856b00062102003c019001a10841fc815b0042001c1f082b68033007c00683890666006200fc00d08ae233c00681670842011c1c4803b007e0da200cc00d08ae02ca00bc5890091004e000801180360b0a007c5ab071a)) (q (ReplayFast.packedGroup 2 0x24009800b000e008414e82c7000a19340768563001e160a003c01306f2000c000805a800b001c002400b832a004a003c00300ae005a001c00100ae0052000c01b001a000c000845707f2001c00f8019008210a4022800b002208dc0f5804c8033007c006800108ae001c29d8f69070a00ec2108003065a) (ReplayFast.packedGroup 0 0x1d0006000438a40038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24879 : (runProg 6 (evenMask 217) (s24879,get4 s24879 0) p24879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h46 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5228 u42 42),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,Z6422,Z993,Z993⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z7450 u16 16) u80 80),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3489⟩,⟨⟨(R Z164 u36 36),Z5458,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1195 u88 88),Z6666,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2319 109),Z7721,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z4070⟩,⟨⟨Z354,(R (R (R Z5794 u38 38) u62 62) u103 103),Z354,Z354⟩,⟨(R u91 Z1400 91),Z6907,(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u113 Z2613 113),(R (R Z4666 u42 42) u62 62)⟩,⟨⟨Z593,Z6156,Z593,Z593⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7244,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2995 u124 124),(R (R Z4884 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5286 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z6512,Z1009,Z1009⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3633⟩,⟨⟨(R u100 Z185 100),(R Z5516 u48 48),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z6733 u16 16) u80 80),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R Z7800 u104 104),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z4270⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5996,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1431 60),Z6989,(R u60 Z1431 60),(R u60 Z1431 60)⟩,Z2731,Z4768⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6242,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7323,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u60 Z3068 60),(R Z4943 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5345 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z6558,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2197,(R (R Z7483 u16 16) u80 80),Z2197,Z2197⟩,Z3858⟩,⟨⟨Z276,(R Z5572 u48 48),Z276,Z276⟩,⟨Z1322,(R (R Z6780 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u113 Z2519 113),Z7840,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z4352 u48 48)⟩,⟨⟨(R Z506 u78 78),(R (R Z6042 u16 16) u80 80),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1485 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u63 (R u56 Z2796 56) 63),Z4793⟩,⟨⟨Z906,(R (R Z6316 u16 16) u80 80),Z906,Z906⟩,⟨Z1763,(R (R Z7402 u16 16) u80 80),Z1763,Z1763⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z4972 u42 42)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5395 u62 62) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1140,(R Z6608 u104 104),Z1140,Z1140⟩,⟨Z2239,(R Z7605 u104 104),Z2239,Z2239⟩,Z3986⟩,⟨⟨Z320,(R (R Z5718 u38 38) u42 42),Z320,Z320⟩,⟨Z1353,Z6814,Z1353,Z1353⟩,(R u113 Z2556 113),(R Z4524 u103 103)⟩,⟨⟨(R u91 Z557 91),Z6090,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1502 29),(R (R Z7189 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u56 (R u24 Z2859 24) 56),(R Z4821 u48 48)⟩,⟨⟨(R Z957 u27 27),Z6362,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u100 Z1859 100),(R (R Z7420 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3357,(R Z5036 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5241,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,Z6434,Z997,Z997⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7454 u16 16) u80 80),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3498⟩,⟨⟨Z172,(R Z5475 u38 38),Z172,Z172⟩,⟨(R Z1199 u88 88),Z6676,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2323 109),Z7739,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z4114 u62 62)⟩,⟨⟨Z360,(R (R Z5817 u42 42) u103 103),Z360,Z360⟩,⟨(R u91 Z1407 91),(R (R Z6933 u16 16) u80 80),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u113 Z2617 113),Z4734⟩,⟨⟨Z611,Z6182,Z611,Z611⟩,⟨(R u93 Z1582 93),(R Z7270 u104 104),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u63 (R u60 Z3005 60) 63),(R (R Z4896 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5313,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z6528,Z1023,Z1023⟩,⟨Z2170,(R (R Z7471 u16 16) u80 80),Z2170,Z2170⟩,Z3642⟩,⟨⟨Z194,(R Z5535 u42 42),Z194,Z194⟩,⟨(R u24 Z1218 24),Z6753,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u113 Z2507 113),(R Z7805 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4292⟩,⟨⟨(R u65 Z441 65),Z6006,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1441 91),(R (R Z7015 u64 64) u104 104),(R u91 Z1441 91),(R u91 Z1441 91)⟩,Z2770,Z4773⟩,⟨⟨(R Z772 u80 80),(R Z6262 u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R u60 Z3077 60) u64 64),(R Z4947 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5364 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z6566 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2219,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2219,Z2219⟩,Z3866⟩,⟨⟨Z286,(R Z5601 u42 42),Z286,Z286⟩,⟨Z1335,(R (R Z6786 u16 16) u80 80),Z1335,Z1335⟩,(R u49 Z2528 49),(R Z4386 u38 38)⟩,⟨⟨(R Z510 u78 78),Z6052,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R Z7099 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4802⟩,⟨⟨Z921,(R (R Z6326 u16 16) u80 80),Z921,Z921⟩,⟨(R Z1789 u36 36),(R (R Z7406 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127),Z4980⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5406 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),(R Z6620 u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u60 Z2252 60),(R Z7629 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3996⟩,⟨⟨Z331,(R Z5726 u103 103),Z331,Z331⟩,⟨Z1357,Z6833,Z1357,Z1357⟩,(R u49 Z2578 49),(R (R Z4590 u38 38) u103 103)⟩,⟨⟨Z567,Z6102,Z567,Z567⟩,⟨(R u93 Z1527 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2933 113),(R Z4831 u42 42)⟩,⟨⟨(R Z962 u27 27),Z6378,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z3382,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5260 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),(R Z6448 u64 64),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1996,(R (R Z7459 u16 16) u80 80),Z1996,Z1996⟩,Z3547⟩,⟨⟨(R u100 Z177 100),(R (R Z5483 u48 48) u103 103),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6694,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7758 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z4202⟩,⟨⟨(R u24 Z369 24),Z5954,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u91 Z1411 91),(R (R Z6939 u16 16) u80 80),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u100 Z2670 100),Z4738⟩,⟨⟨(R Z616 u80 80),Z6198,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1606,(R (R Z7298 u16 16) u80 80),Z1606,Z1606⟩,(R u60 Z3054 60),(R Z4928 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5322 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1030,(R Z6538 u104 104),Z1030,Z1030⟩,⟨Z2178,(R (R Z7475 u16 16) u80 80),Z2178,Z2178⟩,Z3651⟩,⟨⟨(R u65 Z227 65),(R (R Z5552 u38 38) u42 42),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1222 24),Z6762,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u113 Z2511 113),Z7820,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4316⟩,⟨⟨Z459,Z6016,Z459,Z459⟩,⟨(R u91 Z1447 91),(R Z7060 u104 104),(R u91 Z1447 91),(R u91 Z1447 91)⟩,Z2780,Z4778⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6294 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R Z7375 u104 104),Z1712,Z1712⟩,Z3195,(R Z4957 u38 38)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5368 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),Z6578,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2229,(R Z7500 u64 64),Z2229,Z2229⟩,Z3881⟩,⟨⟨(R Z295 u78 78),(R (R Z5627 u48 48) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1342,(R (R Z6791 u16 16) u80 80),Z1342,Z1342⟩,(R u49 Z2532 49),(R Z4404 u48 48)⟩,⟨⟨(R Z536 u27 27),Z6066,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1493 93),(R Z7148 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u56 Z2843 56),Z4807⟩,⟨⟨Z927,(R (R Z6340 u16 16) u80 80),Z927,Z927⟩,⟨(R Z1817 u103 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z5004 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5434 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1154 24),Z6632,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u100 Z2273 100),(R Z7709 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z4020 u103 103)⟩,⟨⟨Z343,(R (R Z5733 u42 42) u48 48),Z343,Z343⟩,⟨(R u91 Z1389 91),(R Z6840 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u49 Z2589 49),(R (R Z4604 u38 38) u48 48)⟩,⟨⟨Z574,Z6114,Z574,Z574⟩,⟨(R u93 Z1533 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2946,Z4853⟩,⟨⟨(R u91 Z971 91),Z6394,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z7440 u16 16) u80 80),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,Z3451,(R Z5206 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5266 u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R Z6504 u104 104),Z1005,Z1005⟩,⟨(R u109 Z2110 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3614⟩,⟨⟨Z181,(R (R Z5501 u48 48) u62 62),Z181,Z181⟩,⟨(R u24 Z1209 24),(R Z6708 u64 64),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2467,Z7776,Z2467,Z2467⟩,(R Z4248 u62 62)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5978,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 Z1426 60),Z6948,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2714 113),(R Z4744 u42 42)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6218,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7302 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u60 Z3061 60),Z4937⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5334,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),Z6546,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2185 u110 110),(R (R Z7479 u16 16) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3756⟩,⟨⟨Z244,(R (R Z5561 u48 48) u103 103),Z244,Z244⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6770,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u113 Z2515 113),Z7830,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4336 u38 38)⟩,⟨⟨Z499,(R Z6028 u64 64),Z499,Z499⟩,⟨Z1456,(R (R Z7073 u16 16) u80 80),Z1456,Z1456⟩,(R Z2784 u120 120),Z4785⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6306 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1749 100),Z7388,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z3207 u110 110),(R Z4964 u62 62)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5385 u38 38) u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,Z6596,Z1128,Z1128⟩,⟨Z2235,Z7553,Z2235,Z2235⟩,Z3885⟩,⟨⟨Z300,(R Z5638 u48 48),Z300,Z300⟩,⟨Z1348,(R Z6805 u64 64),Z1348,Z1348⟩,(R u113 Z2552 113),Z4446⟩,⟨⟨(R u91 Z548 91),Z6080,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1497 93),Z7177,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u56 (R u24 Z2850 24) 56),(R Z4817 u38 38)⟩,⟨⟨Z932,(R (R (R Z6348 u16 16) u64 64) u80 80),Z932,Z932⟩,⟨(R u100 Z1852 100),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z3339,(R (R Z5024 u38 38) u48 48)⟩⟩,⟨⟨⟨Z141,(R Z5441 u62 62),Z141,Z141⟩,⟨Z1187,Z6656,Z1187,Z1187⟩,⟨(R u100 Z2283 100),Z7716,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R Z4044 u62 62)⟩,⟨⟨(R Z350 u103 103),(R (R Z5745 u48 48) u62 62),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u91 Z1393 91),Z6870,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u113 Z2603 113),(R Z4628 u103 103)⟩,⟨⟨Z581,Z6134,Z581,Z581⟩,⟨(R u29 Z1555 29),Z7221,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2990,(R (R Z4871 u38 38) u48 48)⟩,⟨⟨Z989,Z6410,Z989,Z989⟩,⟨Z1956,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1956,Z1956⟩,Z3460,(R Z5217 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5230 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z994 24),Z6426,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z7451 u16 16) u80 80),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3491⟩,⟨⟨(R Z165 u36 36),(R Z5459 u48 48),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1196 u88 88),Z6668,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2320 109),Z7723,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z4078⟩,⟨⟨(R u24 Z356 24),(R (R Z5796 u38 38) u42 42),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u91 Z1401 91),(R Z6909 u104 104),(R u91 Z1401 91),(R u91 Z1401 91)⟩,(R u113 Z2614 113),(R Z4686 u62 62)⟩,⟨⟨Z594,Z6172,Z594,Z594⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7265 u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R Z2996 u124 124),(R (R Z4887 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5296 u42 42) u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1017,Z6518,Z1017,Z1017⟩,⟨(R u109 Z2128 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3635⟩,⟨⟨(R u100 Z186 100),(R Z5519 u62 62),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u24 Z1215 24),Z6748,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R Z7801 u104 104),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,(R Z4280 u38 38)⟩,⟨⟨(R u1 Z408 1),(R Z5998 u104 104),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1432 60),(R Z7009 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2734,Z4769⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z6254,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7346,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 Z3072 60),(R Z4944 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5346,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z6560,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2198,(R (R Z7484 u16 16) u80 80),Z2198,Z2198⟩,Z3859⟩,⟨⟨Z277,(R Z5575 u62 62),Z277,Z277⟩,⟨Z1327,(R (R Z6782 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u113 Z2521 113),(R Z7851 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4362 u62 62)⟩,⟨⟨(R Z507 u78 78),(R (R Z6044 u16 16) u80 80),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1486 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z4794 u48 48)⟩,⟨⟨Z907,(R (R (R Z6318 u16 16) u80 80) u104 104),Z907,Z907⟩,⟨Z1765,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1765,Z1765⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z4973⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5397 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,(R Z6614 u104 104),Z1141,Z1141⟩,⟨Z2240,(R Z7608 u104 104),Z2240,Z2240⟩,Z3988⟩,⟨⟨Z323,(R Z5719 u38 38),Z323,Z323⟩,⟨Z1354,(R Z6817 u64 64),Z1354,Z1354⟩,(R u113 Z2557 113),(R Z4534 u48 48)⟩,⟨⟨(R u91 Z558 91),Z6092,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7191 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2921 113),(R Z4824 u62 62)⟩,⟨⟨(R Z958 u27 27),Z6366,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u100 Z1860 100),(R (R Z7421 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3359,(R Z5045 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5242 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z6436,Z998,Z998⟩,⟨Z1983,(R (R Z7455 u16 16) u80 80),Z1983,Z1983⟩,Z3500⟩,⟨⟨Z173,(R (R Z5476 u38 38) u48 48),Z173,Z173⟩,⟨Z1200,Z6680,Z1200,Z1200⟩,⟨(R u109 Z2324 109),(R Z7741 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z4190⟩,⟨⟨(R u24 Z363 24),(R (R (R Z5830 u48 48) u62 62) u103 103),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u91 Z1408 91),(R (R Z6935 u16 16) u80 80),(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2628,Z4735⟩,⟨⟨(R Z612 u80 80),Z6190,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z7271 u64 64) u104 104),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u91 Z3041 91),Z4922⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,(R Z6532 u64 64),Z1024,Z1024⟩,⟨Z2171,(R (R Z7472 u16 16) u80 80),Z2171,Z2171⟩,Z3644⟩,⟨⟨(R u1 Z195 1),Z5536,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z6755,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u113 Z2508 113),(R Z7808 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z4296 u48 48)⟩,⟨⟨(R u65 Z446 65),Z6008,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1442 91),Z7016,(R u91 Z1442 91),(R u91 Z1442 91)⟩,Z2777,(R Z4775 u38 38)⟩,⟨⟨(R Z773 u80 80),Z6270,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7362 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4950 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5365 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,(R Z6570 u104 104),Z1091,Z1091⟩,⟨Z2223,Z7490,Z2223,Z2223⟩,Z3868⟩,⟨⟨Z289,Z5602,Z289,Z289⟩,⟨Z1336,(R (R Z6787 u16 16) u80 80),Z1336,Z1336⟩,(R u49 Z2529 49),(R Z4388 u38 38)⟩,⟨⟨(R Z511 u78 78),Z6058,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1490 93),(R Z7106 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z4804 u38 38)⟩,⟨⟨Z923,(R (R Z6328 u16 16) u80 80),Z923,Z923⟩,⟨(R u100 Z1799 100),(R (R Z7407 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z4986 u48 48)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5410 u48 48) u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),(R Z6622 u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2269,(R Z7706 u104 104),Z2269,Z2269⟩,Z4006⟩,⟨⟨Z332,(R (R Z5727 u48 48) u103 103),Z332,Z332⟩,⟨Z1358,Z6834,Z1358,Z1358⟩,(R u49 Z2579 49),(R (R Z4592 u38 38) u103 103)⟩,⟨⟨Z568,Z6106,Z568,Z568⟩,⟨(R u93 Z1528 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2934 113),(R Z4833 u48 48)⟩,⟨⟨(R u91 Z967 91),Z6380,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7437 u16 16) u80 80),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z3385,(R Z5201 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5261 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z6494,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z2001 u37 37) u47 47),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,Z3564⟩,⟨⟨Z178,(R (R Z5486 u62 62) u103 103),Z178,Z178⟩,⟨(R u24 Z1206 24),Z6696,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2409 109),(R Z7769 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z4224 u103 103)⟩,⟨⟨(R u24 Z372 24),(R (R Z5970 u16 16) u80 80),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u91 Z1412 91),(R (R Z6941 u16 16) u80 80),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R (R Z2676 u120 120) u124 124),Z4740⟩,⟨⟨(R Z617 u80 80),(R Z6202 u104 104),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u60 Z3055 60),(R Z4929 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5329,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,(R Z6540 u104 104),Z1031,Z1031⟩,⟨Z2182,(R (R Z7476 u16 16) u80 80),Z2182,Z2182⟩,Z3684⟩,⟨⟨(R u65 Z232 65),(R (R Z5554 u38 38) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z6764 u16 16) u80 80),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u113 Z2512 113),Z7821,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4318⟩,⟨⟨(R u14 Z471 14),Z6018,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1450,(R (R Z7068 u16 16) u80 80),Z1450,Z1450⟩,(R Z2781 u120 120),(R Z4779 u48 48)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6296 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7376 u64 64) u104 104),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,Z3199,(R Z4958 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5371 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),Z6580,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2230,Z7516,Z2230,Z2230⟩,Z3882⟩,⟨⟨(R Z297 u78 78),(R (R Z5630 u62 62) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1344,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1344,Z1344⟩,(R u113 Z2549 113),(R Z4414 u62 62)⟩,⟨⟨(R u91 Z541 91),(R Z6070 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1494 93),(R (R Z7151 u64 64) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u56 (R u24 Z2844 24) 56),(R Z4808 u48 48)⟩,⟨⟨Z928,(R (R Z6342 u16 16) u80 80),Z928,Z928⟩,⟨(R u100 Z1846 100),(R (R Z7412 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3328,(R Z5005 u42 42)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5436 u42 42),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1155 24),Z6638,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2275,Z7712,Z2275,Z2275⟩,Z4028⟩,⟨⟨Z347,(R (R Z5736 u42 42) u62 62),Z347,Z347⟩,⟨(R u91 Z1390 91),(R Z6856 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u49 Z2590 49),(R (R Z4614 u38 38) u62 62)⟩,⟨⟨Z575,Z6118,Z575,Z575⟩,⟨(R u93 Z1535 93),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2978,(R Z4854 u48 48)⟩,⟨⟨(R u91 Z979 91),(R Z6400 u64 64),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u109 Z1905 109),(R (R Z7441 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3452,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5277 u38 38) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1006 24),Z6506,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3615⟩,⟨⟨(R u100 Z182 100),(R Z5512 u38 38),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z6716 u16 16) u80 80),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2482 u104 104) u110 110),Z7785,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z4254⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5980,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1427,Z6985,Z1427,Z1427⟩,(R u113 Z2719 113),Z4745⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z6228,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1654 u88 88),(R (R Z7303 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u60 Z3062 60),Z4938⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5335 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z6548,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2187 u110 110),(R (R Z7480 u16 16) u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3763⟩,⟨⟨Z247,(R (R Z5564 u62 62) u103 103),Z247,Z247⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z6771 u104 104),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u113 Z2516 113),(R Z7832 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4346⟩,⟨⟨Z500,Z6030,Z500,Z500⟩,⟨(R Z1465 u124 124),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R Z2786 u120 120),Z4788⟩,⟨⟨Z883,(R (R Z6308 u16 16) u80 80),Z883,Z883⟩,⟨(R u100 Z1750 100),(R (R Z7398 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R Z3208 u110 110),Z4968⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5388 u38 38) u62 62),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1131,(R Z6602 u104 104),Z1131,Z1131⟩,⟨Z2236,Z7582,Z2236,Z2236⟩,Z3886⟩,⟨⟨Z308,(R Z5641 u62 62),Z308,Z308⟩,⟨Z1349,Z6809,Z1349,Z1349⟩,(R u113 Z2553 113),(R Z4452 u48 48)⟩,⟨⟨(R u91 Z550 91),Z6082,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1498 93),(R Z7180 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u56 Z2852 56),(R Z4818 u103 103)⟩,⟨⟨Z933,Z6350,Z933,Z933⟩,⟨(R u100 Z1853 100),(R (R Z7417 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3351,(R (R Z5027 u38 38) u62 62)⟩⟩,⟨⟨⟨Z158,(R Z5455 u38 38),Z158,Z158⟩,⟨Z1191,Z6658,Z1191,Z1191⟩,⟨(R u100 Z2286 100),Z7718,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z4056⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5789 u38 38) u42 42) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u91 Z1394 91),(R Z6873 u64 64),(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u113 Z2604 113),(R (R Z4642 u62 62) u103 103)⟩,⟨⟨Z585,(R Z6138 u104 104),Z585,Z585⟩,⟨(R u29 Z1556 29),(R Z7240 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2991,(R (R Z4874 u38 38) u62 62)⟩,⟨⟨(R u24 Z990 24),Z6414,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1957,(R (R Z7447 u16 16) u80 80),Z1957,Z1957⟩,Z3463,(R Z5220 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5239 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z995 24),Z6428,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3495⟩,⟨⟨(R Z166 u36 36),(R (R Z5473 u38 38) u103 103),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1197 u88 88),(R Z6672 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2321 109),Z7730,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z4092 u103 103)⟩,⟨⟨Z357,(R (R Z5802 u38 38) u48 48),Z357,Z357⟩,⟨(R u91 Z1404 91),(R (R Z6917 u16 16) u80 80),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u113 Z2615 113),(R Z4688 u62 62)⟩,⟨⟨Z599,(R (R Z6174 u16 16) u80 80),Z599,Z599⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z7266 u104 104),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R Z2998 u124 124),(R Z4889 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z5301 u62 62),Z35,Z35⟩,⟨Z1018,Z6520,Z1018,Z1018⟩,⟨Z2133,(R (R Z7469 u16 16) u80 80),Z2133,Z2133⟩,Z3639⟩,⟨⟨(R u100 Z187 100),(R Z5533 u38 38),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z6749 u16 16) u80 80),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u49 Z2490 49),(R Z7803 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z4284 u103 103)⟩,⟨⟨(R u65 Z434 65),(R Z6000 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1433 60),(R Z7011 u104 104),(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2768,Z4770⟩,⟨⟨Z767,Z6256,Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7353,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R u60 Z3074 60) u64 64),(R Z4945 u42 42)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5347 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z6562,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2199,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2199,Z2199⟩,Z3860⟩,⟨⟨Z283,(R (R Z5579 u48 48) u62 62),Z283,Z283⟩,⟨Z1330,(R (R Z6784 u16 16) u80 80),Z1330,Z1330⟩,(R u49 Z2525 49),Z4370⟩,⟨⟨(R Z508 u78 78),Z6046,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1487 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2835 u120 120) u127 127),(R Z4797 u62 62)⟩,⟨⟨Z908,(R (R (R Z6320 u16 16) u80 80) u104 104),Z908,Z908⟩,⟨(R Z1787 u36 36),(R (R Z7404 u16 16) u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z4974 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5401 u42 42) u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),(R Z6616 u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2241,(R Z7610 u104 104),Z2241,Z2241⟩,Z3990⟩,⟨⟨Z328,(R (R Z5720 u38 38) u48 48),Z328,Z328⟩,⟨Z1355,(R Z6831 u104 104),Z1355,Z1355⟩,(R u113 Z2558 113),(R Z4536 u48 48)⟩,⟨⟨Z560,Z6094,Z560,Z560⟩,⟨(R u29 Z1505 29),(R (R Z7193 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2927 113),Z4827⟩,⟨⟨Z959,Z6368,Z959,Z959⟩,⟨(R u100 Z1864 100),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z3373,(R (R Z5049 u48 48) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5245 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z6442,Z999,Z999⟩,⟨Z1984,(R (R Z7456 u16 16) u80 80),Z1984,Z1984⟩,Z3505⟩,⟨⟨(R u100 Z174 100),(R (R Z5479 u38 38) u62 62),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z1203 24),Z6690,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2325 109),(R Z7745 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z4192⟩,⟨⟨(R u24 Z365 24),(R (R Z5841 u42 42) u62 62),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u91 Z1409 91),(R (R Z6936 u16 16) u80 80),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u60 (R u56 Z2646 56) 60),Z4736⟩,⟨⟨(R Z613 u80 80),Z6194,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z7292 u64 64),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u91 Z3045 91),Z4923⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5318 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z6534,Z1025,Z1025⟩,⟨Z2176,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2176,Z2176⟩,Z3645⟩,⟨⟨(R u65 Z221 65),(R Z5537 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z6756 u104 104),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u113 Z2509 113),(R Z7813 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z4306 u62 62)⟩,⟨⟨(R u65 Z447 65),Z6012,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1444 91),Z7019,(R u91 Z1444 91),(R u91 Z1444 91)⟩,Z2778,(R Z4776 u103 103)⟩,⟨⟨(R Z774 u80 80),Z6272,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7364,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 (R u93 Z3150 93) 109),Z4952⟩⟩,⟨⟨⟨Z88,(R Z5366 u42 42),Z88,Z88⟩,⟨Z1095,(R Z6572 u104 104),Z1095,Z1095⟩,⟨Z2224,Z7495,Z2224,Z2224⟩,Z3875⟩,⟨⟨Z292,(R Z5603 u48 48),Z292,Z292⟩,⟨Z1337,(R (R Z6788 u16 16) u80 80),Z1337,Z1337⟩,(R u49 Z2530 49),(R Z4390 u103 103)⟩,⟨⟨Z512,Z6062,Z512,Z512⟩,⟨(R u93 Z1491 93),(R Z7137 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2839 u103 103) u127 127),(R Z4805 u103 103)⟩,⟨⟨Z924,(R (R Z6330 u16 16) u80 80),Z924,Z924⟩,⟨(R u100 Z1800 100),(R (R Z7408 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z3313 u124 124) u127 127),(R Z4989 u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5422 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),(R Z6624 u104 104),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u100 Z2270 100),(R Z7707 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z4008⟩,⟨⟨Z334,(R (R Z5730 u62 62) u103 103),Z334,Z334⟩,⟨Z1359,Z6835,Z1359,Z1359⟩,(R u49 Z2587 49),(R (R Z4596 u38 38) u42 42)⟩,⟨⟨Z569,(R (R Z6110 u16 16) u80 80),Z569,Z569⟩,⟨(R u93 Z1530 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2939 113),(R Z4850 u38 38)⟩,⟨⟨Z968,Z6382,Z968,Z968⟩,⟨(R u100 Z1868 100),(R (R Z7438 u16 16) u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3422,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5262,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z6498,Z1003,Z1003⟩,⟨(R u56 Z2040 56),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z3566⟩,⟨⟨Z179,(R Z5494 u48 48),Z179,Z179⟩,⟨(R u24 Z1207 24),(R Z6698 u64 64),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2412 109),(R Z7772 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z4236 u48 48)⟩,⟨⟨Z380,Z5974,Z380,Z380⟩,⟨Z1413,(R (R Z6943 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2708 113),(R Z4742 u38 38)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6210,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1639,(R (R Z7300 u16 16) u80 80),Z1639,Z1639⟩,(R u60 Z3056 60),Z4931⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5331 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1035,Z6542,Z1035,Z1035⟩,⟨(R Z2183 u110 110),(R (R Z7477 u16 16) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3689⟩,⟨⟨(R u65 Z233 65),(R (R Z5559 u42 42) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z6766,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2513 113),Z7823,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4326⟩,⟨⟨Z488,Z6024,Z488,Z488⟩,⟨Z1451,(R (R Z7069 u16 16) u80 80),Z1451,Z1451⟩,(R Z2782 u120 120),(R Z4782 u62 62)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6298 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7377,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3202,Z4960⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5383 u38 38) u42 42),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z6586,Z1114,Z1114⟩,⟨Z2232,Z7517,Z2232,Z2232⟩,Z3883⟩,⟨⟨(R Z298 u78 78),(R Z5632 u42 42),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1345,Z6801,Z1345,Z1345⟩,(R u113 Z2550 113),Z4426⟩,⟨⟨(R u91 Z544 91),Z6074,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1495 93),(R Z7169 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u56 Z2846 56),(R Z4811 u62 62)⟩,⟨⟨Z930,(R (R Z6344 u16 16) u80 80),Z930,Z930⟩,⟨(R u100 Z1847 100),(R (R Z7413 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z3333,Z5006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5437,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),Z6648,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u100 Z2279 100),Z7713,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z4032 u48 48)⟩,⟨⟨(R Z348 u103 103),(R Z5738 u48 48),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u91 Z1391 91),(R Z6859 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u49 Z2591 49),(R (R Z4616 u38 38) u62 62)⟩,⟨⟨Z579,Z6126,Z579,Z579⟩,⟨(R Z1552 u78 78),Z7209,(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2979,(R (R Z4868 u38 38) u103 103)⟩,⟨⟨(R u91 Z980 91),Z6406,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u109 Z1906 109),(R (R Z7442 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3454,(R Z5213 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5280 u38 38) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1007 24),Z6508,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z2116 109),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3619⟩,⟨⟨(R u100 Z183 100),(R Z5514 u42 42),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z6723 u104 104),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R Z7797 u104 104),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z4256⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5986,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1428 60),Z6986,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2720 113),(R Z4746 u48 48)⟩,⟨⟨Z724,(R (R Z6234 u16 16) u80 80),Z724,Z724⟩,⟨(R Z1655 u80 80),(R (R Z7305 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 Z3066 60),Z4939⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5341,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),Z6552,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2188 u110 110),(R (R Z7481 u16 16) u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3830⟩,⟨⟨(R u14 Z261 14),(R Z5566 u42 42),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1307,Z6772,Z1307,Z1307⟩,⟨(R u113 Z2517 113),Z7833,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4348⟩,⟨⟨Z501,Z6034,Z501,Z501⟩,⟨(R u29 Z1473 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2787,(R Z4790 u38 38)⟩,⟨⟨Z894,(R (R Z6310 u16 16) u80 80),Z894,Z894⟩,⟨(R u100 Z1751 100),(R (R Z7400 u16 16) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z3209 u110 110),(R Z4970 u38 38)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5391 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1138,(R Z6604 u104 104),Z1138,Z1138⟩,⟨Z2237,Z7584,Z2237,Z2237⟩,Z3976⟩,⟨⟨Z309,(R (R Z5645 u48 48) u62 62),Z309,Z309⟩,⟨Z1350,(R Z6810 u104 104),Z1350,Z1350⟩,(R u113 Z2554 113),(R Z4462 u62 62)⟩,⟨⟨(R u91 Z554 91),Z6086,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1499 93),Z7181,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u56 (R u24 Z2853 24) 56),(R Z4819 u42 42)⟩,⟨⟨Z934,Z6352,Z934,Z934⟩,⟨(R u100 Z1854 100),(R (R Z7418 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3352,(R (R Z5031 u48 48) u103 103)⟩⟩,⟨⟨⟨Z162,(R Z5456 u103 103),Z162,Z162⟩,⟨Z1193,Z6660,Z1193,Z1193⟩,⟨(R Z2291 u124 124),Z7719,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z4060⟩,⟨⟨(R Z352 u103 103),(R (R Z5790 u38 38) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1395 91),(R (R Z6886 u16 16) u80 80),(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u113 Z2605 113),(R (R Z4644 u62 62) u103 103)⟩,⟨⟨(R Z588 u16 16),Z6146,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7241,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R Z2993 u124 124),(R Z4877 u103 103)⟩,⟨⟨Z991,Z6416,Z991,Z991⟩,⟨Z1960,(R (R Z7448 u16 16) u80 80),Z1960,Z1960⟩,Z3465,Z5224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5240 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z996 24),Z6430,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1975 u110 110),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3496⟩,⟨⟨(R Z167 u36 36),(R (R Z5474 u38 38) u42 42),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1198 u88 88),Z6674,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2322 109),Z7734,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z4104 u48 48)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z5809 u38 38) u48 48) u62 62),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u91 Z1406 91),(R (R Z6932 u16 16) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u113 Z2616 113),(R (R Z4704 u48 48) u62 62)⟩,⟨⟨Z605,Z6178,Z605,Z605⟩,⟨(R u93 Z1581 93),(R Z7269 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2999,(R Z4892 u62 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5305 u48 48) u62 62),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,Z6524,Z1019,Z1019⟩,⟨Z2164,(R (R Z7470 u16 16) u80 80),Z2164,Z2164⟩,Z3641⟩,⟨⟨Z188,(R Z5534 u103 103),Z188,Z188⟩,⟨(R u56 (R u24 Z1217 24) 56),Z6751,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u113 Z2506 113),(R Z7804 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z4288 u42 42)⟩,⟨⟨(R u65 Z440 65),Z6002,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1440 91),(R Z7012 u104 104),(R u91 Z1440 91),(R u91 Z1440 91)⟩,Z2769,Z4771⟩,⟨⟨(R Z771 u80 80),Z6258,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7355,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R u60 Z3075 60) u64 64),Z4946⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5350 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z6564,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2209,(R (R Z7486 u16 16) u80 80),Z2209,Z2209⟩,Z3861⟩,⟨⟨Z285,(R Z5600 u103 103),Z285,Z285⟩,⟨Z1333,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1333,Z1333⟩,(R u49 Z2526 49),Z4378⟩,⟨⟨Z509,Z6050,Z509,Z509⟩,⟨(R u93 Z1488 93),Z7082,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2836 u103 103) u120 120),Z4800⟩,⟨⟨Z920,(R (R Z6322 u16 16) u80 80),Z920,Z920⟩,⟨(R Z1788 u36 36),(R (R Z7405 u16 16) u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3306,(R Z4977 u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5403 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),(R Z6618 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2242,(R Z7622 u64 64),Z2242,Z2242⟩,Z3994⟩,⟨⟨Z329,(R (R Z5725 u42 42) u103 103),Z329,Z329⟩,⟨Z1356,Z6832,Z1356,Z1356⟩,Z2575,(R Z4546 u62 62)⟩,⟨⟨Z565,Z6096,Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2928 113),(R Z4829 u38 38)⟩,⟨⟨(R Z960 u27 27),Z6374,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z7435 u16 16) u80 80),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,Z3375,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5259 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1000 24),Z6444,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1987,(R (R Z7457 u16 16) u80 80),Z1987,Z1987⟩,Z3506⟩,⟨⟨(R u100 Z176 100),(R Z5482 u103 103),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u24 Z1204 24),Z6692,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2326 109),Z7752,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z4194⟩,⟨⟨Z366,(R (R Z5855 u48 48) u62 62),Z366,Z366⟩,⟨(R u91 Z1410 91),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u100 Z2664 100),Z4737⟩,⟨⟨(R Z614 u80 80),Z6196,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z3046 u124 124) u127 127),Z4926⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5321,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z6536,Z1029,Z1029⟩,⟨Z2177,(R (R Z7474 u16 16) u80 80),Z2177,Z2177⟩,Z3649⟩,⟨⟨(R u65 Z226 65),(R (R Z5551 u38 38) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z6757,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u113 Z2510 113),(R (R Z7814 u64 64) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4314⟩,⟨⟨Z455,Z6014,Z455,Z455⟩,⟨(R u91 Z1445 91),Z7024,(R u91 Z1445 91),(R u91 Z1445 91)⟩,Z2779,(R Z4777 u42 42)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6278,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7370 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u109 (R u93 Z3151 93) 109),Z4955⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5367,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z6576,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2225,Z7496,Z2225,Z2225⟩,Z3880⟩,⟨⟨(R Z294 u78 78),(R (R Z5623 u38 38) u62 62),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R (R Z6789 u16 16) u80 80),Z1341,Z1341⟩,(R u49 Z2531 49),(R Z4392 u103 103)⟩,⟨⟨Z519,Z6064,Z519,Z519⟩,⟨(R u93 Z1492 93),(R Z7145 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u56 Z2841 56),(R Z4806 u42 42)⟩,⟨⟨Z926,(R (R Z6334 u16 16) u80 80),Z926,Z926⟩,⟨(R u100 Z1801 100),(R (R Z7409 u16 16) u80 80),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R (R Z3314 u120 120) u127 127),(R Z5003 u38 38)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5426 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z6626 u64 64) u104 104),Z1148,Z1148⟩,⟨Z2272,(R Z7708 u104 104),Z2272,Z2272⟩,(R Z4016 u38 38)⟩,⟨⟨Z340,(R Z5732 u42 42),Z340,Z340⟩,⟨(R u91 Z1388 91),(R Z6838 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u49 Z2588 49),(R (R Z4602 u38 38) u48 48)⟩,⟨⟨Z573,(R (R Z6112 u16 16) u80 80),Z573,Z573⟩,⟨(R u93 Z1531 93),(R (R Z7198 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2942,(R Z4852 u42 42)⟩,⟨⟨(R u91 Z970 91),Z6386,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z7439 u16 16) u80 80),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,Z3434,(R Z5203 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5263 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R Z6502 u104 104),Z1004,Z1004⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,Z3613⟩,⟨⟨(R u100 Z180 100),(R Z5497 u62 62),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z6704,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2421 109),(R Z7774 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z4246 u62 62)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5976,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1425,(R (R Z6944 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2713 113),(R Z4743 u103 103)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6212,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,(R (R Z7301 u16 16) u80 80),Z1645,Z1645⟩,(R u60 Z3060 60),(R Z4935 u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5332 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),Z6544,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2184 u110 110),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3691⟩,⟨⟨(R u65 Z239 65),(R Z5560 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1287 93),Z6768,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2514 113),(R Z7829 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4334 u38 38)⟩,⟨⟨Z489,(R Z6026 u64 64),Z489,Z489⟩,⟨Z1453,(R (R Z7071 u16 16) u80 80),Z1453,Z1453⟩,(R Z2783 u120 120),Z4784⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6300 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7386,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z3206,(R Z4961 u48 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5384 u38 38),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1127,Z6588,Z1127,Z1127⟩,⟨Z2233,Z7518,Z2233,Z2233⟩,Z3884⟩,⟨⟨(R Z299 u78 78),(R (R Z5636 u42 42) u62 62),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1347,Z6802,Z1347,Z1347⟩,(R u113 Z2551 113),(R Z4436 u38 38)⟩,⟨⟨(R u91 Z546 91),Z6078,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1496 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u56 (R u24 Z2847 24) 56),Z4815⟩,⟨⟨Z931,(R (R (R Z6346 u16 16) u64 64) u80 80),Z931,Z931⟩,⟨(R u100 Z1848 100),(R (R Z7414 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3337,(R Z5007 u48 48)⟩⟩,⟨⟨⟨Z139,(R Z5438 u48 48),Z139,Z139⟩,⟨Z1186,Z6654,Z1186,Z1186⟩,⟨Z2281,Z7715,Z2281,Z2281⟩,(R Z4042 u62 62)⟩,⟨⟨(R Z349 u103 103),(R Z5741 u62 62),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u91 Z1392 91),(R (R Z6862 u64 64) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u113 Z2602 113),(R (R Z4624 u42 42) u103 103)⟩,⟨⟨Z580,Z6130,Z580,Z580⟩,⟨Z1553,(R Z7219 u104 104),Z1553,Z1553⟩,Z2989,(R (R Z4869 u38 38) u42 42)⟩,⟨⟨Z985,Z6408,Z985,Z985⟩,⟨(R Z1920 u103 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3456,(R Z5215 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5283 u38 38) u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1008 24),Z6510,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z2121 109),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3632⟩,⟨⟨Z184,Z5515,Z184,Z184⟩,⟨(R u24 Z1213 24),Z6729,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7799 u104 104),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z4258⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5988,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1429 60),Z6987,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2726 113),(R Z4749 u62 62)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6238,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u60 Z3067 60),Z4941⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5343 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),Z6554,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2189,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2189,Z2189⟩,Z3854⟩,⟨⟨(R Z270 u38 38),(R (R Z5570 u42 42) u62 62),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1321,(R (R Z6779 u16 16) u80 80),Z1321,Z1321⟩,⟨(R u113 Z2518 113),(R Z7839 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4350 u48 48)⟩,⟨⟨Z505,Z6038,Z505,Z505⟩,⟨(R u93 Z1484 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u63 (R u56 Z2795 56) 63),(R Z4791 u103 103)⟩,⟨⟨Z904,(R (R Z6314 u16 16) u80 80),Z904,Z904⟩,⟨(R u100 Z1753 100),(R (R Z7401 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z4971 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5392 u48 48) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,(R Z6606 u104 104),Z1139,Z1139⟩,⟨Z2238,(R Z7587 u64 64),Z2238,Z2238⟩,Z3984⟩,⟨⟨Z310,(R (R Z5717 u38 38) u103 103),Z310,Z310⟩,⟨Z1352,Z6813,Z1352,Z1352⟩,(R u113 Z2555 113),(R Z4520 u38 38)⟩,⟨⟨(R u91 Z555 91),Z6088,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1501 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u56 (R u24 Z2856 24) 56),Z4820⟩,⟨⟨Z936,Z6358,Z936,Z936⟩,⟨(R u100 Z1858 100),(R (R Z7419 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z3353,(R (R Z5034 u62 62) u103 103)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5457 u42 42),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1194,Z6664,Z1194,Z1194⟩,⟨(R u109 Z2318 109),Z7720,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z4062⟩,⟨⟨Z353,(R (R (R Z5791 u38 38) u48 48) u103 103),Z353,Z353⟩,⟨(R u91 Z1396 91),(R (R Z6902 u16 16) u80 80),(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R u113 Z2612 113),(R (R Z4656 u42 42) u48 48)⟩,⟨⟨(R Z590 u16 16),Z6154,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1567 29),Z7243,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2994 u124 124),(R (R Z4878 u48 48) u103 103)⟩,⟨⟨Z992,(R Z6418 u104 104),Z992,Z992⟩,⟨Z1969,(R (R Z7449 u16 16) u80 80),Z1969,Z1969⟩,Z3488,(R Z5227 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24879 ok24879)
