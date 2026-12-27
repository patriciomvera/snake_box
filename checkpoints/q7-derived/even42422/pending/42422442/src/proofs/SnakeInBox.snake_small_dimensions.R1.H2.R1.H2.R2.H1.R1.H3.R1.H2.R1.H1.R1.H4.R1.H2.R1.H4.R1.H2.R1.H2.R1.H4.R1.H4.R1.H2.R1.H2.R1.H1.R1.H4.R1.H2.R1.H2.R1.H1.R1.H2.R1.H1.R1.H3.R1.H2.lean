import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25749 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 918844288233209928) (lf 155655) (lf 155655)) (node (lf 3154468875) (lf 9371909859828724056118) (lf 3154468875) (lf 3154468875)) (node (lf 15034097868) (lf 96768163627040) (lf 15034097868) (lf 15034097868)) (lf 135256306679992)) (node (node (lf 109961364447364) (lf 8264952076524132401176) (lf 109961364447364) (lf 109961364447364)) (node (lf 93091568025198314593337380) (lf 138001998282822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321693) (lf 114361021808678) (lf 6510321693) (lf 6510321693)) (lf 3408175)) (node (node (lf 99516071190661) (lf 7822338307344378200092) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584834534455200006170) (lf 6789140484234552836104) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315693637) (lf 134153707094086) (lf 7315693637) (lf 7315693637)) (lf 3342691)) (node (node (lf 120956816359564) (lf 7896026213243641315372) (lf 120956816359564) (lf 120956816359564)) (node (lf 8486466154191170060422) (lf 936849886958518284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449960495) (lf 918841536836894748))) (node (node (node (lf 7158066364012550996100) (lf 1008922877850550356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 138000521560072) (lf 130304007577771) (lf 130304007577771)) (node (lf 134704470319301) (lf 12348489760) (lf 134704470319301) (lf 134704470319301)) (lf 14093884494345342271550)) (node (node (lf 95118293049483) (lf 8265096191712208519192) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002839869819446395028) (lf 1130537660042870852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523620447) (lf 8707908129171172032550) (lf 8523620447) (lf 8523620447)) (lf 3391803)) (node (node (lf 10256777044238889312262) (lf 1008900880973791272) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1548461) (lf 1062946278210371592) (lf 1548461) (lf 1548461)) (lf 7449944167) (lf 3375485)) (node (node (lf 352291) (lf 7379508373079091216430) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 936849887092736014) (lf 114912455598217) (lf 114912455598217)) (lf 24696963180) (lf 109964249595944))) (node (node (node (lf 13221601413) (lf 7822122132363240767512) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 16845537300) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 15838576672) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3514795)) (node (node (lf 11745222791) (lf 6641602571436743295004) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 16846340214) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556802080) (lf 16510222454) (lf 193520556802080) (lf 193520556802080)) (lf 3539277)) (node (node (lf 1253401) (lf 900819985864507432) (lf 1253401) (lf 1253401)) (node (lf 17181376688) (lf 1098992667415445512) (lf 17181376688) (lf 17181376688)) (lf 1908841) (lf 734172511369134104)) (node (node (lf 8412526040113556504708) (lf 9371864819434403758126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 91269397528596) (lf 59928551661581) (lf 59928551661581)) (lf 13724904574675183108148) (lf 963864884029186092))) (node (node (node (lf 11208417415) (lf 7527046284777389129752) (lf 11208417415) (lf 11208417415)) (node (lf 11879702701) (lf 1130504672546062372) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955020955674) (lf 11812503588) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3522845)) (node (node (lf 29139004465171) (lf 7379508363183486566428) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107974297) (lf 8707529810309797806088) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 8707908139066776682552) (lf 1990887) (lf 1990887)) (lf 3440987)) (node (node (lf 101715094462601) (lf 1144031961552699432) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907840344261) (lf 8781289767206029213708) (lf 125907840344261) (lf 125907840344261)) (lf 893035) (lf 1008913529116033048)) (node (node (lf 1035927981061849222) (lf 7896161325630509187124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 1153051256911921172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781975) (lf 900827139937992756)))) (node (node (node (node (lf 1204357) (lf 954875276826345539) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 9371954905720602493000) (lf 11611234443) (lf 11611234443)) (node (lf 5839151123) (lf 1071947978161569824) (lf 5839151123) (lf 5839151123)) (lf 2056435)) (node (node (lf 13624254603) (lf 7822239225953552613400) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 138004548419692) (lf 101716973740181) (lf 101716973740181)) (node (lf 761933) (lf 140749300875302) (lf 761933) (lf 761933)) (lf 3522863)) (node (node (lf 117108525670533) (lf 7896161312436369653788) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466539) (lf 1153011673687425032) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 15839395948) (lf 15906709733) (lf 15906709733)) (lf 3309929)) (node (node (lf 14966513807) (lf 9371846803936382615596) (lf 14966513807) (lf 14966513807)) (node (lf 40136939708425) (lf 1062963870664851468) (lf 40136939708425) (lf 40136939708425)) (lf 909359) (lf 963856087936163868))) (node (node (node (lf 4630585349) (lf 1008923977362178134) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 1130531058946473992) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704470204565) (lf 1098979471933243424) (lf 134704470204565) (lf 134704470204565)) (lf 1148555360443678942)) (node (node (lf 112710479093893) (lf 9371954879332323426328) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772796967) (lf 1130533262130511942) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101321431) (lf 9076870032243798425638) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 10268893319) (lf 900815587817930792) (lf 10268893319) (lf 10268893319)) (node (lf 12684992669) (lf 936849886690082824) (lf 12684992669) (lf 12684992669)) (lf 7986798631) (lf 3473789)) (node (node (lf 1466531) (lf 8264952088618760306734) (lf 1466531) (lf 1466531)) (node (lf 936859236700815496) (lf 1153051256509267982) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577896691) (lf 123151745089571))) (node (node (node (lf 1543577607) (lf 774702701744554008) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221931) (lf 16845766688) (lf 131403519221931) (lf 131403519221931)) (node (lf 999917328870719638) (lf 2097184) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244301)) (node (node (lf 2214715401) (lf 7895981168451274506268) (lf 2214715401) (lf 2214715401)) (node (lf 1107986675685277862) (lf 140754334613612) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709958095056) (lf 140753059053672) (lf 123709958095056) (lf 123709958095056)) (lf 3539279)) (node (node (lf 31337759301641) (lf 918844280247222312) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 130851011411976) (lf 614467) (lf 614467)) (lf 13282128667113555558440) (lf 878296495538143256)) (node (node (lf 30239321546759) (lf 9371909855430677545006) (lf 30239321546759) (lf 30239321546759)) (node (lf 12249124504285601153036) (lf 1062946279015677972) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16443547829) (lf 1008913530458210348))) (node (node (node (lf 1677795333) (lf 9371720692151699734552) (lf 1677795333) (lf 1677795333)) (node (lf 12282405043) (lf 1130537657895387172) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 101166076067876) (lf 2056413) (lf 2056413)) (lf 3309861)) (node (node (lf 46732801155093) (lf 9371756723147742019612) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 738665108095631368) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 1153052358839484472) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 101165338640532) (lf 7895990184446622285868) (lf 101165338640532) (lf 101165338640532)) (node (lf 8412670172896167502018) (lf 114358604791820) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315497005) (lf 107212853018652)) (node (node (lf 57727112241189) (lf 9371909858729212428340) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449698319) (lf 11812388886) (lf 7449698319) (lf 7449698319)) (lf 17249001717) (lf 963869282075697204)))) (node (node (node (node (lf 1204359) (lf 1008918477656555596) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 8265105227498765598796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 13960085536) (lf 16309215443) (lf 16309215443)) (lf 208914994659388)) (node (node (lf 1155085) (lf 7822320290746845429784) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 1130533261190987832) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305037) (lf 8707691956389057855526) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 7822122132367603810436) (lf 9371909845535072895004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 91268592222216) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 140753864622196) (lf 16443613413) (lf 16443613413)) (lf 3457393)) (node (node (lf 1818766) (lf 9371864818334892130348) (lf 1818766) (lf 1818766)) (node (lf 1477237857281671176) (lf 8707908114877520871436) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 139654017663206) (lf 1008913529384468508))) (node (node (node (lf 4630683653) (lf 1144037463741677664) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 1130484879725854732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098995421161226388) (lf 13153894432) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105569)) (node (node (lf 918820095354028164) (lf 819740897712603164) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855654) (lf 1703963) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827031) (lf 1098979475960266808) (lf 1827031) (lf 1827031)) (lf 3162439)) (node (node (lf 118207768879239) (lf 1144009971319816232) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685090993) (lf 8781478916191355863048) (lf 12685090993) (lf 12685090993)) (lf 15638257863) (lf 3383707)) (node (node (lf 88255274414891845003001860) (lf 7822239238048180518958) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249731208) (lf 9932374036) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577880243) (lf 139648916504616))) (node (node (node (lf 4765048839) (lf 918817891967893528) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 262171) (lf 96218744414351) (lf 96218744414351)) (node (lf 778333) (lf 140753998102560) (lf 778333) (lf 778333)) (lf 3277079)) (node (node (lf 149535728975880) (lf 6715398554930970476572) (lf 149535728975880) (lf 149535728975880)) (node (lf 31339772813353) (lf 8781280757807751200776) (lf 31339772813353) (lf 31339772813353)) (node (lf 140752589652176) (lf 1044949475108126776) (lf 140752589652176) (lf 140752589652176)) (lf 3473749)) (node (node (lf 31338296188937) (lf 954875276826345512) (lf 31338296188937) (lf 31338296188937)) (node (lf 1663171) (lf 8707908112678497615880) (lf 1663171) (lf 1663171)) (lf 1925227) (lf 918823944382414872)) (node (node (lf 88859811120685952419553314) (lf 8264961099116549947444) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 130306155323589) (lf 108861583835156) (lf 130306155323589) (lf 130306155323589)) (lf 69826975031351) (lf 918841538044854318))) (node (node (node (lf 79791760605869319544422404) (lf 7822203197156533583896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16308953267) (lf 1130504672680280102) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 108862657576996) (lf 1728715) (lf 1728715)) (lf 3457321)) (node (node (lf 99516071190675) (lf 7896026204447548293148) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515673) (lf 114358336356360) (lf 1515673) (lf 1515673)) (node (lf 1597603) (lf 13960249412) (lf 1597603) (lf 1597603)) (lf 3490145)) (node (node (lf 1286173) (lf 7379508371979579588652) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 8707601870102859120652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307833233612) (lf 878297595318222876)) (node (node (lf 31338833158153) (lf 8265042165009354391606) (lf 31338833158153) (lf 31338833158153)) (node (lf 1504262753647902734) (lf 747687700647411744) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 17249001657) (lf 1008913530995081268)))) (node (node (node (node (lf 1335435) (lf 1144026468625399884) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059404) (lf 9371954912317672259668) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135043605) (lf 130853695766560) (lf 64327135043605) (lf 64327135043605)) (lf 1720444884563640414)) (node (node (lf 5167620109) (lf 7896125281440327368728) (lf 5167620109) (lf 5167620109)) (node (lf 134702322458773) (lf 13153894427) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832738461) (lf 1044949473900167206) (lf 14832738461) (lf 14832738461)) (lf 3178809)) (node (node (lf 7822230220957885309060) (lf 900814488306286632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094009373) (lf 1153012773199069192) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 1153052362329145452) (lf 16443547813) (lf 16443547813)) (lf 3252619)) (node (node (lf 6509830173) (lf 8265105209906579554348) (lf 6509830173) (lf 6509830173)) (node (lf 128107132035271) (lf 9529720846) (lf 128107132035271) (lf 128107132035271)) (lf 139654017630382) (lf 94568939094056))) (node (node (node (lf 11074084997) (lf 6641530511643681980440) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 1130512367651176462) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003847) (lf 130855843250208) (lf 65426781003847) (lf 65426781003847)) (lf 3326211)) (node (node (lf 1171471) (lf 963856087935942684) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 16846225512) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585320401457348640) (lf 1704112) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391821)) (node (node (lf 12282159239) (lf 954862082686615592) (lf 12282159239) (lf 12282159239)) (node (lf 12617973936) (lf 108860778528776) (lf 12617973936) (lf 12617973936)) (lf 16040911015) (lf 3506559)) (node (node (lf 810742502000967812) (lf 8265042160611307880494) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 140747420729364) (lf 15772262603) (lf 15772262603)) (lf 7852679253) (lf 918841537910636588))) (node (node (node (lf 13355786375) (lf 1143997876691861528) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082866342) (lf 138004682096672) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 778323) (lf 8560036937906308562980) (lf 778323) (lf 778323)) (lf 3391773)) (node (node (lf 12013723795) (lf 7895990175650529263644) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423445291048) (lf 1152999579059339272) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1990885) (lf 127555697705016) (lf 1990885) (lf 1990885)) (lf 3473751)) (node (node (lf 10330428900450345598984) (lf 963886874261880872) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681079912863791333380) (lf 1153051256106614792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943819) (lf 963853888912908312)) (node (node (lf 127005875364007) (lf 7822338320538517733428) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 127553281785876) (lf 130306155323533) (lf 130306155323533)) (lf 16577880247) (lf 1008901980485607470))) (node (node (node (lf 900803497552822404) (lf 6715425574329711493144) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864357) (lf 1130534359494672422) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 1153049058962374692) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 117110136283283) (lf 7822320292945868685340) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 1071931485487104008) (lf 516139) (lf 516139)) (node (lf 7852597349) (lf 1153051260133146692) (lf 7852597349) (lf 7852597349)) (lf 3195235)) (node (node (lf 85837127663781805736280076) (lf 8264952087519248678956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 8781397853597086302220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1067481769849749676) (lf 878301993364799516)) (node (node (lf 10920724715757726105608) (lf 7896161326730020814902) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 123709085556937) (lf 1044925280483049504) (lf 123709085556937) (lf 123709085556937)) (lf 16443580601) (lf 954870335600754742))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008916274136809539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 9371954895824997842998) (lf 7181033515) (lf 7181033515)) (node (lf 15034097864) (lf 828753594659684384) (lf 15034097864) (lf 15034097864)) (lf 140753999036600)) (node (node (lf 1006739467) (lf 9371756720948718764056) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 16846028976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820749) (lf 11812519974) (lf 6241820749) (lf 6241820749)) (lf 3440943)) (node (node (lf 117108257235077) (lf 7896125283639350624284) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 90169080578056) (lf 1548467) (lf 1548467)) (node (lf 7852564549) (lf 17181491270) (lf 7852564549) (lf 7852564549)) (lf 3178857)) (node (node (lf 120958896808084) (lf 8264961094718503436332) (lf 120958896808084) (lf 120958896808084)) (node (lf 1035945575395639430) (lf 101164465455116) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8523735143) (lf 954852741669879836))) (node (node (node (lf 872488965) (lf 1144030862041055299) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1130512367248523272) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 1044936275599491104) (lf 117112149942421) (lf 117112149942421)) (lf 141304358887647)) (node (node (lf 112710479093899) (lf 9371900836136794882072) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857884217955877012) (lf 13288128539) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778327) (lf 1153049059096592422) (lf 778327) (lf 778327)) (lf 3522875)) (node (node (lf 10268893331) (lf 1144008871808172072) (lf 10268893331) (lf 10268893331)) (node (lf 1548445) (lf 1098975075229401096) (lf 1548445) (lf 1548445)) (lf 7047274567) (lf 3391869)) (node (node (lf 1351843) (lf 7527082325669036064814) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 8781478919489890746382) (lf 128106595131529) (lf 128106595131529)) (lf 24696963176) (lf 112163272884264))) (node (node (node (lf 11074183301) (lf 7895909108658213191704) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 1130537656821645332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 15972810784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3547567)) (node (node (lf 95667109314694) (lf 6715389547731715719196) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418967) (lf 2097403) (lf 135801968418967) (lf 135801968418967)) (node (lf 141302345490641) (lf 2097328) (lf 141302345490641) (lf 141302345490641)) (lf 3359055)) (node (node (lf 18143619768341) (lf 963870381587218472) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 140751448113160) (lf 1597507) (lf 1597507)) (lf 7047274537) (lf 878287699444989976)) (node (node (lf 1368103) (lf 8265096203806836424750) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153092) (lf 8781397857995132813332) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16443662549) (lf 1008900880973791267))) (node (node (node (lf 13355901063) (lf 7822194189957278826520) (lf 13355901063) (lf 13355901063)) (node (lf 11879694508) (lf 16845668388) (lf 11879694508) (lf 11879694508)) (node (lf 1827037) (lf 1044931881579905060) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 46731190509587) (lf 7527082315773431414812) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639157) (lf 8781316786604770230280) (lf 12416639157) (lf 12416639157)) (node (lf 1892547) (lf 1153049060304551992) (lf 1892547) (lf 1892547)) (lf 3473755)) (node (node (lf 101715094446217) (lf 1144037459110920232) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342661) (lf 666609712812425228) (lf 112713432342661) (lf 112713432342661)) (lf 893029) (lf 1143997876692082712)) (node (node (lf 8486322024707295297670) (lf 8265096207105371308084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 1153052356423565332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781943) (lf 918833290969448500)))) (node (node (node (node (lf 1335429) (lf 954875284275494988) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 7896161338824648720460) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 1098969576328445984) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 11476787339) (lf 7896026202248525037592) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 138004682637422) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241755165) (lf 936849888703348774) (lf 6241755165) (lf 6241755165)) (lf 3375413)) (node (node (lf 117110136348821) (lf 8265096193911231774748) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056371) (lf 792724803009429512) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 2097360) (lf 16443580645) (lf 16443580645)) (lf 3285391)) (node (node (lf 1228942) (lf 7822338316140471222316) (lf 1228942) (lf 1228942)) (node (lf 57729259986953) (lf 1098992667683880972) (lf 57729259986953) (lf 57729259986953)) (lf 8523735087) (lf 963877533110681628))) (node (node (node (lf 2483134469) (lf 1144031961552699459) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1130533257969762312) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364932) (lf 1107986671322202144) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249067233)) (node (node (lf 112711552835717) (lf 774704900767809564) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 1130538759688732742) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114603743) (lf 114361558761528) (lf 17114603743) (lf 17114603743)) (lf 3195205)) (node (node (lf 12282175639) (lf 954858784151683112) (lf 12282175639) (lf 12282175639)) (node (lf 4228309039) (lf 101164197019656) (lf 4228309039) (lf 4228309039)) (lf 6912794663) (lf 3506557)) (node (node (lf 1351717) (lf 9371756733043346669614) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 96766955618324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662547) (lf 123156241842216))) (node (node (node (lf 2617319431) (lf 783709901133512728) (lf 2617319431) (lf 2617319431)) (node (lf 97318524477583) (lf 138001057775648) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951382) (lf 140753058463776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408145)) (node (node (lf 2214699017) (lf 8264916049926136627228) (lf 2214699017) (lf 2214699017)) (node (lf 1107986675685277846) (lf 6789032397843495747592) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 140752589668572) (lf 140753327489132) (lf 140752589668572) (lf 140752589668572)) (lf 3375445)) (node (node (lf 18143619751945) (lf 954873077803057192) (lf 18143619751945) (lf 18143619751945)) (node (lf 680003) (lf 134149546344456) (lf 680003) (lf 680003)) (lf 15638257865) (lf 878297595049787416)) (node (node (lf 56628540153895) (lf 9371954891426951331886) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 936849887495389204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443416757) (lf 1144008874291871788))) (node (node (node (lf 2751668233) (lf 6641611576436974796824) (lf 2751668233) (lf 2751668233)) (node (lf 12148170899) (lf 140754334023716) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 8560118002699601379364) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 29139004465157) (lf 7379517370382741323804) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416622745) (lf 747672307484590088) (lf 12416622745) (lf 12416622745)) (node (lf 1925283) (lf 108864805060676) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 101165338640520) (lf 8264925065921484406828) (lf 101165338640520) (lf 101165338640520)) (node (lf 7822338331541218279556) (lf 9395503116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315497005) (lf 774708756574732316)) (node (node (lf 31338833174537) (lf 9371954894725486215220) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449665551) (lf 8781478923887937257494) (lf 7449665551) (lf 7449665551)) (lf 16577896681) (lf 963877534721294388)))) (node (node (node (node (lf 1335431) (lf 1008918473160097859) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 9371909871923351961676) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1441824) (lf 14430134419) (lf 14430134419)) (lf 208914457788476)) (node (node (lf 1946263563) (lf 8265042148516679974936) (lf 1946263563) (lf 1946263563)) (node (lf 101716973625493) (lf 1130534360702631992) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101304989) (lf 8781478932684030279718) (lf 15101304989) (lf 15101304989)) (lf 3408183)) (node (node (lf 7822230220957885309074) (lf 9371954881531346681884) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074925) (lf 8560036922513145774088) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 130857722298476) (lf 15906676933) (lf 15906676933)) (lf 3482023)) (node (node (lf 14899396750) (lf 7896161321232462676012) (lf 14899396750) (lf 14899396750)) (node (lf 114912455614661) (lf 1153051256375050252) (lf 114912455614661) (lf 114912455614661)) (lf 1144045712696983726) (lf 1144003926019784732))) (node (node (node (lf 4630814725) (lf 702645107438092312) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 138000521592844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 13288128544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 918828891447050372) (lf 900805692213231644) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 2056400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2089183) (lf 140749837828152) (lf 2089183) (lf 2089183)) (lf 3260743)) (node (node (lf 118209782161559) (lf 819754091852234792) (lf 118209782161559) (lf 118209782161559)) (node (lf 17248526521) (lf 1153022668803866632) (lf 17248526521) (lf 17248526521)) (lf 15638257831) (lf 3408255)) (node (node (lf 99517413499013) (lf 7896026214343152943150) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1062930883167911956) (lf 1663051) (lf 1663051)) (lf 16309182643) (lf 139651063988264))) (node (node (node (lf 9597689991) (lf 954846689523728408) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 2056224) (lf 131403384971407) (lf 131403384971407)) (node (lf 761939) (lf 792724804888477732) (lf 761939) (lf 761939)) (lf 3408153)) (node (node (lf 149535728959496) (lf 7379481341585722294300) (lf 149535728959496) (lf 149535728959496)) (node (lf 31339772813337) (lf 6789041405042750504968) (lf 31339772813337) (lf 31339772813337)) (node (lf 106994141370981130044981282) (lf 1062963873617641528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 84626873552489231146975240) (lf 963882476215304232) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1728707) (lf 9003056017858387312648) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 918817891968114712)) (node (node (lf 88859811084653856798556166) (lf 7822320306140008218676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1062963871201722388) (lf 114912724033677) (lf 114912724033677)) (lf 13798732086116386390102) (lf 954858784151855150))) (node (node (node (lf 110511187370119) (lf 7895990173451506008088) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929043885775664726162) (lf 1130512369261789222) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 13959987236) (lf 2056403) (lf 2056403)) (lf 3244331)) (node (node (lf 117108257235091) (lf 8264961085922410414108) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 9127067656) (lf 516157) (lf 516157)) (node (lf 8929278100447367282850) (lf 1062963874422947908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 18143888187405) (lf 7527082324569524437036) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 6789149493632830849036) (lf 1630279) (lf 1630279)) (lf 130307833233580) (lf 810737553593761820)) (node (node (lf 57728185999397) (lf 7822338321638029361206) (lf 57728185999397) (lf 57728185999397)) (node (lf 1504262754990112782) (lf 96768029392928) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 16577798329) (lf 1144013269854871604)))) (node (node (node (node (lf 1597579) (lf 963886874261880899) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856010252) (lf 9371954913417183887446) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12544308438262509879364) (lf 134152230699040) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1720444884563640382)) (node (node (lf 5167751181) (lf 8265060162915189489688) (lf 5167751181) (lf 5167751181)) (node (lf 6936804533563976614036) (lf 16845930564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826911) (lf 1062963872409681958) (lf 1826911) (lf 1826911)) (lf 3211577)) (node (node (lf 1237015) (lf 918828887084204072) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 828759097586679816) (lf 499757) (lf 499757)) (node (lf 15369543845) (lf 1153055660864077932) (lf 15369543845) (lf 15369543845)) (lf 3449251)) (node (node (lf 6509830169) (lf 9371909854331165917228) (lf 6509830169) (lf 6509830169)) (node (lf 114912455614601) (lf 1071934784021987342) (lf 114912455614601) (lf 114912455614601)) (lf 1144045712696983726) (lf 98960543219752))) (node (node (node (lf 13221568645) (lf 6715317487938654404632) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 16845488142) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 134154378182688) (lf 65426780905495) (lf 65426780905495)) (lf 3416479)) (node (node (lf 122891) (lf 1008892084880736284) (lf 122891) (lf 122891)) (node (lf 101717107957927) (lf 16846258284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457348640) (lf 127557308907624) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440973)) (node (node (lf 14429642887) (lf 963869282075574312) (lf 14429642887) (lf 14429642887)) (node (lf 140750106329264) (lf 13959757832) (lf 140750106329264) (lf 140750106329264)) (lf 16577781959) (lf 3539327)) (node (node (lf 1026919682631049378) (lf 7822338317239982850094) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 792723704303091732) (lf 13758980235) (lf 13758980235)) (lf 7852679221) (lf 954857689941966892))) (node (node (node (lf 10134610055) (lf 6420241640352802766872) (lf 10134610055) (lf 10134610055)) (node (lf 1071953480082866318) (lf 17181925408) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 778315) (lf 8707610890496253411364) (lf 778315) (lf 778315)) (lf 3440925)) (node (node (lf 14161436819) (lf 8264925057125391384604) (lf 14161436819) (lf 14161436819)) (node (lf 11511025036863824265240) (lf 666607513789169672) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876163) (lf 129754720993336) (lf 1876163) (lf 1876163)) (lf 3490135)) (node (node (lf 10330428900450345582600) (lf 1008922871206674472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97926681115941660810297348) (lf 9076870015751124008968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943787) (lf 1008889885857439768)) (node (node (lf 819750800901554310) (lf 7896125296833490157620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898132676) (lf 17181081620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114783975) (lf 1008913530592428078))) (node (node (node (lf 109960357789828) (lf 7379508360984463310872) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 140754334040102) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321749) (lf 9003074047650059616292) (lf 6510321749) (lf 6510321749)) (lf 3506477)) (node (node (lf 86321931657349) (lf 7896107269240841109532) (lf 86321931657349) (lf 86321931657349)) (node (lf 516123) (lf 140746615422984) (lf 516123) (lf 516123)) (node (lf 7047258181) (lf 13960265798) (lf 7047258181) (lf 7047258181)) (lf 3228003)) (node (node (lf 85837127663780156267462668) (lf 9371756731943835041836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035945575462789314) (lf 114361021595660) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 130307430383788) (lf 900805692213452828)) (node (node (lf 10920940896786378424328) (lf 8265096208204882935862) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 123159329734856) (lf 1062939679260966944) (lf 123159329734856) (lf 123159329734856)) (lf 17248886969) (lf 1008906378532118582))))) (node (node (node (node (node (lf 1106053) (lf 1008916280780783688) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 8265096218100487585864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329734856) (lf 11140382752) (lf 123159329734856) (lf 123159329734856)) (lf 140753864818872)) (node (node (lf 9597722763) (lf 7379517368183718068248) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 2056368) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761941) (lf 1044931881714122790) (lf 761941) (lf 761941)) (lf 3457327)) (node (node (lf 117110136316053) (lf 8265060165114212745244) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 8560027915313891016712) (lf 1548459) (lf 1548459)) (node (lf 7852564517) (lf 9003056051943247773766) (lf 7852564517) (lf 7852564517)) (lf 3211625)) (node (node (lf 120958896808076) (lf 9371765739143089799212) (lf 120958896808076) (lf 120958896808076)) (node (lf 1646665) (lf 8560117989505461846028) (lf 1646665) (lf 1646665)) (lf 1040495) (lf 954848888547205148))) (node (node (node (lf 1409359877) (lf 1144030866671910996) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 9127026696) (lf 130304007577765) (lf 130304007577765)) (node (lf 134705007206597) (lf 1062950674377408544) (lf 134705007206597) (lf 134705007206597)) (lf 1153061709118619870)) (node (node (lf 112711552835723) (lf 8265105198911463276568) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 16845946950) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604055) (lf 9003074048749571244070) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 100615582834835) (lf 810743593928343592) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058221) (lf 140749300629512) (lf 12685058221) (lf 12685058221)) (lf 7047274535) (lf 3416479)) (node (node (lf 1368227) (lf 7822230230848925761582) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 1062963870799069198) (lf 128107132035209) (lf 128107132035209)) (lf 24696946792) (lf 116561319460904))) (node (node (node (lf 13221666949) (lf 8264843990133075312664) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510375) (lf 10066550806) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804116066455) (lf 16375513120) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 1006739465) (lf 7527046286976412385308) (lf 1006739465) (lf 1006739465)) (node (lf 135801968320663) (lf 1130533264412213352) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345474257) (lf 1062977067220303976) (lf 141302345474257) (lf 141302345474257)) (lf 3408207)) (node (node (lf 31337759301653) (lf 1008906378532012072) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 127552476479496) (lf 565315) (lf 565315)) (lf 7047258153) (lf 89620398538776)) (node (node (lf 30239724216359) (lf 9371900848231422787630) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052438445024641036) (lf 9002758786880050085908) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16443662517) (lf 1008900885470511148))) (node (node (node (lf 13356032135) (lf 7895981166252251250712) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1130533259848810532) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 1062946280089419812) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 29139004497941) (lf 7896017197248293535772) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 9002677715489687502856) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 1153051259327840312) (lf 1892515) (lf 1892515)) (lf 3490139)) (node (node (lf 828746454143238280) (lf 6641611587432091074604) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377247941) (lf 81373255860236) (lf 125908377247941) (lf 125908377247941)) (lf 893005) (lf 1144021517937393688)) (node (node (lf 31338833174565) (lf 9371900851529957670964) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898083468) (lf 96767089836054) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577650871) (lf 918833285130903604)))) (node (node (node (node (lf 1597573) (lf 963882476215304259) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 8265096220299510841420) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 140748628738080) (lf 16309199059) (lf 16309199059)) (lf 208914994790492)) (node (node (lf 13624270987) (lf 8264961083723387158552) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 1130512370469748792) (lf 134702322573477) (lf 134702322573477)) (node (lf 761885) (lf 101166210285606) (lf 761885) (lf 761885)) (lf 3391797)) (node (node (lf 117110136283269) (lf 9371900838335818137628) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 6789149491433807593480) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 1062977069367787624) (lf 15638241477) (lf 15638241477)) (lf 3375473)) (node (node (lf 14899396750) (lf 7896125292435443646508) (lf 14899396750) (lf 14899396750)) (node (lf 57729259970569) (lf 140751448145932) (lf 57729259970569) (lf 57729259970569)) (lf 140203773485231) (lf 1008895937198424092))) (node (node (node (lf 4630618117) (lf 1144031966183538774) (lf 4630618117) (lf 4630618117)) (node (lf 6936768500368374268044) (lf 1130534357481406472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 990909030104334484) (lf 140749836845088) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105599)) (node (node (lf 112711552966797) (lf 783712100156768284) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 140750776483867) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843423) (lf 12349472824) (lf 1843423) (lf 1843423)) (lf 3227973)) (node (node (lf 14429659287) (lf 963865983540641832) (lf 14429659287) (lf 14429659287)) (node (lf 8523341879) (lf 8560117987306438590472) (lf 8523341879) (lf 8523341879)) (lf 16040927463) (lf 3539325)) (node (node (lf 29140078370853) (lf 7379517380278345973806) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044945627757707400) (lf 828743699054985236) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662515) (lf 123151745310760))) (node (node (node (lf 4764803079) (lf 810731499300388888) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 13958905883) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108003719927611542) (lf 140753326932000) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457297)) (node (node (lf 149534520999944) (lf 9371720694350722990108) (lf 149534520999944) (lf 149534520999944)) (node (lf 1107986675685179542) (lf 8559919828922833928200) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1153045214564942032) (lf 936857586492817464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391829)) (node (node (lf 31338296188949) (lf 1008916274136809512) (lf 31338296188949) (lf 31338296188949)) (node (lf 1614019) (lf 135249057988616) (lf 1614019) (lf 1614019)) (lf 15638241481) (lf 810737553325326360)) (node (node (lf 30239724199943) (lf 7379517383576880857140) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249124504285601103884) (lf 101165002326036) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1103514964915290292) (lf 1144008871808360492))) (node (node (node (lf 4899151881) (lf 6715398552731947221016) (lf 4899151881) (lf 4899151881)) (node (lf 16308936883) (lf 96768163627035) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 8707691955289546227748) (lf 1827019) (lf 1827019)) (lf 3309863)) (node (node (lf 46732801187861) (lf 7527091322972686172188) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515701) (lf 96766150311944) (lf 1515701) (lf 1515701)) (node (lf 1990851) (lf 8560181070686570725444) (lf 1990851) (lf 1990851)) (lf 3440993)) (node (node (lf 101165338624136) (lf 9371729710346070769708) (lf 101165338624136) (lf 101165338624136)) (node (lf 8412634141899923931268) (lf 1071933684510359564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307900154029) (lf 878296495806578716)) (node (node (lf 57728185999399) (lf 7527172402059630149686) (lf 57728185999399) (lf 57728185999399)) (node (lf 1504262754990112838) (lf 108861718052886) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 16577896633) (lf 1008905283517022260)))) (node (node (node (node (lf 1597575) (lf 1008918479804039244) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 9371954907919625748556) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 127555160834080) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1711431637323710524)) (node (node (lf 1946263557) (lf 9371846792941266337816) (lf 1946263557) (lf 1946263557)) (node (lf 134702591025317) (lf 1130537659237564472) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804045) (lf 1153022670817132582) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 7822230218758660702340) (lf 810742494416699432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074909) (lf 8707610875103090622472) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 17181802604) (lf 15906676901) (lf 15906676901)) (lf 3309941)) (node (node (lf 2214830105) (lf 8265096202707324796972) (lf 2214830105) (lf 2214830105)) (node (lf 128106595147973) (lf 1153052355886694412) (lf 128106595147973) (lf 128106595147973)) (lf 131407344877742) (lf 1144000075715338268))) (node (node (node (lf 9463472261) (lf 6346382606463792283672) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 1130512367516958732) (lf 1433647) (lf 1433647)) (node (lf 1098999269653250196) (lf 1703968) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3293443)) (node (node (lf 918828892453707914) (lf 918820090991149084) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104703966975552176150) (lf 138004548681836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843297) (lf 114362498285638) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 12282159251) (lf 900818886352863272) (lf 12282159251) (lf 12282159251)) (node (lf 17248526513) (lf 107761266884616) (lf 17248526513) (lf 17248526513)) (lf 16577847527) (lf 3441023)) (node (node (lf 125906229502117) (lf 8264961095818015064110) (lf 125906229502117) (lf 125906229502117)) (node (lf 630859) (lf 1071938082556870676) (lf 630859) (lf 630859)) (lf 9224480056519836713138) (lf 783720904101576748))) (node (node (node (lf 10134560903) (lf 963853888912687128) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 138004279394336) (lf 131403384938639) (lf 131403384938639)) (node (lf 761931) (lf 6789149506826970382372) (lf 761931) (lf 761931)) (lf 3424537)) (node (node (lf 10134659219) (lf 7527055294175667142684) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 8707502788712033533960) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 1071971072872398904) (lf 1892581) (lf 1892581)) (lf 3408215)) (node (node (lf 10330320810210796666888) (lf 1008918473160097832) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1613893) (lf 1153049057083326472) (lf 1613893) (lf 1613893)) (lf 15906726091) (lf 918841536568459288)) (node (node (lf 88859811120682653817520134) (lf 8265042163909842763828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960662733) (lf 1098992668220751892) (lf 130306960662733) (lf 130306960662733)) (lf 17114783987) (lf 954870335063883822))) (node (node (node (lf 110511187370117) (lf 8264925054926368129048) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 16845684774) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 17181212708) (lf 2056395) (lf 2056395)) (lf 3391789)) (node (node (lf 99516339626131) (lf 9371765730346996776988) (lf 99516339626131) (lf 99516339626131)) (node (lf 499755) (lf 1044909887320227848) (lf 499755) (lf 499755)) (node (lf 1876069) (lf 127556503011396) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 85835946946058649289785356) (lf 7822230229749414133804) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5839069255) (lf 8560036924712169029644) (lf 5839069255) (lf 5839069255)) (lf 1067481769849749676) (lf 878300893853155356)) (node (node (lf 57727112224777) (lf 7896125297933001785398) (lf 57727112224777) (lf 57727112224777)) (node (lf 1504262754990080014) (lf 828752495148040224) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 17248985321) (lf 1144021519816441908)))) (node (node (node (node (lf 1335443) (lf 963886881576763476) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 2056219) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200348022960848916) (lf 17181311008) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1720444884563509310)) (node (node (lf 42334217805837) (lf 9371864807339775852568) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 1130533261996294212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338135) (lf 1071971071664439334) (lf 6510338135) (lf 6510338135)) (lf 3277113)) (node (node (lf 47832447000599) (lf 954857684640038952) (lf 47832447000599) (lf 47832447000599)) (node (lf 499741) (lf 114361021562888) (lf 499741) (lf 499741)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 303139) (lf 9371954890327439704108) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 8781397854696597929998) (lf 128106595147913) (lf 128106595147913)) (lf 7449976937) (lf 107214463729704))) (node (node (node (lf 10000375941) (lf 7379400274593406222360) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 1130493676355878932) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12618104422856248672326) (lf 17181573152) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3449251)) (node (node (lf 385039) (lf 1144000075715117084) (lf 385039) (lf 385039)) (node (lf 101717107957911) (lf 16846274670) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585320401457348640) (lf 129756332163180) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457357)) (node (node (lf 14429905047) (lf 1008905279020367912) (lf 14429905047) (lf 14429905047)) (node (lf 17181409464) (lf 1062963870396416008) (lf 17181409464) (lf 17181409464)) (lf 16577781927) (lf 112163272884259)) (node (node (lf 1026915284114751620) (lf 7896125293534955274286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053954476615417994) (lf 90169885884436) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852564533) (lf 954857684640227372))) (node (node (node (lf 11208351879) (lf 6641602569237720039448) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 1130494776941264932) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 778267) (lf 1153012775078117412) (lf 778267) (lf 778267)) (lf 3473693)) (node (node (lf 945853788350218387) (lf 9371729701549977747484) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1405154423310975000) (lf 81372987424776) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1876131) (lf 130854232637496) (lf 1876131) (lf 1876131)) (lf 3359067)) (node (node (lf 84122774184073) (lf 1144030862041055272) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943859833552900) (lf 1153052355618258952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9224444023324234301610) (lf 1008895936929988632)) (node (node (lf 1035927981531652258) (lf 8265060178308352278580) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8117504253868195217548) (lf 9003056024455457079316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783959) (lf 1144009971319816227))) (node (node (node (lf 900803497552822404) (lf 7527082313574408159256) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987297813) (lf 138001058758712) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 1153051257985663012) (lf 6510321741) (lf 6510321741)) (lf 3522861)) (node (node (lf 99516339658901) (lf 8265042150715703230492) (lf 99516339658901) (lf 99516339658901)) (node (lf 417835) (lf 6125057697579801018376) (lf 417835) (lf 417835)) (node (lf 7047258149) (lf 1071971073811923014) (lf 7047258149) (lf 7047258149)) (lf 3260771)) (node (node (lf 121506572181645) (lf 7527091331768779194412) (lf 121506572181645) (lf 121506572181645)) (node (lf 963880284776317062) (lf 1062946278478807052) (lf 963880284776317062) (lf 963880284776317062)) (lf 1957999) (lf 900827138327379996)) (node (node (lf 1400875) (lf 9371900852629469298742) (lf 1400875) (lf 1400875)) (node (lf 123159329734856) (lf 1098968476816801824) (lf 123159329734856) (lf 123159329734856)) (lf 140753999134952) (lf 1008913531129298998))))) (node (node (node (node (node (lf 1138821) (lf 954875282128011340) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 8265105225299742343240) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 1044926379994693664) (lf 5839167571) (lf 5839167571)) (lf 2089211)) (node (node (lf 11476770955) (lf 7527091320773662916632) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 138004279984232) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820701) (lf 1062946280223637542) (lf 6241820701) (lf 6241820701)) (lf 3506479)) (node (node (lf 99516339626117) (lf 9371864809538799108124) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 8707601867903835865096) (lf 2056381) (lf 2056381)) (node (lf 6778560549) (lf 15570960488) (lf 6778560549) (lf 6778560549)) (lf 3260777)) (node (node (lf 990895282651824268) (lf 8265042159511796252716) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729259987013) (lf 108861046964236) (lf 57729259987013) (lf 57729259987013)) (lf 8523735087) (lf 954870333855924252))) (node (node (node (lf 2483101701) (lf 1008923970718318659) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511117) (lf 16845438984) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330671253) (lf 1071957873766367264) (lf 121510330671253) (lf 121510330671253)) (lf 1153061709118554334)) (node (node (lf 95118293049477) (lf 9371909843336049639448) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1130531063107223622) (lf 1499191) (lf 1499191)) (node (lf 1040479) (lf 1153051258119880742) (lf 1040479) (lf 1040479)) (lf 3547567)) (node (node (lf 118207768879251) (lf 819750793317302312) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 7305739390291907379208) (lf 12685058205) (lf 12685058205)) (lf 7986798663) (lf 3441021)) (node (node (lf 1400995) (lf 7896017207143898185774) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747652) (lf 1098992667818098702) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7986913395) (lf 117660831105064))) (node (node (node (lf 13221798021) (lf 9371648634557661675544) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 16845553686) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108007568553951430) (lf 16509747232) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293449)) (node (node (lf 2214715405) (lf 7822194192156302082076) (lf 2214715405) (lf 2214715405)) (node (lf 828762948696850582) (lf 1130534364192292972) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1153045214564942032) (lf 1099005864239333480) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457359)) (node (node (lf 18143619768329) (lf 1144014369366392872) (lf 18143619768329) (lf 18143619768329)) (node (lf 581699) (lf 129751499767816) (lf 581699) (lf 581699)) (lf 7047028777) (lf 774708756306296856)) (node (node (lf 25841275035655) (lf 8265105211006091182126) (lf 25841275035655) (lf 25841275035655)) (node (lf 12249124496039062568972) (lf 828759098391986196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16443547861) (lf 1008900880973979692))) (node (node (node (lf 1122313) (lf 8264916047727113371672) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1130534359360454692) (lf 3691421747) (lf 3691421747)) (node (lf 1810635) (lf 140749300858916) (lf 1810635) (lf 1810635)) (lf 3260709)) (node (node (lf 46731190542357) (lf 8264952078723155656732) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515703) (lf 6124994647185017716744) (lf 1515703) (lf 1515703)) (node (lf 1990891) (lf 9076870042139403075640) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 84122707067016) (lf 6715398563727063498796) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111747289221) (lf 8707529812508821061644) (lf 117111747289221) (lf 117111747289221)) (lf 892973) (lf 89620666974236)) (node (node (lf 22542605918217) (lf 8265105214304626065460) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449698375) (lf 10066591766) (lf 7449698375) (lf 7449698375)) (lf 9372058511608756486326) (lf 954862087988478004)))) (node (node (node (node (lf 1138823) (lf 963882483530252364) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 9371900864724097204300) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 101166881374240) (lf 14295916691) (lf 14295916691)) (lf 208914994790460)) (node (node (lf 909820592747806859) (lf 9371765728147973521432) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103916265447589) (lf 16845832248) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305045) (lf 8560118003799113007142) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 6641530511650192507012) (lf 8265105201110486532124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 137451571396778) (lf 936839991085285384) (lf 137451571396778) (lf 137451571396778)) (node (lf 15638241445) (lf 140753461969006) (lf 15638241445) (lf 15638241445)) (lf 3408241)) (node (node (lf 1818774) (lf 8265060173910305767468) (lf 1818774) (lf 1818774)) (node (lf 1477220814650114056) (lf 129751768203276) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 140203773452463) (lf 1008892084880957468))) (node (node (node (lf 2483200005) (lf 1144037459110920259) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486564) (lf 140754333794312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653364884) (lf 114362363183136) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249067233)) (node (node (lf 774704907278172292) (lf 810733698323644444) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93694038668630720082395158) (lf 140754334302278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 17114587351) (lf 1044936280431722552) (lf 17114587351) (lf 17114587351)) (lf 3293509)) (node (node (lf 100615582834823) (lf 1008901980485435432) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523341871) (lf 8707691939896383438856) (lf 8523341871) (lf 8523341871)) (lf 16577798375) (lf 3359103)) (node (node (lf 88255274378863047984037892) (lf 7527091332868290822190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747592) (lf 114359141662740) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577880275) (lf 123158389325864))) (node (node (node (lf 2617434119) (lf 819738698689347608) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221903) (lf 16846028832) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553853078) (lf 140753461166112) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522833)) (node (node (lf 149535728975884) (lf 6641611578635998052380) (lf 149535728975884) (lf 149535728975884)) (node (lf 1515577) (lf 8707493781512778776584) (lf 1515577) (lf 1515577)) (node (lf 140752589668560) (lf 108863999754296) (lf 140752589668560) (lf 140752589668560)) (lf 3424597)) (node (node (lf 31337759285257) (lf 1144024264971190312) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 17180983304) (lf 1630403) (lf 1630403)) (lf 128108541542600) (lf 900827138058944536)) (node (node (lf 56628540203047) (lf 7896026217641687826484) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 8707691946493453205524) (lf 114912724082829) (lf 114912724082829)) (lf 2023543) (lf 1144021519279570988))) (node (node (node (lf 4899282953) (lf 7527055291976643887128) (lf 4899282953) (lf 4899282953)) (node (lf 12282388627) (lf 138000521805862) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 1153022670682914852) (lf 2056415) (lf 2056415)) (lf 3326247)) (node (node (lf 86321931657363) (lf 7822239228152575868956) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622745) (lf 828737101985218568) (lf 12416622745) (lf 12416622745)) (node (lf 1990819) (lf 9002902928456405270596) (lf 1990819) (lf 1990819)) (lf 3473761)) (node (node (lf 237595) (lf 6715425585324827770924) (lf 237595) (lf 237595)) (node (lf 8412670170696942895236) (lf 140746883858444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307497500845) (lf 783712101566103580)) (node (node (lf 57727112241161) (lf 7822320307239519846454) (lf 57727112241161) (lf 57727112241161)) (node (lf 1504253957554880526) (lf 17181098006) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 17249001705) (lf 1008905279020490804)))) (node (node (node (node (lf 1204363) (lf 1144026463994478659) (lf 1204363) (lf 1204363)) (node (lf 11068532857727317475340) (lf 8265105231896812109908) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 129754184122400) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 3020136461) (lf 7822338305145354944536) (lf 3020136461) (lf 3020136461)) (node (lf 103915996881045) (lf 1130512371275055172) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832803997) (lf 108862791794726) (lf 14832803997) (lf 14832803997)) (lf 3473719)) (node (node (lf 7822230220957683957892) (lf 819749693805658152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499765) (lf 8781397851398063046664) (lf 499765) (lf 499765)) (node (lf 16443547845) (lf 17181868148) (lf 16443547845) (lf 16443547845)) (lf 3211639)) (node (node (lf 53328528777241) (lf 9371900847131911159852) (lf 53328528777241) (lf 53328528777241)) (node (lf 110514274869385) (lf 96766552965134) (lf 110514274869385) (lf 110514274869385)) (lf 139654017663150) (lf 1144021518205829148))) (node (node (node (lf 10000343173) (lf 6420169582758764707864) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 16845471756) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 129756331606048) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 918828892453707908) (lf 954848888546983964) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407757334) (lf 130855843250203) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 193520556818524) (lf 13288996934) (lf 193520556818524) (lf 193520556818524)) (lf 3375437)) (node (node (lf 14429642899) (lf 918833285130780712) (lf 14429642899) (lf 14429642899)) (node (lf 17248493745) (lf 8560172030501967134728) (lf 17248493745) (lf 17248493745)) (lf 16040911047) (lf 3473791)) (node (node (lf 125905692565637) (lf 9371765740242601426990) (lf 125905692565637) (lf 125905692565637)) (node (lf 614411) (lf 1098959680723746836) (lf 614411) (lf 614411)) (lf 2007157) (lf 810742501865848876))) (node (node (node (lf 11208302727) (lf 1008889885857480728) (lf 11208302727) (lf 11208302727)) (node (lf 792729753094504590) (lf 138004547862560) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 761883) (lf 91270471270436) (lf 761883) (lf 761883)) (lf 3375389)) (node (node (lf 12013707411) (lf 7822203199355556839452) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 8781289765007005958152) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 140751448506424) (lf 1925349) (lf 1925349)) (lf 3424599)) (node (node (lf 10330428900450345598996) (lf 1144026463994478632) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 46734412161093) (lf 9003074032256896827400) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 954852741401444376)) (node (node (lf 100617059360903) (lf 9371846808334429126708) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510062301325) (lf 140751448211476) (lf 121510062301325) (lf 121510062301325)) (lf 16577880279) (lf 1008901980485435427))) (node (node (node (lf 83572078723204) (lf 9371729699350954491928) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339638464533) (lf 1130533259983028262) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967398977738) (lf 8707908128071660404772) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3440941)) (node (node (lf 117108525670547) (lf 7527172387765978988572) (lf 117108525670547) (lf 117108525670547)) (node (lf 516147) (lf 1062924286098145288) (lf 516147) (lf 516147)) (node (lf 7315726437) (lf 17181474884) (lf 7315726437) (lf 7315726437)) (lf 3162467)) (node (node (lf 85837127663781805736280084) (lf 7896017206044386557996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5839052807) (lf 8707610877302113878028) (lf 5839052807) (lf 5839052807)) (lf 130307833036972) (lf 819740898585133084)) (node (node (lf 57728185999369) (lf 8265060179407863906358) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920488879004368910) (lf 11006148640) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 17248985273) (lf 918841538581725238)))) (node (node (node (node (lf 1597587) (lf 1008922871206674499) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 137997836353544) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308438262509879316) (lf 114361557778464) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1720444884026638398)) (node (node (lf 81000834017453136196747268) (lf 7896161310237346398232) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857885867424759956) (lf 1130534361507938372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794719) (lf 17181229094) (lf 794719) (lf 794719)) (lf 3359035)) (node (node (lf 10256777044238889312274) (lf 963864884028997672) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1548469) (lf 1044931879700856840) (lf 1548469) (lf 1548469)) (lf 1892455) (lf 3219847)) (node (node (lf 319523) (lf 6715425586424339398702) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 114361021612046) (lf 128107132035269) (lf 128107132035269)) (lf 202317522370664) (lf 107214597963816))) (node (node (node (lf 11074117765) (lf 7526974227183351070744) (lf 11074117765) (lf 11074117765)) (node (lf 11142328842320922066958) (lf 1130504671472320532) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12617996332616565440534) (lf 15570108448) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3482023)) (node (node (lf 11745222795) (lf 6420241642551826022428) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 16846323828) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556818464) (lf 130855843790958) (lf 193520556818464) (lf 193520556818464)) (lf 3490125)) (node (node (lf 7896026202252887867526) (lf 1144013269854748712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17181409456) (lf 1071971069651173384) (lf 17181409456) (lf 17181409456)) (lf 15503777959) (lf 139651063988259)) (node (node (lf 1026919682161262724) (lf 8265060175009817395246) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 9002749779680795328532) (lf 1679437) (lf 1679437)) (lf 7852433461) (lf 954870334929666092))) (node (node (node (lf 13355835527) (lf 6715389545532692463640) (lf 13355835527) (lf 13355835527)) (node (lf 1071952929991475342) (lf 138000521789476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 680011) (lf 828759099465728036) (lf 680011) (lf 680011)) (lf 3490077)) (node (node (lf 1220629) (lf 6715425576528734748700) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 8559955857719852957704) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 17181376568) (lf 1925351) (lf 1925351)) (lf 3391835)) (node (node (lf 101715094462613) (lf 1008923970718318632) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747322053) (lf 8707502790911056789516) (lf 117111747322053) (lf 117111747322053)) (lf 1941613) (lf 1008889885857701912)) (node (node (lf 1035923583015338118) (lf 9371864822732938641460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 9003074038853966594068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783927) (lf 878301994975412276))) (node (node (node (lf 109961364447366) (lf 7896017195049270280216) (lf 109961364447366) (lf 109961364447366)) (node (lf 93089501971846011145191444) (lf 138001864065092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794717) (lf 828759099599945766) (lf 794717) (lf 794717)) (lf 3359023)) (node (node (lf 117108525703317) (lf 9371846795140289593372) (lf 117108525703317) (lf 117108525703317)) (node (lf 352283) (lf 792723703497785352) (lf 352283) (lf 352283)) (node (lf 7852630117) (lf 127556637229126) (lf 7852630117) (lf 7852630117)) (lf 3309923)) (node (node (lf 103364630315148) (lf 7822239236948668891180) (lf 103364630315148) (lf 103364630315148)) (node (lf 1035937878814244998) (lf 140749300662284) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 909419) (lf 918820090991370268)) (node (node (lf 3154485291) (lf 8265105215404137693238) (lf 3154485291) (lf 3154485291)) (node (lf 14027423944) (lf 140748494503968) (lf 14027423944) (lf 14027423944)) (lf 140753999134904) (lf 1144014369366499382))))))
set_option maxRecDepth 524288 in
private def p25749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5e36b871b0dc1399e02f8d9a9ccb107436687250dd612da2aac55508ed19be33784d30d4a1c021c0c34f00c611141c04e63892a10ba730c52d0a9d170628184190b811a660f582ad0d3214a234fc7310d3e0c0272fc4e70b290dfe1a78531073a0dfa38bc1a50e2d39762f282cc80fb057403e4435806e01da218c43108ca10d272dc5e508990dbe1a6836e9cb3125c0c04e57864605fa72ac2c706060ce2729c2ab03a90a46123830e85130a44144830e8a53067c2944e518496370a727c2bd061d37c611a80c28e3f091c110808b04211be6099816a872b0e542a746af8e3e1be426941e1834a078231bc6370d5d14a62948df09c9b0d14014835a9c97154c2ca4db982be36e2724c20f061d391e0cf852b03a93916259818e9c871c242a44227844e087c187459b89ee1522227c5350bce139c2cd444d889a11ac2274da780ca369a720c40b08951bde1a686f69c7f38bc026870900e2191e37386468e1700d4708402f833a00ba1bdc34f06f519463858650854b017c1bf42a1854a0c0c1504e3d891e364625484c88e2f01946c845d389a6174c37c871f0e2d38ee6108e39829e2ec271bce371c722fe40f88c229c7307d40fb8bf49c6f2bd457781f315d12f9e0d1803f037105165d88c21028a2f9a71ac0d5021d15ee00b80a31a9115de2bd84d70aed38ce244809b1baa15ac10c8e318e5219e638986788cfb1a9c33e4e2f8a461522716c1ff048138ae28d81c08847108c23b4e298b0a1142713c47f1c3d38962c48d669c4702140574e21895a064270fc5671a61387624285671c3716146984e198d721c943624d419a82090270bc0d502293856085829e9c2702140614e11810a02ca707cd5b061e16c41394e0d88de0c3a6ffccbd197e167465d4dfd88c637f207bc0f71bfd382e31884ce9c13161c1e74e078186082404282328e770c5c1e744d1869a123c2488370899f134423184ce8d471cec18086a70d45381625884469c070acc700c7350d2b1c6c34a4dff892e060a6fec0c3032137ee25684c89bf302140584df7881a16d26fac289021d37ce0d38209004137c615681d49bdf004c2794ded868e01441bc4deb84d20c3a6f4c1a50a7213ca311c6230b2d379e2cc8702952b081c12b4a43952a09dc5214de588361c9c367c71b0d9d378e37584ba8c1b11fc3064359868a0d6238ec71d0d6137865f98c1503d230024a0c2ad128106be0ce81ae9bbf015403c4ddd81962dea6edc3170c1d00be13b84fd005e06c234cc2db0cd61c7434c4dd981aa044205bc4b30c4d02d605a8007016d375e30385d50c5a18926eac31b0ad6184a08cc4ab02310f36103826104b50f1e1e3845507990f3e24485651a610466303862f0c4d044e0898009023102060d180390a320a540df407f8102001403f408981120f3c059438380c60e0a6e9c4bd0c3e374669586e89b9f09846b04dcd8dda195638d865487070d3c222853b0705372e28683689b93143c2a74dc7834a077a6e2c1a50a7e077a6e1c1a50a66077a6e0c5cb0c0136fe13482c89b7b011408a469b8cca1a6a6ddc71d0e0536e606a813e8c53181c31447078e0e1a76385869c83b706940ed4db787a2100238ac40b08ed18de31b87149b6b146c023836c9b671b9c35746658e3e19926d8c5311b5536be06b830e9b5b0914187437d869e0df26d5c34f06fd36a629b853f04b1369e1a78da69a7f12842c283f50c3e1b1e69f86c69b4f14fc1bf4da58a7a07820f1c1a503c5368e1fc84c89b430ca426046c38d861cc43744109821203dc0104d9f81e6040c01044c1892e13026cec4950859366e1a783829b33362c25e4d97869e14fc1c146ad834a14fc0f14649881610ca04fc09f0d5a1c643244d9585e221626c9c7310d851aae38f86aa9b2314fc0f04d8f8dd21b4e39886d29b1b1964375463f8c7e1b1a33ac7250ce9362e69686ea8db71bcc36d463d8c7a1b5a6c4c4991b0f0c8c0c24d858d5e1b9c3344d8386423562690c4991a4136060358afe9aff35d46bec5530ae51cbe39785a09af71a3c38d87269af3081c12c4d7789c2139c2c84d7589aa135c2c84d738c821caa6b8c0910abe35626b7c5851ac635b62d1872f8e5e1cc43864d6b8b0a359a6b4c10d06ce10d26b3cd4d0ace1ca42d087118c7e1c426a6c3191a99359669587209ac7129c2c286189ac30c8419c4d5f85d634926aec0a90309356e0d381a9061d356610382309aaf02e40c846598e4a1962346c7250d1935561a8835308ed354e20384409a5f34bc2d24d5181be16dc2174d4f8ace08626a6c48d1a4f159c309472384d219161038325061d18ee0b7848d02ed114618d85670b421c3438786450c761b0c391861308a2349a6a5c32701fa060a6a4c18503020c9c08a4d47891a18426a2c10502d9350e095818e8def145c1b746898cc6166638e866a8b2f165c26f85988c87190c34446338c661bdc2694d419a76187a69fc7130e6d04be097816a9a7b090469dc7370d0b1c4c3424d3984821c3433fc7310cfd34de06a80209a6b02ac1184d33881610ba698c5a10c2634be3878d2d8e4a1c8a695c7310e5d34a639787370c8a18fc39086c70c26349e22a83f29a4b0c7c19c4d23864a08ba690c0ad0cbf0ca40c246418c82197a68fc16f012e05e4325c0cf0cb21c943254d1d893e12f2260c0ff030512fe2608451097d) (q (ReplayFast.packedGroup 6 0x184a7c3c31f06793e16176833c9ed70c4c13382d1035a09fc7b5821a9997159c6338ccb1f0714540dd4f8186463c627bfc48f1dfd3df619180df02fd3dee2e78d629ef335347bbc7211a563dd61968f3c9ee70c8c19e4f718ad6122430a4f6f895618ac2654f6d891237527b5c68f0ced0f261da83c89ed31614253872e883f1b3c20f4f679a563cf27b2c1d7058d3d8e00186e29e7b129c79e4d5d85e235727b0c3170b7e18427afc6db08813c7e39785a108b63c7c3874f5d84d20a7a7adc51306dd3d661338f4e9eaf16143974f558aca183a7a9c2b31ea3380430e4f4f8b7e3c3a7a6c105085d3d2e2b283c29e93099c787c3171e1e18427a3c53903b93d163908d9307e53d0e25584c89e83103c06e4f3f83ce321279ec5850c3d3cee69686109e730bc419c4f378a2a06fa79ac3211e670bc419e4f318642098419f4f2f88161122796c5b7053d3cae0e282b09e530ed41f94f278b0e1cba77cc4d91df13c9617883409a5334a430f469784861a1434b4f238e563c8635f84b68e5f1cbc30f4f1f8d720f2278ec2e706713c6e2568d429e330b9c19e4f178a760dea78ac3b51e193c4e2c5861e9e2303940bb4f0f9af60a0a786c61f0d8e0fca785c40b08553c26048817a9e0f18bc19f410b8216060a339c6730e713c162498e889e07174430e4f018c621b2277fc4a909953bf61898483013a3986076817a8d93123c26546539aea3982321c6430d91054e32981528db71b6c39c4efb8d4a1caa329c6590ca53be627385709def0b7c6924ef5808606e2779c50f03753bc62498d869ddf06ec0dc84d5000a371a776c06306f93bae172833c9dd3143c773c03903790b6e75e827905b534de02d8d369dcb14ac0e94ee381ae09ca340c3010d020902770c4ab0c493a3620c8e8c88c318fc230472580ba1c9276fc5250a91397e2708e5e9dbb14640dd43958a1a0e52764c51b1d913b0e0218ec29db712c40c845ad8b5a09ca76ccdc70e46078214cc0430a320a640df4ed78daa10f276ac04106d53b4e28d804706e13b46108830e9d9f156c1084ecd805201c2290c5210a913b2e12582629d93011c1b74e438c8e390a73fc0451cfd1bf602086fc9d8f0f24762c6bd08c13b0e2878ec1852606fa75ec2791d7936c60318db09d7f141c1ac4ebd8a0a06c21dcc3b90ab91a6e13482ca85b71a6c16d4ebb8a62153a75cc21d061d3ac601983871d6206c2751cea30e093ade26a8daa9d6b13540de4eb38a1e06f2758c6650e0a38ba757c51b037d1a8e351861a9d5b00ec1d0807a9d57146c0de4ea9844606f2753c05502c201da752c03903713a8e33281b086ff01641bf4ea181fa0c9c24c818287cb093c06143df87be119c1f24df18a5601442cc8df103a51c9612a87249d3f0b9419c4e9d897618d43754e9b84d20a6a74cc53d1b8d37de1388df69d2f083c279442988520dc274ac23504c51c7e1098262857b0af409f404f809e1c7a749c48f08593a4625981909d1f13e42a44e8d8a060d6a745c03b0a1a0db2744c32303053a1e13580dc9d0b015c03d4e8384de037268fcd1f18bd3a0624a842d08e20f72398c0570e6139fe21486f69cf714cc2a74e3f8966064a71cc3bb011d19b6001866c9c6714242a745a98c0a16a43014df580aa01ea6b4c7331a5a35326aec6310681353e31584ce9a3f318c0f68c528e630934392c5391b8d1c6e24084ba8e330e2c71f47138632347a294c5250a511a6602586988e030c6c71946ff8636353a37ec34d1cf51bee01a80768de7014c03b46f181ae37d2373c1511c711b9624a8d6882ef05bc0bb46a7893235720d8c19d036105e60b7817882f705bc0bd417582de05d21aec34506b90de61a3837883a7067c0e941d1833e0742330c6a70cc1193e353864e8ce71bcc33946bf8de61bc2352c6f30d7d18e6352863880071b9c00146bd8e261af235ac7130d6919c638986708c9b1c4c326468f8e361a3a31ac7250c690c0639283008d731c9435c46a18e621a82348c7310d21081638c820489a71c0426946e38dfe134a36fc6fd09a51b7637d84d288c31b8c23046a18dba1182339c6e508c118d636f846086031a8418042058ce60812001c635000518e631c80029cfb139c2b94e4780a2391a152c34f054938ae0d18e2a9bef18246fb402f83e600ba6e5c34d1b9516d630485b48423069c10846258c0e1892313c6070c4d07760d281dc877b0d441de41c1834607020dfc1a3037d06ee0d181ba837b068c0de436b869a0daa1b8c34d06e11576305855c84e706a4139441586a610520dcc1a30371351e18e8d4686db0d341b64369869a0da26cbc0611b2d0e0629d83808dc3069c3704e5180ba394205bc607016d1ab603286ac9b6b0d346da4e7b87a60db273cc3090591077e01084e303bd39de20584469ceb048c0104e7380aa00dc0ae807683ab14940cf8de703a939c602b81a50496077a6ddc0591b3519ae291866b1b7638ba737c5390b211c7e0f6871e8d631194223466b833e0d1c33586b103aa0de41538437027d0aee15d830e9cdb04fc00b80c29cd712bc3144e698a6a154c2794dd38942374a36bc4610dae1102294c1ed0a52379e6f385489b4b01dc00380c29b2f06941628da48af712642bd46cd8e4a1b32213c0651b2d108e213842286b70d141ad4e53833e075238fc19f0a4a394a370c5570e3d) (ReplayFast.packedGroup 6 0x416c64450cf8b16433a86dc5e5027a0b2a7d7cfaf0d5a076c030844ca19f02f4121472384d206d43918609219d08f6348867f0322063c05c811b047a0bf415750d9806e0a6a86bc26b01aa0a6a86ac0b90481434e2528feaa1a3161c2cb8c4e847308e430d50cf84d21c8c3059034a19b04b40b450cb8b96041415050c98a6a179a818c32520620a6a2c7c58f04b214f482950c7812e085a0bac0df020a05dc0ba8487012e2652862c9c3038a27ea2c0c2030b020902861c46508913c4e2538f1282cf014c02d8166a18340dc47950bf88ca11c41f150818352420285ecf8912a9424e3059092836b0c940da85c9053939d60948e74a177014c03d50b9836a172415050aba156260a85bc1231e8142d61ba83ee9beb05b46fa816885631234309423985fa08e415850b39a5a184a856c48d063a42b40bb508f8182423a858c1b302020a8277dcf6d1df6413a10dc107043542be0e28c02a15b35cc6a350ab9f8a23ca854c5a70b81429e0c8808520c942962598d42a147022c83250a181ea041c010507d813241f270ac3271c29427e83d890aa09f12242b5904ea13b078412f509b9fd2063a84cc3bb20c9425e2af85a0a12b01846e3509384160c3a74bc309060a3a5a848c309060a0a72847c0bf0041423603b83ac8c1f16dc2e5860e8b6b09b42da460f8c1e18442b38485132917062e08030a11700940a781f70e31422614e829f008606f2843c5c90c0942162b3898ea10716dc2e586111a8e12144854e6b8912123448245dd8bba39aa840c26b004141fe18d848d1f8a35cc309507d8d7a0f2283dc105207141e607a8020a0df0964837825aa0ef083412f506d830641b40c24e979ab63a5c1875075807e3aca839c03f1c4541c605e89b4a0df01740f0506d807a02ca708c185030600f4708506b838a30026f7cdef09e6006c061506984da0c3a82bc32520ad419e4aa82b7117541960c7819100b6030a143c325050e3ae2831c4b32036063c0c885dd00b639b2830c017027d417e24c8c3d07b2061282ec565189936ee1d88dbb074d416e02b81daa0b3406c80280b6a0af08bc82ac287061d414e25986289a4f121469350518b1e13ca815c4972055413e04d83c8a02f15ac80b504d84160ee2825c0df0b6e40e2824cd47208f037c2db8430a08b16242d0504381723a42820c5df203540fe81b89129d5300fc754410b864e042a81ec5651a5e3e262b28f889f8b12347e2503b86c2147281cc35f086140de6a6848d1ae63f1281ac4f30bb2076416450338ace3132818c309046517662ec85e309e5405e04d82189e4f0c9c0c14eb1865e3c9a283c5071d6115ee003857a9fd70cbc7894d9b893a354a032c0651b353f860cb8fea9e23129c7f042bd862a3c42102c0d9057906860d08204813b0c6404e4f03865a3c0a7b0c31d202d3afe0198ebe9dcb01447724e8d890a3d82018c0311d193dc618d8f708217125c085502f86461302214c51708513aae0238eaa9d170e8c7454e2b808e38aa734c6271cd2189204ec48b013940b625684ca9eaf12847ab502b8306061404281089e5b0c7424686591a5a05dc7968d46a0531214073831d02ed3c0e2528f02a04f121c7e242b789160ada812c4a10975408e2e5842ea04311a40c3471b893a1c6a80fca3708ed407625d8dd10c39406e25986249e9b118c23585cb1e99406609582c6a02f12340bc42f7808a108c7ad42b7813205e215ac2b705ee0ad26cdc53f1b3612c40c74fd58946101c7ea843e88530114214501580aa03540ae813ea02714dc2c85011800a36aa807c3d10ae140362838033201906be0198507035d37be00a8deea01b0d646c281aea01713ec1ac50099b32184a6dac3d11b6908ae01f822aa007010c8014637808e400a2e0c6370b8108ae28a822b0379401e2848ebaa00b14d42ca5003844a3e321cac53107291a2634481aea003123418e86129b8b01946e24fff8bba111a7fac51300760e847fa4e338a6638ca7fec03702d13fee0228e34809b01341bc4ff98aa637a27fbc34d069e0eb27fac3d106d93fce1568932813b02740bc4ff18a2614442154fef8962179409e844a9fdb182c2ac84769fd712047884fe9826e04ec0104fe7881610b27f2c34d06a20f6a7f1c06b01a53f860ff80bd1fa13f7e258813d031d3f761d883a90a62366a7edc48103323f127ecc12b03153f5e258812d03193f561f7863f0db13f4e258812d031d3f46197858b1a813f3e09c818a9f9b127c7e5c48103323f147e4cd8d09793f1e25f80cf0deb193c37a421b8152061a10bc21b05ea085a7e2c319012e05e27e1c40307bd3f0607e82a09af72c1c63b81ef18b50a166bd82849f7f15043004fbd8a2215cc27385cc9f7714640e04fb98bba12bc3124e5981fe39627c8c3271f21375623e8f231ba93ede07f842c9f6b04c40b54fb38e6a1872658c58b0481317e6588edd18bd3ec63178f9a9a7b162c69e86209f5f14f40ee470183fe1c027d6c5bf05053eae24883fe9f5318c477f4fa786463e96178863106793e8e1788f729f4318c42654f9f88ca112a7cec4931edd3e6e18f8f9985d60cf27cbc05d03b5107e20f87269f2b12ac2654f938afa0f3a694c5851a513e4607e817e9f1f15943974f8d8a2a06f27c5c2d11745190e120864307e53cb606f8f2c9dfb0c6477e85bf0cc21cb47b84f898912))) (q (q (ReplayFast.packedGroup 6 0x62c18784b1217905d610e8fd302ea183c84fc0fd2107352c7508f910dbf118c0c8870b02d9183e10e90c1207e427c7818d2b210505d67e9831f067a08744c18921133a26641968f030ba212942c28d6f0e661cbc2a386591a5a15944c3898f1d42232c87d831d02ea458c13686df0c1e0a842f380751d69459e89580390535295e6d6856714ad4596030825ea2c7087418e81750c1e0a840b68ee90c01427e48790371331420e841909e82eb087418e8174a2c31f1481b878ca1f7232c4cc85d121f5457e271853520ef41dc01050218256406412590211b592c660f68b18a2bb4524892515b8f923fa44cc515988a611028abc56722ab0cb47b45153841a028c71c464f8136413c360864f1fc5454681b88baa29f40dc422503fa07e267284fc6570e1a3f1445d88fd0ace16962a385a4a1070c6c32b87211f8a420c7b68567120a427c309514d8816452e1af8d9c9ecb04e47b251498a2215ca12cc1a7034a0962895c29b225606f28a3c5150ae518862e88620a06b09a42e485c5206939263058e48a28b094416351438816450624a913f86be10aa89ec4df0ae5427e242909ea27704e409a8020a27344d40308256a0d318248345137807a00fc150513584b6095c29c81e08e2b125438a5133800a030a88bd11710e93b3e0458ecea263219c0358920a25f22340358944a237440c02a86faa0f30bb488d4b9f963a2e7c0628b7a84371264193821a858b0714162457b82160c9c24c8ea10d4e15ec83c8f26a25b121470d48119022205401051239eda38c4891512b8536146414f5129864e041c150803f02fd449e031813ea24b0a7428a90889a7b129c69e5123813615ac10b5121806e04427b1c5151af907360e781cd1ec508e61958d2b0d2208e434f511f8c5a41027b3cf670cad117e2518d930da60fcc22f8440a23b18b47cd511b843a0c7c1318338a23315a45c4511780d624ba88ac0bd0b1211427b8c31b1ee238c480b511386560cbc50151118c821ce2885c7211a56434a860d0c113052c4e0f98c8494ab29541654b0d9226025c4ce4afd961a2bf40f98b12a1d7025c32ec65d0cf2085a3d6c7ad15de300c0f78c22a1cb19340694f3f817a033a78fc32f0b0e3c7a631c6fb006a4392629cc5318c63cfc58f4c53a1d607bc0fa8c529e1b129c786510583d2300a879c401182143ae57f81e9161501061b88ed3008208b286cc325036643aa858c5390b2504ee258813b0325023e23680a1011d41c618e82b68b6b0c7431d44118822175c2e285b4a04311bc0c94e37981a0ab46164c2b95ea351a10ec2ed1b9e087260cc269058d0876176821c9813063c02d819097e30c9408380a702fd2e5e03b86fb006e05fa57ac72115d734ac7814a7d88d6063a30dcc01172e08ec60c42a99c26062a149ca7d14de07ac5104237855208da10ec21d064a0ce2143c325050e088c1499020858b0cac87f421d85da186c57582c504d20874165818b14ab14f402e8dc6843b09a4192812b027243646e18e37043a0c3c50f8a4b03ee2952162c92f04d23f7c4af8af512c612cc0c78191058a1c948294af5864a0cbc88784a512aa3fac69087331e5a22ea575cf970c352ba60298e1294b329640f881eb17e1296657581e515d11eb63d681ed03d62bd23d6cc0703ee2baa36fc5ef1c6e0a2c0b6461b8c360c9419e832504d2424c16490f3036a178c2f48593053a068c10e85d9061e20c43ed858714b1186e30d8fd31f361b7c60489ff0c5a26d45018587094a3fac39b864d0b2e41c43d68c2703d60342604cc2b1fa6271c7cd862d13963c0c39b87111812165c2c28c269813272c2cb85850b4607b46044c2b838a3e6c31687ad8b2e162460446df8c363e6c7e98945220a30ac497832b1fa6257c7cd8141064a09d431682dd12c61a742e88f03094a443c399873512aa196469686951d4222ec18e848d21f6351c31d90830c26099406f90b10ac2158c0b4832b0f5a1ea408d8129057201ec0e7907b0dbe16e44ad51058c363e6c7e99105185718b44af8945125e258c2c385d1089f309c2278c2aa20b2514497832b1fa6257c7cd81410c5a258c2c385d11e06129488787330e6a1cdc4aa86591a5a18f434287111d4222ec18e848d1ec2442c30980c5012a158c12185a305561c64221461b8c3621d449789b500d60b548828aeea17b09ac8784153863a054c31d461ba20a186c85e888d00d62bca85ec1c51809186e192833d220a215c30d8944a0cf0c740b890671ae642f230dc32b0c5a258c2c3910f12aa348445d861b2219443e2c390d58aca1cbc1e785a109360bd438681910cfe4352886c597184d186e18e89630b0e0cac885814f0c76195c695861b055a3012885c5870b2e2be2884c28b061d1a8e135830e846f0cac15682370d45441e7258e06a20b440c86c805504d601dc09f800709624192881c18b1b4b014c6d250d9864a015486c8076a1ef0cbc87b5101992a2c640f88c5ca1ef162c87b50ffa19e34ec78950fd83e62fc286cc1b321b143ee30e8f2d0e6543e60e282d5161943de30d87370d0a433a87accdf17de05245a750f384d2177c16450f180aa04fa877c64d01a143b634a82b4a1d700d411646978d2e3caa874c25b04ae14e4873c05703c13e5e0ed8f9700c2062a872c00f0161438e1c28548a1c300dc15050df937e07144fb50dd964a) (ReplayFast.packedGroup 6 0xd40b247318aee421432ec40116790d8e0d6865c84871cc41b1896302ea27ac1908243233e0cf46908f31142a0c5c2b2903d189a08945ff82f103ea46a2121c3630e620c8419e82cf122605d44f5896305e20b9c4548a031ac2090a398c73102ea0d8c4f58963235a2672398c36312c626740ba89eb035a2c348d3436386c6380c1908f331e6205d449e888100d626a42c390af13a2071486e8c0d15f61cc46274b6fa31609ca1b1ce0306423ccc7018f3106c6380c19091a91a423c6488b8ee51e8e443c4aa43639c063cc47018321067a0b9c0908f4715f6416c88d8c0d16de45ec04c83629e8f445c8978587038a313c7a38c0c86c701fc82d9103181a015475390df00120d8c01b844f027e431424a8fe6a3532bec5cb805522054666196811ea2f7236c0e288f2a15f0c8478c469f81ca1a7a82fc2d1215d3e0676e8f8317ce38ac77a8a4a9c07380c0ba917b064625e42b3919920be3132701cf811c05332e0d68cca9f0346a41918f81235a260c1688c2d05e244c460e8afb225a098a8d6c175035a469c0488d89233146ae6728f8318dd46a649085671f0245544a24e03a35204848d58eaf05a2380c1788c2c9c07232c0908eaf065a380a8d5c12105ce0cf460e8c2d0606098c16b901910cd46a609081ad02ea2ffc7c19032a34f2dbc5f38bfea34b10046395019a032092c7ec51a381520602337c12b02d107460cf866f03a142662369098a34307fc1898300a33f0c8c19f519d8b163ca230ac3170c290a0e06f8282a33734b47c451998aee3134842c565210945d604682388c772fd48ba863a847312541f1823907c1465e28a8570a2a3005c00880c284730d7c2014121a2a2048411c519585a60aca11cc92f232a25141958175127a251411c88bb091a454419084b3031e046c133862d2036173c19e82cf05e20acc42b86930cb20af28cad11f047145a618a80e522d20af2875c31d21d5358608d811d031e12c450d42b18b66104c139423984724544090c32104c222ec2468175127a0c541038f3910ae039415e865b0cc21a3c39682b10abe08bc0d58d61128a099c090516b84ce0a02886c11b0315171e216842f0b8e0db212cc4e509d6164412c5067802e002405846218b7e12140748f0e82430b4c13f411f894a1882000c1210002047a7b3c63b1a8e037c7b3469f81d2242a2fec3171f11113e8b88d731d190e562588e408473258c4979151064246544a28239072a3ce442b439582ea24f413388bb091a0cbc18a816f22a2039415e82d30cae1a7c0fe916a847305d449e9195128a22ec4b1892f22a20c84833823912c624bc2c38945127a22ec19b83951fa6257c86985d10e663b3c227439592c624bc2c3893d10ae0b4c886423984723ccc42b423984ce123418a816f01ca0af41698f0f0cae463c7a785b70472257c4ad85cf0962102c24a85fd08560e542234d6185ce35848a8519585ce258c4978587117605d449e8fdf12be434c3998ecf2219464e2c285891395464626a8592a31f0474075516b862a12348b5863aa31b0c8419f466d868e19b28c5cd7704bd462605b824f1d21461e29884f2a30b0c0c1654ee5a22626d419689ca8cdb01443368ee4a307177c8bcc62d0c493d9e2db8d329d9f0c748bc425384a63b3a72ac12b1ca9380e7b3916e81d70cb42e88e031e05038607080eb0c7145468a8892094ab3f640958a5520314606116851522f941f683e8728a2ff143c0df4e79848a39e232ec5670cb945f601c81be848701ac0728152847f090c17c823ea2f705d4473903712f145e632c8d2d0c7609ec6a351778b8e170c828516f891a45ba8bac27d1a8d45ce2e38604a2e30c5424380ed02ed3d3e24680ed1e9d35c618e848d0cb234b46b8516f857a3f14433516d806e043a8b5c65b0cc21a3c396827f0c2606ac2af822ea1d741c46b98f889ae33d846b886128b5f16bc29785e6a1570364139465d812e19747e24eaf82ea274447989832156159c0d690ea808f011c75751698cb61a3c13f516380a6030a19dc26106754586004801100ed45762e384f2a20b006400580b098474414611514f86a60d342155129807e00f414d50518b1a414287dc675043104460028110a0f337648955077853e010c14e503f801e00140595021803600340574e1d806a3a12307ce910c1e0cfa52bc06d01a105d61768174949712541f184710865193e2c288308c1f093c05b42918806307a10ec4a5065a16142b3872e82eb41e418f833902ea09a410e860705223a4210ec21d20f20c7c19c817504d239248ae90211eca0cf4307864f14ae306416481350bd2178c84491290b22136c26e908f20ed193e18f9079067205d413490210c1e0874724915d1eca45848a8914f00d6159c81b8af70f2201dc81a8037053d183e83c82691c923d9410e87c90f8a44c44ce90350b0a422414f829d1aea010c03b8af882eb0c7c19e862d043a05d43078a4b140622a481f89630ace193c16a8c1f142a30941ec8d88949705d4307831b063e41e470e8a4b0216159c86090fb00d60b54577912d972e030485e50fba25a256a860d12d13f542f602a818a949708748608a4b065a157c7b44e1da29e042c18d8e1d1141292e0ba860f043a43048a8914f05aa159c612460fa0f20c7c19c821d10ce260c4909131133a0b5457785851496309c12782490322)) (q (ReplayFast.packedGroup 6 0x2d3a49bc3890292340c1c08bee86bb31d468b8cdf00663af46c2835c923324642028d0a9233345488389191f36252449b89510b7e346c2b3891b19f30c847d24949a20e3e6c67c89390aca339463e82791a3524664a4894b1fa6246478d85e692333ec47ce833d126a22cc1908efd123134568878d151291443e8878d158aca345267cc3570aca33e2887c85100fe01b45a74f0b891e3c2a883c48f220d44362018d0aa20f10ac23584caa20712346c5c4b71b16351a87fc007000a01d45ac45559fe215c43058554a1f7099c8c750df89663a440c78123211d43762c28d1d2197168438886ee883f3a342df841ea18b0c540bb41bb837206ec00284d503c139561728e549f6f125c7db50b781e642da735c47f1cd53c4e1978f129fc30c547f0466b80a219aa860c47f201142be19390a121020a8a84dc5e5088d41ae0998e5aa0c70bbc86541df834a077a640cb1d03ce3202830c51706e1416e0078005015d14fe29f84f2a0ab365c2234fad99ea2cd47d68b44a03b0f045b44f51801209ac07c912a980301b40ac4aed95da30540f78c0099e30e346784cf59ea233d41c48cfe9fcf3d4459a8fad870e2ce27a8c38b071a33aa79ac50b0a1e0a72795c19b033220ca78ac04505413bae1968f5105713b96250901c8d2f1a5c6084c8f864e420414f829d034642821edc49907b5308e6118bf4990b0414086807698d733ec683838b1675316661f85231865315602c8b2d807201ea582c03921750a3e147905495fb2c1462a8b2d03d207d457e4c55960a07dc0f68afc965b2c040f78c54960b2c1459681e503e22bf2596cc8f03ce2cb2582cc6b18b207ac5824b1f86120c141514b0b963e31fc64281f716152c7e7728b1f03da2c6a772c1ef03d632ba757c12d0891306602d805d183137761958f2a871f01b41c74c1d893a10f25ebc00f20c12e062e1915c847b08f40c94b599b3e05b2113c227233d2c367f58ae59aca3e22141c5b7050529b65f38ef502fd1cc62848d7c8d4b125c0c245af8a2a07020f1c06103c50b0e71581c10a2a0f6a11ec23d061d04860908cc2850f125c2164243a0823ee409f423d858616ba090c23d203602dc29a84b302420c8c19e8e91181246241138243050e441a113d01b06460cf4259818f057e302474880b70c0e16bc1878253044e05fc7dc8db88d2f377458e468b9702032c594460f84ee2f5a090c60f024208f4190833d1e621a2a349c5bf01da2b92345c2cf05ce0bc417690af1fce416c86282670656071480d80b71d22173c2be80b90d2d183e3078c1c8d07001c899468182c2063a33dd16121e119de01c80768c1f08f409082612082183c17890628c1f3bac09045b1875a100a2d7c0d906c716c41394281a3123c92090c23d02420bc41a08243a312098a090c23d203602dc2598e911812063c09090c50e4a090c3079189063e0d0415f8fb90be604fc00481b900ee314a121d09b047a12cc0c7811b1d2202e482d826304860cfc18f90ae84870c6c05b857d2036173c0ff90411fce099c1958681048205bc34188450d2a4652090c23d0966063c6048e91016e406c0ba81210e4a090c8c48341057e3ee42f9813f1bc200240dc4243847a3a4405b81210e4a05d4259818f2036173c1318341059e0afc1218eaf20d626a2121c1211d5e099c121832b038a3cac53686930cb246848b788ca8487048446d836312d508f61218fa316b2090c1408f31064622a48cf833d12c601ac4b182cf1a4228542b289cb06460b9c1768a031dca27ac0e2831704ce16bc0c2817f08c6125c06f823d14321a2c7d645af8452446c32e428184863e8c5ac899d0ace090c19188a9067a0a04896896300d61cc46c484990122060c06f82e705da280c7b589ea8503090c131919e84872d641218913032a22a479a8b590486244c0ca88a91f3627ac7e9848d063a267458685671e2a0bc41a0833d0606258c80c81ad1406085c1338f6b05a219dc33d80df01da1a3c3528a1905020f242db8a150bfe18142d78e629e2b0bc413183409c03129c05e919c823f0cb42e8811f1c023caa730c315090e39825f1c0ed17c533a624c80fb2345332e19684a70b0a3c525acd0c116b23cc417390df1a423b946658ce905da26a2674d10f05da2772665cd21062e332c67490dd137e16141e750df9dca090c1788fe720b6431486ec1c521fd43065ac8eeb86420cf269dcd3b047d33a64978e0912a9332e4da8e0913ed2d665ac82f1067a0c8c6658b591f363f4c67489d113ce25e477588e699d30d0419e832319962d647e98263218224844c1899905a2099c2c28ce901d6093c88650c18ace45546b588f29dd72bd46a64ccb96b20b947758341060640641314b598486332c191833d16b20b9c86082ed12f143062b391550636159c4e8810b21812d661218ccb06460cf41738323233e098c896833d059e2d643e288672262260c39882670b0a3624353918f16ba028c8ad824f03152d662b3915504ea251489781ad16b23e0c5844e1ba1f61c3a665d09b0ace386c66590af05be4372665ce1b218a426c2b3827519960cc478c90dda2aa3f9a70dd0c521360c6c2b3833d063e42bc0d691ab05ae21142468e1aa18b215c0ca88baa15f22040ca88e6a137219c0ca88caa0b7236c0ca88749fcf23cc0ca888c826304c47a3c05302d5380e258909a9ac3) (ReplayFast.packedGroup 6 0xa647648ed307420e7c1c983d307a2289c55c8aa51576009451881f70a55008e014804705da00a40248ec9073e2ae401480491d920e7c1d091170046288430085350b81008e01480491da60f4c1e88ec907260e7c88b808103ee2afc5528a3709f2008c6f8871881032a44297860080932a3c014804906be0e4c1cf83a1060e011c185829f01f2041470a911701022a1468d8ab9144e07dc29e8607070e052455f8aa514ea28dc52384f90cd50e1e42888591066178c2f0831d109e21545728f02810300a4024839f0a5901260148047060e0c2c14f8105222e36d40408ab90a7e370403f83870712181c2e780490c090e2601491170a6a3aac6da830d060e146c37e8389046117062ce8a2c809307dc31880488a7f2ae45488dc10a5f14d48b740818052011c183830b053e04147558db5061a146c37e823100fe445c1c38a8f0c0e289c040852f04c224a2297c53303d629d2296cdc1008d14868888f12810314b455e402980522acc32380810a5e2a9c2908a288a5f391c51183a50a7d02063238ab3005219b455380810bf62aba040c0290a5e152c0148a8d0a1e02043058609034613cc2e08a810a1e00a454b8d171d521e8c1e08a348b83143c01481eb150229cc7288ea91472031451a452f870e3724546830b0a5e14cc55585c114e519b676686478c8e00a455246478c8e456c55e464795661674040453f807211bc291d0bb153a01ea040c02901022aa48998a808103391c541860b0c0e404c0409133157502060d180810a4614fc28a8a888a4729bc0f78a210a430e6c62a408194fe020427d83870a422a2a040c3870e0a1aac544822b146600b480583bf010100a60148ab286b300b48ae40818c16465a026c46f00fa063a018c585158d00a61c380810fee252c3368a9b151e2b0401481f703da0d645134029951e2b0450e84f90a463a3c38287030e121aac2cc871d0c8e00c40148a41144e01341acca7500ae14f474c860b0c0e164455e83eb1476092c542404d80a2013c0ea8ce5148e0a9c21b90148093253c4a6847f094212dc37486eb1a5634b430e861905e6167430940298a4600a47268049009a0d6420384a3076a120c36b494b81022b0455f85e915851fde0408ac10be22b0a1f3c94b0b7e24d21bcc3e70d41020654d866d01021fdc2378191160a11bc0c8818f157a289c3928a7503de0de47cd466d8cda2ae22e0c2c903d62502040c7f70cda0dcc1c3860715722a6c55e83ad00722b140408abf0b4e35d454f81bf148209d42e04ac589f60e1c3058607151e14a47378a748a5301442944a2b8c16181c12690b0944328845154a9f80863b02541cac522662a1a3fbc66d1572167455d9133150919b65428d17226619b454f850f0a820dcc305860908de0c2c23981a30a9613cc006917f165a161454185650f4601ac3aa85a305de1c346958eaf101e466486987f720321f42541c60b0c0e2a0a596c6071032159455d4929929e161c4944a21a266288254fca27074a19b61ff8d1715090e1e54f8387222e14bc299804704ea0e14764866d165a3b0c5608a270d33294c5478a7502a21a621c3c66d070e44ba68bc47508d244cc68b83e2965b11a42399022953f2a7c336838722622a9a54fc3870cda289c1c58aa48cdb19b4029846f153b01540c9466d870a2cb231bc19f0cd90e1e7668eb7153a445c29b8abd0a3616741c3863715752a768ad8a9f0b3a2a748998a7e9d6f3b341c681a31d6e0e1462a86090c160d3c2798537145a451c5104eb79d9a0e341c28eb700b2289a766cab91c8f068c2878e46809301240a48ecc95071644563453f8c1618241a7853e870f182c544900f150500c61c380309c8f182c304834f230d19ae011838b0e32050433580c500b628ea6f8c15114a528c60a78a408a5713dc38c4025804600945184389a28e28b21bcc05b071214ac02587030e12166438e8df10c8e391c1bc80171d9a0a9c21b8141027d45be2ce8a92a2bb0f041ac51338c1644ca8adc60b0c0e404a8a3c60b0b3a28ac899c225228d3b361c68ecca2632ae41c58a26a25f289c5528389153544ae55283871535446e237818ea22f182c30481a3069a146c279510f95763fd455951079d920fe4769510197ae419283ac56521813e6e27d83871c5d3a161458ee29bdb161c6e94db38636159c8604d85864235c2681c0e7032e16d46c6871a99ef12b40c7407d80aa00dc03e465199ee340a000c651000134561c28bdb836234525a7cb4f029e2f6a584d10103d607945844cf7969e0e2467b4d1b84463aaa68bc22320e93456297854e9a230e942a74ce58a5637b2653c37516712f2e13e8bca98072fd460181e715dd160e2c18632993f196463ac6eb1a392fbe2488f6e961f12541f14b07891e10aa4a4c1e5161d1a9619186a488cf11c4233842a926f0cf41a0832104c5246623584c68cd319a45838b2f03ca2c52334c66903e207ac62d466998da079c64845eb892a10aa27acc731a2209e466b435d99ca31f40f28ca6836306c4287854d0be617bc1ae807f19be13d463a435d836217bc28785f319be31d40f28c9f06ba13d60f88b4e86bb15342f98d971ffa3a12088c011022106c62f7852f0bd617cc26c854d0a1e1424286891909ea0efc67b8d1706ba33dc2df8cdf18ea0efc01981b10cce19a434e8db31d7e0b740a0893700fe)))) (q (q (ReplayFast.packedGroup 6 0xf8c0fe81c508d237ac3fe47b98f9e0c7c13a87b88f9f09d43e787608cd709d43ea866b032a1d841758d448fab00541a685cb190a10c23c3cea915f90d4e00a878706a6003403b43538f5e1e1c3b080df0faa1e441a980e9050e20821a9c7d50f221e1c3b0806b0fe2042c1a947d58f0e1d8407287cf832a19aa1a9c7870ec2208407487f10cd605341768b2a850f0d341a98286853f0c7c14f43c79f12159439486bd078d1ee67cc87f08f470d3c1a6903d0a8210041d347878f5e037c006834d06a6006c0168787085a10c47db8d9d08c6172c3c88d430fe205cc3fe82d105e202c45c147879042037c178816902561ff408d834f06a61e1c4148407024218b441884a51e061e762e88f5e8f0f12c4757429f84d20b7c14f478184d20b7c1634775893e37523b4c2ed1f0d19b66c684be8ca32b0c6aa402d805a09d426184e309b6005400684ed069a0d4c17881bf0ca21ebc1e087911f6e20842e685bf18522ff40f281ad1836302c3e482611b8d194601682f10ca218b47d1833d0642136c0068275037e0f045ff8769035a1db2328c47f005a0c5c328874f09420f0425e86eb1a5a3a3430887870b6e19b47c487808e9f0f043cb465189b600340168275037e0bc4276834d06a63edc2e68555988a308413c8bf6805b027c0168651013e00b43f08ea1013e1552016c74f093e11fc25e86e91a560f043ba82f109c6136c00a800d1fa60cf4316802d0f72019c0b6816b025607843d180fd037e1e743dfca5918051ee67e986ef0c9a1ba469580d101a602e40488fd91b0e1e8e3bc87971e061e2a3bac323063e1dd23d0c6eb1a5a3a323becd991d191d3e261866a8e7f127425d473d9ba212da38ec0c31d211c263848ad101922d82384c0cb018e2b5a2bfcaf916da03145cd44c583ca15fa261c4c51a9e13145f784c28a572c840658b7c8a53031c0648ace8a032b540658b5e898714a41ff83a5098a140430384c30a56003400d80b10e123a4400a801b018646245bf4709802a006c06580c715b2030c8c48b248a03124c28046a984c2360a262c52b09d2136c38485711c16138c2c88529013e1c74006801b0926131435485851a32159440083a516ba02c40658b948d53124c2a088190d521e5a38ec4ad09d2136c384857109c616441a88353003611dc38e88190aca419477d8a8904c21f3a38ec58515791c2670584e30a52136c1fc854e8daf20647b687ce8d530c7481e465187821df2294c52909b613b431884ad09960cf4247831f0c8f173430245c18aca159c3dc45299c16170419b8647013e003471084ad0996124c24885291bf21df4400856501322e4a323c2f1069e0054006834d211917061a78015001a0d342e083ad0bc70bc403b4425884a32da2e9c4a90891170617882ed013e1d3c3d084e309b6005400681bf0c620b9c0f08de1032a467c3be457f855a1e7a294c4e909b60f542b844f1895a12be24984ca87b317a405b43d788c6060a04fc00d002a0e1403d838509c6136c1a7834d013e153c67a4295803e00341a68353022a10ac24b810e813f0d3c1a6809f1fce0a545a242298aca205204fc34f194e08a404f834d069e18b4328434383320f0204fc82d09d2138c04f422989c60d3c5a58b39045213a41a983d7169a111c25785911692169c29385030686161439f857f0ba50f5e1a6834f1fce34545a242958bea1942114c34d166905f61ec82290165027e2c88585169100b627484db005a12642b8809f0932125c234838509c6136c1a7801509da17342f485f70bea30cc6208c47184230fc2b185650ace14a43dc8ed91809027e24c8497070a0d3c1a1834d186230cc6208c450ac615942b0873d101610642dc8bb102fa2dac14a86a90c66149c62c85ef188d00b62e083c10a561e4427884e909c6136c276802d1bde127c6d9876d04c2304a041d0ef0ddd00b61e0852b0f220e141a68401077e0f5c1ea849f1b6630c46208b6b173200b4041809f052917061e0852b0f2211e4231834f069a0ea468e86ef0c9a064405c806701a114be2fa914e89870d441a984c3098a11da296c4e309b6153a21dc5e30b690f061e0843b0a562084227866a8a5714ac61a84c5189114ae529852e887714ac21d83c10dad10ee1a683531b3a14b433643c1891a34741e0864708760d3437486eb0dde19fc32c8d2d0b82193438885b51ec2351c80080df012216dc2af8a4b206e1e9438480bd0b1208fc06881ef0b451c263df83590fa90f0621d87090dd619646968f6107824002384c48d1a39191e2468647097a126c384464788760d3437585c10c8e202a384c34f06a612f424e84a1101e3ffc40c46d7803e0054006801b21d62042336c495229d19ae0ba87f08c8f196469690490b69178e6b990008b83196469685b50832351a2aac80109d2136c2b8853f8aca310229ac585188514be2568d548a570d341a9848f0a5610b4296c5b701be42b2295c34d06a62c1a280c6070956355221dc34d18611096660843b17d110862a9855704b50fee07480e5116d0e7e49c88af01ce21320b0c16121e10e260648c12870f0c6c2b3847f0c250d6e191902a86b309846c242958a020d620a4cc1503e6303a040ccbb03e632aa024c3d10a220da421284210aaa130c1fd40298aa646442b8402580660d6a011cab30052011c01185cb0052011c0118295151e) (q (ReplayFast.packedGroup 6 0x10ac011830b060e0a745478abf004e067430382790a0a3af41f3893f0f3624e4331912f0b72456c55d8abd0ac2160a13dc02309d22984534827b147913a6521827904fa28fa271ca85066e2b0a26dc5890b0a2722262c2791269130e18585cf059225021fdc309060a0a6a1edc1b10a9d0e7e0d6821686f30fec1cf4287801a14547fc421f8d9e1aea108c47b0f4212da0efc4a5080e11ec25b86e91a561b4c30e8619087a0bec1bc409f9a563c4a016c73d1fd5007e23f84bc80370c740bd401588c64192006c713001a130c27484db002a006c2b884c50fc1006e0168d210e9d005600d802d1a42003401683210f92138c00a8261040e3c74837401b8b0a003426187c90f710036006802d0986027c143819b1a421c4c3b284c3013e12843aa802d064213a426d85710aca3ac41ed874a801b00b4261809f0f9200347e981df06861c4c416801b033220c43cb878b21a61ce423f8f2080371f2401681df06860056261809f08fe1d3c1a68210801b1c4c01682f10f92077c1a18321002a006c79c8dfd005a348427484db0ae2130c04f8fd30f92077c1a1902f0642007c00a800d09da352c0c18d87037e0aa410f812b02ba1e7c1398669061e2af426285870ec113162b2881887b709844148dce878301ac068435185be36fa1a7c4a11fd50d361978dec83bf00b43e484e303be0984103882120dd077e00f8015001a006c0ef434384c235e2108c3430ee100b6108802d0986027c14383c10eda0a5624f8db2850f066c3a14211802a00b41a7800d04220a1c00f83230932060c08a82ed1a4a01dc26d81bd067a0d441a684e90ae60f8c04884c5052a130c04f871309c612c41ed81e1027e1e7c334818b01721d240cd8fc687b737ac73c85e9212108461a7802d050e131414a8499064613a400f8015001a006c10880c303060454258818b1bd604fa1a7c4c308020f6a143c287092e14bc00a802d001a01dc1ed84c3069e0d342d84287802a00b4006807707b6125c19184c3069e0d3419e8403075a17e48a742299a3e22dc0f28b12805b3f4c38983db0986027c1a8834d005a0b947ec8d43025602e4231880f080205ac1f180670122033423f882d0c9a1bbc25b402d87b6130c27484db005a0a1c810857310161002016c4c3013e11fc3898fd3005a20b425b86e90dd634ac69687a50dae1de478181991d1a1e2c11487ea8ef30664746877904521f7a36bc7f50dae066475087968f4b209440e8f030ff11e7e41687b30f4e1e7c3d28f0308f61cf22e0c24b0b8108a6006801b045128a61758fc0905b128424e882c9447128475847a39a5a0e1a2bacf23070d0f6e2ba84e909b60d441a687a30ae60f6a510c0b91f8d17068c28e9e8aeb13a426d85750b82342250ec21519791316262846909d2136c2b98fe51439131626184e909b615cc262830708de11a400a8351069a28841f1902108063fdc0c7818302ba2e5a510c4c3080114b6197858b017a3c32262c4c50a5a0e945298a3b0192289a328c02314c513162378469144239443288023066e17bc531830b05922b0453a84c5151d28861838a210bf60ce2510c46f08d219423a4c5670e91287627484db0af2170455a47f1861a1fc24a7cc8118e5252e242840701d2107a494c023045922de63f81e9195d20c60cc87708e870d0c3a1482989b600343e88207045e415c0df482185ca373a3fac7f51d1a209240ac32d1ba520461908f38901f13a426d857290170d441a68b0e900b0c847834801985e407461b47f7a19612fa3f8c023045d1f6e1798f888fa3008c186830704c208ba3e4c4e909c61c4c2c847af84c22a523d1c4e909b60d34810857307bd1e4619183388e27007c00a8713096618b432747618aca1f42389c62d05e20d048c489368d8718b47d1466b8d7a1bba327c243031d164e36184b686af12040cc871286a736347f042958932355204fc09f024108a675080b31f21027e3358791013e40bc41084e909b60034276862d045220547508d210fe217343e481c10ae616fc2b387f718f508a63358791013e40bc41084e909b60d341df85650ae208a41c28357080a33ca114c565013e0bc440282951b9e08a214ac3bf0f920c6c3d14229906213a427187db0b26161c689409f8242193c04f87f10cd61e44191835309d2136c1a682950862060c41084990b7e15c41148bde813f193c33587910646136c00a84ed0bea173404f8497100a061437d8ff68c9f19ac3c8810b10421214400862d0ec234843e4831b0ace193c69847618cd61e44191876109d2136c00a857104521ebc5cb806b168d2006335879106463e123fec12b0d350a1e07f82868fef06b43d747e1880230da3dcc401187119ae24687b90fb619ac3f8831506a60d441a681210c5a0f0441881950b0e1d841e78fd3102a20a486987330cb234b40bd86131d1a02442af8b0f10411ee633587af0fe21ee41738dcf0f921f560d687cf9a9a159c3948679218d1ee626d800d0cd606fc3d787fd0cd61fc4168826702e20d4c00f800d069a12347a78f0f104216dc3dc82f1021e10c23dcc4db09d2373c3e48573035a159c636466b8f5e0c7c3358821090e0bb43e783c10f7218b44188fd310521f543ed8dcf0f92193c6b347d5863a0d4c1a8834d0b0e0cbc86983cf0e661cdc40a86591a5a1a140bd86130122031c2af8cb1047e) (ReplayFast.packedGroup 6 0x14ac52487ab03361d12373c01d060e0ce21cec39d088d14ae0d281a3150e297c0f48a6e8667007418382ed067100762958567034e06a400e831f061d00763a081a703520c3c1998323001600747928089021e1d543738bb88e830ce4188831f06461d043db83410ed6068c318862d0f8a1f2c0cc84a1091a18ec6f147418ace14aa389c5670f311b9e38986e70ee51c4e3a3801d0016043c0d187410e26065c3cb87668e8f1dac3e281970e8d1d063d5875d0f1a06b40728bba8e271d140d681a318cd1b9e3f681970e9914ae29584eb09ba15cc60b452b9ab60c8c0058019015e0c7c0d281a301121d3c2958b7d18ca321c65e86e70e2633140f487488e270e947e184048dcf004c75644ef834e06a420ac321061d096613380ea81131df426e84ef099a173412c800b003a0454044874d0eae1d142df81a5034610542488e890e821a4c0768bbf03ce2f1220ac4eb09ba06940d185710ea215946528c7b03ce2d5a12cc00b002601da044c77d01121334005801d022a18c40058013003201dc256841520ca132c12c84691ab60cc42bcc5791656053456e45798dce052c5e644cd895a3c02044c01d0efa002c3a58323021e022431884eb09ba13bc25687131e02132c24885790eda1d343a0875701da13323b6c76d0fce1e0c07284cc8e97069c0d4864f08d20c3a327c6312059022631880890c620c840d381a90c9e124470684ca8c9f13ac26e81a7034644142b88232899b2ecc5db85bf0e9615ac3dd44158c56193a044c4ad09263bfc3be800b003a13bc36484cd022a352420a8183060e0ca404484768edb1db45d8464f80260074256864e8f2f13ac26e857303461dcc294876b035a31f23bec6310ef91e2e27284dd034a068c5ff8c0d03d2079c6258d1115f51df6178902d099e139426e84ef08c61df4389816d1a221812278c63109e118ee32c8d2d1d9e18ea294c5670ed5140629485008efb002c00e848f0926045a3bcc62b1f711dc624784c68edb039c07487728ecb0fe4263413382663972224c4470892173c08d8f528ec30fe426747558f6e1d1c072876a8e9f13ac26e85728e971f8c2df88068e931e6404b8766850f099c8ca4271840e096c194830f04de09c414380a1014e00823a1c09b013223321acc3590dd51c8e06886f509791c4e78085cc8dfb121431a46d789460dd41fa46ab883a037c793402f805e3a321c0c19118120e0234ec49d0a711a6600b80110a211a261da8a4d1d39199e67b85df1c411996250847b0ef90a1e10382571ab20a1c1164625895618bc31246638cb234b47b34651885e3fec215461d8cb234b42da8d510c21012e2498f94804f009c0f3804b0d12394a305c07500e600822efc085007a00322ecc5df1dc116c602f837c8b07154c29b819c8a7311ec25d430b86160c1c011829b0b9909362548e7683bb14e412682bb03b900360068d3686b700341ad457b801a437a297c00d1c05145e00690fe8a2300346474507801a42ba282c00d210113f60068b5889e7003485044ed801a2e02274c00d2275138e0068e74898b003481a44c3801a414223ac00d22ed107e006857a882f003484743bf801a3a5a1c6c00d0e450e06006902a85b300342ec42c9801a39a210ac00d1fd1084e0068d9e8213003408441d3801a37ca0d7c00d1bd1067600684f28043003401040718a4a012c27e81f1004e067472981af00e20b4c7518ede835f13f4721419d8a4a13f40f88de6813f36ac26f83bc80fb11fc250900880a3101c026c485083d012601d836a805f027c3904025804a014402684e300460c1c1858a63151e13f40f9807d154a38bc3828665005e290473f829d098a24d2012c051009201342718a9b1b4e008c5318a8f03e613f43048aa50a0e38bc13a84c50e0a1aac33280251d7e06bc20b85cd0a2215a455d407d9b4e0122028c049009a014402680491b4e15045529131221e167455e8a2b150901466d3912a809301342718ac300fa01440ce8ab314ea2a3c0e98a2700460c3423a830708de11a41858473071a298c55f8a9b0a2e39fc02486fd0536290455d8233203e09dc10a891483a7289c011830b060e16dc14e807d0716298c5528027098a3af41648663070216640278a46833b0134271802300a201f45618a8f144e298c53a821309860b6203ec02300fa0674530407d804607cc0f68a5c80a301342718ac300a2194488d807d033a2a3c53a8a41005e09dc333869d03a60ab416cc5e91581074e16c8a8e80a3008c53184e3009a446c0ce854108d2181c2398a8f14ea1314292860107022a940288507153600ec6ef815d085e29047ad802f1576198c2cc81d30b3a08d42cb8abc833b07cc0f48a70809b138c5618ab9033a17d41df804d04f513165478279157d0efe55c8ac3033a17bc27185f5098a0c2c0118307053a1944164c30b05922a3c53a83bf15811316011830b060e0a74186847508d214cc70e90e71c66153c11982cb0a1a01f41f1827b15760f9e2b3856512e506760ce8a26877f07947f9419d95722a1456184e30339084e011830b060e0a745478abf03e213120cec02314c617d45ed819d0a1a153c2998a8f157e2b0413c8698833b008c18583070bea0a74305846908e610ac274819d0a12401c2b88573225e0efc10983e7201a2a82274c46f03e2079c5388e510321067623985f508d2))) (q (q (ReplayFast.packedGroup 6 0xd1c60e8d8f0d39012e241804a843f0d141a58349043d012e24384610c620f1c415804b0f11121e2418461078e20ac3a2848b090e0d141a587e709251d1624583c701ce03b43ac8fb10fd1124e24183c708c220ac08c857d0d8a0d1c1a488068907122c1a383491c421f2467b44618916124c230816f090e33dc08d848288c3124c25284f108c21dec1a487451c421b6405c863f0ea91d161a58347087e046c67b4493878e124c2458347069205bc24384a70e8a1b143a947e3865a174421e863d1f651f2608d80b91fa91f161a58349094a1a823d8c4850839122e266848a8f0b0d2c1a3880a8917122c41187b10f0a18bc255816f078e206c26584911012128c3e247b1891618c40b8804b0fc5122e2458631095a13c436487848993122436a449389e21e22245c4ad078e18c4780902d10361244252848b1011120e25286d4843f120c1e2821f0839122e245834506960d240b780990f910f1e41284a9078e124c264846107fd0f1e41287b10352205c1e387948f6312a441287b110520bec3fa48298b0a129c1a383490e8a1b146ab83f6904b12a42488fa08dab0d2c1a386d4903b00840098367085920661bd837d09aa00141b647f186960d243f8480f868a0d2c74685bf1bc9202e3a28ed6871f0d141a3838e900f410c1f847f984d2436a3facf3d0d8e1dfa3f8cf13094e19ca36ac7450daa10fa3f6cf6d0ad61ca435e83ca8fd71b543f3c6cd083911862308e0a8fc713c43ca47df8e8a1b143bfc4a7068e0d243a9c58507d911861fc875306960d1c1a487df102e13c425385850efe0fb40b7848d08c11f7e1a28347069238843ef80b9091602641e286b70d82364c33083ef0946129c4158fd320e206543b147df89e21f7c2c287948ea704642be862f07f20d1c1a487e309e238843bf80b902de12341f886c50cb21d14251880d1fa63dfc3a98809032a40a23f1c1190afa1f7e1a283470692388405c84890aca0fc470c83c28f97161478647c99d8a0f123b2c4910ec90f1e18e8345078d1f161a2834b0692122435086b71e950f1e04c83c68f7712446d147b58556325a3d8c48d09121dfa3d5c5b722851e662588f2e82b701ac16b815a8f2f0c7c6f5478b897e1bd47f1476d99c62d540f58ca28ecf2864489844f13d51d764a98569123d1d2630587479b1a0ada3a2c349069618d222cc31d21810136746804d0e56116435f85388e3b13e484546678cda40a2305c47d2049177e5ad8ce703d632a22c1c17513a915ee2bd8b2b03ce31a22bdc1e503d62c0a297c04322fd145e6b68f3c8a0f141c28b883d01da224228bc0e501d223e2283c8e110f6039c4e944fd84fa42a2005c00b0bbd13ce005860a89df002c2c144ed8016199a138c00b04e10e060058380801b002c006435b80160d6a274c00b0af5138e005852e898b002c28b44c38016141a23ac00b09f9107e00584f2882f002c276438d801613a216cc00b09c50b26005875c8527002c26242158016130a109c00b08e9069e005841e834b002c20b41a380160e320cec00b05b1042600582c88113002c10a40218016084a00ec00b02110066005819c80270084005c1a30026002c0d280190112069c00e829300ee1c72149c01d011200640d2800b002613bc03b8292803b007400c8810803b006400e471d8bf6314a389c463031d069e00c8cc282bf0cbc6a04089803213bc52480890f56006400e832109de0ce40d3846f031e066c0cc87450ece057c744462188de06422f1cd7b0bc632840f38b508bc707d40f48b148a5311fc69844eb9612325463781e71665139662581e9181913760f28ca286bb338c64a81e918dd0cc62508db284770cbc23f8dec834f11a46ad40898c621da4044403187f2382a00cc013003200c419a823b0e3a0c8419184dd09d615cc0058019015e004c0618e21024211fc3a381a70ace14a43da8199069908ee018832106460c7c19a8331231213ac272859109ba15cc0058019015e06940d185e306ba1e5c2b387cb0b0a343c3c581990475178e3cc87490ace2e4a11dc0890241069e5d48b93018e3132018cd5b08de188426e84eb04c215cc0d281a71ab611bc11d80310bc6159c3e58191049e16143b545e38eda29dc0f28a90806311bc13087b10f3206442b3824f006108ee26e84eb04c215cc19b823b0e262b2211dc1a50016004c53d823b03ce178c517476b8ed62a4c0f28a7887231c5c82a406f8a8e01bc1c847b985820c3a3dbc1a3004208340e98eb51b8d0f5e1eb818e8f6700ec1cb805900f51e9e0d891728f4b0024002813e8f1b3f846c6878c8f3f037c0bd4081810231ca3cdcc9f22e11e4e50e8b7a898b0b8c262430b8c120c2a3c6c1970e351e0e16990fa82670ba4099433b86420cea34cc0090d31176631585d88a1f143c8be477d860e1fc23b9c56d20991db60118a648ed7008c533423b804629aa11bc23b046d07360cf81cc8ebb14f48af4757894e34a23aac4a321691d4618d90168e9f0cbc867438d85c60e321dfc32f1a790a3e011828e861b0c341df41a98c5a3ee20d3c1a70352181c187474d82360962277c4ef00391d2e05e83568e8f1f2c7e68792856f0c5415b47418b0e3c4c0e28d3a8dcf16f42dd84d2898f3e7c263462180324192295ce3718a10cfe133862086670c6c83a401d803a0c1c19f86e705e20ccc044801d0bf6) (ReplayFast.packedGroup 6 0x421a264c1d70025124e3168f30891735c4375446184d23cb222ec0911e7d115e05686a8888b26044e789f513f216fc7b8443f84d2406220ecfd90256350c0b4816b08da08e408190bb00e6384a20dc4a11f1d104e1348a5487ef06b41688c6e8797162c0a143c79c42063c09181a4878b0cb47ab43c38c623cc21cbc2c1071f0364030813e81ff0984025c2ed1a49007600e804b090205bc24f80fe8573172c8a142b3856607b415c434b8bc2175c00c434986423c72025c01d091a012c1a4882f003a05bc3ef804b0692129c4174349809606a42308826868f12c41a38eda868b18b40904193896202240c941838b9e45e20a3c19b097d02a605180a90025050e0ff815e80cb36240058e88803b0074032814703060d1423f84a11db602e425b86e91b26050a1a2c4a1069620341a287e9078e0c5c40d90750692066c3ac434988fe36841c78e58868b12841a5880d0216206c23f8345069212dc37586b90d9a0f141cb83c2871f024424587c0869711fc1a5834907961d640cd838e87973a843f483c702ce206a0c1c04b00ca051c00e882700960d141a4832307ee1f1c2588edb0702063c40f84850796060c72b849901221fb440943cb890a012c1a2834901be002c1e18d890da2204c35e856b01360f2a1fbc04b09623b6c1c0818f103e04dc690866b00960d2440787ef17e2069429687d887df102c7f743c3868a0d2c3d8439781223df21a3c00b031d089e8538d88828f01940a3821f8c5a089a0a3c01d00ca20ac0a38817009620bc23f834506960d241a38091078a1aec35e86cf0e520c8c10f8823083a106c06f85b70b7e1fcc17682a10672088c7b687cc868f3df4025882f08fe0d141a583490aca0f0c35d86cf083a087c4114147803a20ac0328147043f12c41c041478932012c417847f068a0d2c411821f0b7e1fcc0a387270d9e1aaa07ac413026e03d4743421f9046012c417847f068a0d2c20d86cf0e4e051e025882f070e34843e6406580ca00743c4877f0c7e1cdc7ef8f750eed0196032879482870d1c1a4849f07dd0196025878f00ca11fc24f804b0f1e03fe1a583490d421ba425b4065803a1e2476d80b91c8a012c3c7834708ba115c03290530afa0d1c1a4859307ed01962228aa2803b0d1c07f801d0f2a391408d821f096645e431683831559007607f801d028e012c3c7834702860e5c3bb85cf05e204ac7ec82cd059601941818e9f04961dbc55187f0843f03fc0a3804b0f1e127436a414781fe012c23f878e81ff00740a380fe828712941a583470fc503fe07f866b00960d141a48e570122050c40983c5009640bc40f834506961adc35d8d2b0d9e106c2db85bf0d861fbc417829f1e061fea0a1c0ff1cae40bc33581431d12118c1a38349090e1f240c84143893a02441a2834b068e0d2440483c50d6e1b4c21f811b090d03fe33583450692037c07f84930122087c24e84c902862022264c21f093a19ac264421f8096207c10f881289930d141a58e64892703f407f849310120f1c3f2449381fa03fc02584c90926207a264cd8708c61274025818f023613242008ab08cd7012c23f84891025130616c818a89270f1c3f7448b868a0d243f6448385b2121a0a3c01d028e059e07f84c119d2059a0a3c499028e348467487bd1d12361c07780a305b2391421e88231e221f4a0a3c48308fe127424c834506960d1c1a48ce91d12361c06f80a3083a0b64365818b1b26051a241c04b1d4233a43f783c7103e03fc26081679cb20c0c05190b705b2004c0b3818a887b06940c543c7890a203a00ec04b003a1d7c23f804b0ebe0d1c1a583c70b9e307431e86ed07fb127425b43c7878e1d8c722811b00961d7c24e834b068e0d2421f86d90c7e12cc82981910afa02e41fb43c780961d7c24e804b0ebe0d1c1a485850b260fb21cbc49d06960d1c60e87850c7a0bec7d9401d803a127423f819b06960d241c7ca511d39050e25b866b078900760a1804b0f1e207c00e882f09660e020a3c0b907dd00760a384971b0e3a24051801d071e1b6431f877e871f1294025834b068e10fc21e811b023a173c0c587fb00ba0b9c16641478096125c1a28349102612240a38d8701220f1435b8a990f89051e02588130912129424b834506960d1c1a48d8701220f1435b86d30f8a10fc5288ab11546051c1cb83fc87030c8c1c0414380960d2c1a383c7094a120c3c78143090a1d543a284630926063c08d843f0daa1b6424586b5071e200a3aac485094a10dc1a2834b068e1d142498e8901be107436586d30f8a10fc245811b031616c4551474580960d141a58a5102ea1f143f786cb01d210720a1c3c70e8a1214252834506961f1436a86cb083a050c6184753871a40523a2c3451531124e1a2834b068e051c0a587eb087d122e5518397872e2892241c47b078e12941a2834b0916124c3e286d50d96120a249c34515322ac41a3849307262a8a249c48b078e11ec2528437068a0d2c1a38aa31cca050c7768a4489170f1c23d84a509721ba452887c4890f1c4c74442278ed2089a1e3c04b078e20bc74880b91c8a046c1a383491fa90f1e0cd83c68907050c20e43c788c2012c417849d090a0d2c1a3880f078e1a743f985cf0dd21b4c21f811b023a1ffc171869a88c318b405b857d2036173c1a583470692128c21e86d90c7e410c1fb43c78696)) (q (ReplayFast.packedGroup 6 0xcf431688b91222161c197834f0e6e1a1438885a30a8e165c05e874f1a7e1d7c0e28ce503da04ac359800117d5136e26d87888f2b350c3aa8fd88f1f02a46c445958b2a09ca3c4c3e50ebb0c8c1318f388e77159451144db87ca3484368902f0d86136c4de8a0b1426276c1a786e79aca3a3226dc4db0dce0d4c39d89a68dcf272405e86b68da31b747c880fd0907028424141f983f21d72264c2611abd07e61f281f902ea279c3bf8999206e159c487902f0646285c2df895f14da06b45fe8fbd17f5000e00186d083f30f943bf86e70f0a11fc1788d1d0dd619646968789063a3f6c7b085b52002351c04880df0abe16dc2648977089e18ec0fc8e2b1495132623f8d1d0dd234ac88e829f09923dd44c04789893e36cc4644785893236246748e89014603bc16c843c8eff0c843bdc2611e711dde02383e28edf07dc58c47638abe08e23afc8d911e2071445c475d87ca1d642cb84db18851d66178862d126d1d562318e108e8b1d1404d809911911d164c680971205165627084e70b2a414a373c5770fc21b8e2b2856713191b7607d80a71cad1b6605c8e28803b007437341d1803a0742070c01d01c1073600e81cc8c73007431c46d5803a1b72368c01d0dc51abe00e86ae89a700742694633803a18ca001c01d00051b3e104838c8d9b02f42c6c5890d6d0f9606883e50b1a1b3424886311c423e5405c8f31114e38a443246cd87ca22642c680d10aca1b3c42180990d9a0f2445346cd8d9e210c31884ab0ed23cc436646cf8c620c8c7788f051ee63cc478c809101be0bb442a886511163dac43f46cd9e0221fc4328efd113d16361f280d10b1a13c43188491108612b43b48f951e0221fc2cb84db113e044c5f1458d90e6226471080b90d6e1aec2be8119114d0f962c683e48d970c841038e4f1b9d0f961f280d1032a12b431887690d92044c5dc80e501ce2782362c4850b7e18521f2c0d10d72034424884ad1c4233dc05c83e51222161422888c907860c84253805b11b241948538eb1011a022c5eb855f0d7b381c1f180230f2e011a1f2ce2119ee016c05c81190c5e18942be845111920c848c6833d07ca0afc5eb46b99206388405c86b912220bce2c284a7076a3ca43e586c505e6466a35dc5870d6d1ae671080b9023218bc2be86b711b23cc477d88c88d6f15941e785a105ea0bcc69c464b89220fe47a145db8c963d822ebc31b1a4d0f262b2848907921adc35e8d2b0e521f6c79e453b874e14ec6dd458d89e20342143c48d057907ee195828681a303441a281fa8a43065481b435984ce37720fdc0d1114a286c0fd8359121e0c8c4af912d00d614744cc82611a42100458e451d8646159c77d8e291ed2284405c832d0d4e062c8a9838d13fd0d66246831d032a40dc0ba899913ce0c841038261057a198439686130abe1f44117830f035609948b482d712bd07ee06889c7065e07ec2c38f111332348486a8a1086a738043638f1283f72294487848d032a05d44f385210579034606881fb06a60d6410f884286b3127c1ac4353843e066c259860708fe447c31691791bae02dc2ed858d042a06c41a98321040e098407f830f04e645842eb88b9093e250c87584590abe14722ebc06b16490d4e25991791bae18b405b82150362127c2eb819b08fe36cc25e88c906a625da0fdc0d103f6229c25083591086161433888651a4203fc44c873b10fd19c618d8e2686b311fc0cc9037097a0d6443241fb81a207ec0cd867104c23484879467181a207ec191912d033611fc26484a10d7201ac33884bd1b121bbc04890e48d7336cc48f4671880215dc5788c3700d61d72264c295133507ee0fd82610642066c264819b1ae21bac0a344c981fe0984103832108fe244447284a10b0a347418b90752182205437489030abe23c46958d590fa20b9c6b180a501560c3c2e7838d04de132416641fb83f6066c464899b21d612840a38667131a116437589930abe19646968fe11ec216d46a389770122037c2db82ed05423aac525466b9b121a9c07b80a3071a10f20fccfcd1325034606881f88ab70ecc04882388ab30ecc1f940d1843e0344439821f1086066488f888b0c5a02dc2be8855038a12fc05e86e90cfe08fa068c19b0c5a02dc25991790bb6447c6eb86070836034481b90eb0ab114764a9893b089e099c169895922d2105c1b281ab0a3915668028e4b0ab615643358321047b424c11e915104e503460cd857d01a22362335c19b131a12fc37586591ec240a404882391325034625f80bd0dd21bbc33f864d0e2208fc06885a303de22e220dc62d0ed107e623f81f910e6229c19784a1069a161c75881990836159c42188991a4221920fcc1f90cd619c469086b913d2284c18b84db079d1ae60cd84a10476269c4de86ab862e41d2338c19b08fe19c448889e906a6051a338c4a1097a1bac32c834d11b23f844d3466b833611fc14a86aa83f7066c6d984a1206e24420fcc19b08fe07e40fd86ab1a4219ac1a689bd0aca4372335c19b1426159426d87f683f7066c14a41f985da0c7c0cd847f0cd61ae40a386e90dd61bbc69586591a5a3cb43388f610b6a4004134809101be157c81881ab03f2272449689b300d6205416a859d03f507e61a7896114020b540e2806b03f11ae60cd847f206e1aae4cd834d12d119ae0cd847f11b20d3448845d785da) (ReplayFast.packedGroup 6 0xaf615e89728f7b12d420081a90f79187e29f861f08fe161440a87ec8c3f1284197858b0c3e1cdc31f834d08aa3b6c05c83f28fdb3f7c4d747e38352270229fc02f0aee14fa3efc0bd1f8d1ef62cb8589187114e62c2858910ed065e0cb853883c71f8c0f14667832e199a3a4c1990e9115e62bc87ec852f0a5c3de47c9833243aa3e3c02f00011bee02986fa845b373c1038261064208b2224c32d089118ee18e863a8cc70c74331437982820de216dc1f305b51f16240847d11a91db60368082820f0c9c083817e8dc7161440a4647807200dc1fd90d889fb0cdc608436382262ee215dc1f518cd0a2e1b1828a83b3081c0ec84fd057518266e68c0084e309e45e541d784c21ebc0eb82708af7098410383210af50a3e0eb87ae845b0a3c11645e1906643ac42840dd861203740e9442d807600dc216405980aa0164797457b8d521f14117456d8686112a27ec6090ada1df2277cc7303cf13bc59481e7191513be0f8894889bb137437181f103d6315a26ec57b19190f6e2f083da87ab308c1ea81ed21f90f565fc81e5180d0d761ae83d503da07cc62e43dd8eda0f7459981ef192911ce639847303e6079464c447399a207a464543bf817a0efa208cb4f19bd0f5626e8c78868736c4223402f805e1f7a046cc2f175e31cc27e8c3a8113151c65d402f81123b6c05f802f1b9e12c413080ff040e06a419082e70be20ac4223818f09c60e4405583430d5211cc6bb84ee805f02240178261096a43ca044cedb1fa61a0c3798edb01120c84017841106721a0c8a884b106420b9c17684e3214e0f14046869714920ac41ea823088233b6c34187c7011212d42008df90d2d022676d808900a61a0c7e9807681130cdc76d87c90f8e06a401785970d0612c47e98fdf031e11fc7d787f10ee602243f686470f5a1efc2a687b1082206fa044ce35011237623f8c4b50fdf100461a47ed9c762bca3f5cc2115e607ac60247e988c611b41f146ad9d761132323c6ad109516a62d486468dc715ec58843cd8f7a08ca0d7c321079a1ebc3718d771aea39240d746e3840e44d41e680110dc51f1e69084b508021f1a3f3c0a109c511ce118851504590ac623982b1061d023e104808e8fcb008c1908eb88fc7371429990951cb51ab61a6885883c71ab42f7853303c611323efc02f18911f6e6c690708a7314e46c69028874f0e9c01d83ae8847102c22380631c81022625885cb0816450c73184950bd61b940128423082e02223ecc7a11a3902261dd808906970e542f0834a8fa712d42018c348f9b157c22c47c9896a100c3e3c02f18691f1601f8df88043008421743d587aa11da3afc75f014a004a3e0cec91eb608ca1d4c3a90a1a0dc23bbc49f1e5101e603c8af089c309cc27081e0826741ac6d381328adf0b8c3fc456d8ade15b400c475f8ebe004a3b7cf370eed0f8602383ac87bb1dbc3b642f788060f7417b83e08107020c25f47bd8046442237fc0a10dfd1ec62a5854d00310136074804c813f027c23b4795862e184220bcfed0ee50d2e205841706960d942f5475f83a638e237fc0a70111197e05086fe8b1b0c5c79d42af88f60aba1e2cc0903a50abe23e8a0e824f071415740ef824e03bc0b4428b83a60c3a09bc01309e63ed2017c4b11fbe1d7c1948d21005e081c0c8818f017e02240538bf102fe197c021846904660c3c77c8ee2805f066c3af802f1db602e47e98d21035221dc2c6889c805f066c3af84a10962063c09b8c091db63f4c1948fdf005e2fc40e990a71b0e395c234830f0516381c2af8eb1078a21b2017cfd31a4200bc43e873b10d500be76d80b91fa634847ef8317005e21b4437832d0aca1d5a017c4b107023f4c690802f0e76225a19fc2d3067d1d7e7ef84b10ebe081c7e98191031e02fc1908261011206a407f8199033620ec4238839065a161418b83cf1ed220fc2af8d348f13162c69d8f128ebf3f7c7e98edb035202e40cc819b1e5620ec41b8847038a12847f585871a75035e00880050229005e00b80d71da118ce31987028e8b0e3c12b46ff814e004a2eac5d504291b8e6bb82728c1706648388d8d0c151ae610383290dba0f5c21e81a505b2023e047819087af048c07783d68d67071411f464fa1da1cd20bcc31502f1189e26c8e7c868b17fc5ed86048003000416283448a3b071487b434580020d1431883e505e205c419e8321016a1d142bb86e317250d1600082c509e21ae2162c4910c9d07e618e848d0aca41f47c4400187ca00040fc82c5121e0d1450d858505e2359c6e78998858b07e400083e50d86286c1788dcf0a3a26620fcc00103f20f940cc8627058a1acc48846d1820605a2359c77f119211162c28670858b0f940008785205e189c3bf86b30dfe0b1436882f9065a1112313c1f9033200041f284b30efe1d7c46486710afa18b4313475f8d860f923acc43d08d603bc74146ff86461e52368c6e31ed11ace4cd8efb14250b161788f911a9603f436f400183f2000416244db9a9a107671886fe858b271c1a28a1b065e136c487831d07ca0bc42c383cf12be284416289ff1a86104c24d89e71fd63da4399855f1a5a3a3420e8a1689b70f944e384db13321b0c7888a1a89b7271c1f28d2114221b444f383170d86382450d400187ca066426d80011192066446c856714461d64488400187ca0c8446c814105e2))))) (q (q (q (ReplayFast.packedGroup 6 0x66411d8d1d0fb6227238cc1990902347437787110dd634b432c86e91b2619fc11d80bd0e96127c44d8869064a0c742308f610c26158c2c4888f012a1c8c11f83f50b46071438c489b8332120468e86ef0c9a1bac69686590dd2364c11d80bd0e96127c25a88b70f8e16247e383f30fee02441d9855f0472226a45bc19909020c740cb85db0b6a184c3088a57132e024406f855f0b6e26241af8a4a81a701b4069489f8b9606ca44dc31d09021c6c3758d2d0c2216dc32c85b501be1bb432a8d0312ba0a7c2b789fc91173c0c4364865852a216a04ec09d10c9103e1048e3881f3103c07c8e6290ff187c466487b8476220a42ac0351c451ff64668f03118506d619282ef04d21ff40da90930339212e07e8f911e4e029c050846305b206348b18164907f1afc68e4831892a198a417c88d11521744452481d892a207230acbe70c290a1674685bf01da0a12380c6790e01112e1c8844a905b31f419b8c6c90572cbc612814b179d20a6414882b03e60794650482b98ee07b462d482999c231b40f48c90904f209c41481ed03ee2c52414cca103d62d42413cce1165e07bc6484805808a0db236dc8050db64662411c7a51c692026002810e900b1294404475784de03cc7a04751927a099c4a246f983de2cc2360c2e90df119ce4e58a03038a258a317d1111ee9189620586508c2b38ac7c183e28bc306b44a2457b880e19cc8cc448985b205aa23cc16d048703c40808012805300a42f08e210172090c7ef84f108f220fc44381a9113a0cb418e8e290eae21842af857b104621ba23cce210172090c27884790c62159435d8829091111e627886251efe1de477f8769108e228c23c88830132159430a46258c5e07e44234243899a090c00088970c4a1294278883f0c621da443e8e8d0e421cac69586411fd6398443780971e622182312c243112e2274312862f1f3a20fc20d887d022616fc076880523123cc41a0857710c217b42b38bde891307e441b4243899a18c40008243094a13c43b484890aca15ac4138b0d06423cc441b8f19067a1b04435886d059e03b47ac42438c6213c43b484890aca090c45188471056220a121c4ad181233dc27886310486419c4028f310aee1d42415c0990c2b16fc30a8d731cc120a679888278aee02d43a8c1dd17251b0630e88708cfb0c7418d88348ad70c5c18e883885ff0ed4244856b0136413c76386c105fe19f43a8482595ea3db2411c789038a2142405c3b509463d12402c4ad1c8a17643bc91008e031ca46a645e19136178419081210aca1b3443a826101fe18b478e8881035e22a4380888c8fcf0cb43ab461d8912159435d80c71e3d17864338efb113516c60d480008aa721b42e888728a1320ec2e8884289cb0c7430e437b860a08348364225844a0dea15fcfdf10d908962d885371b4e0972014c0291136159411288671eda1ca433c8175013622041cf8856844b00a444d82bf02ea220418b8225115213941308e0910e913960ba88810bfa1c84695832109123c744468f03114a139405387e689cb0c840bf86a501be22842df8f49059e1e4215fc029113643ac42242258c5a0484014c0290aee0894318903310c1089601485770c6241720eec09b013220d2014c63100520c84798886f067a33dc71081dd21a222720eec8510232189439282bf181a0714443402989e20f0c2b281dd101608942c38631189a00a46274225a1d620da0eec62f189a296c1908119100a154c19e8225044215c40ee8bff0a1213942f0480ba1d6211a25cc80b0971207e2b388c4810701ac041481b8ace0e1c3cece31073d03a63ce88e301d224023cec0e501ce2762229c4a1065a17443ce84531dc9205e2c285a08f3b3c0c08e879c9027025c4be480f852e2036106801288c30b8c230480b88be1ba2093c267024d202608e85d11aa506ce19282e304d23d7483b829d212606d414b819d03651fc625990a31d211ede0cd87f083f704740fd46cf85be3a6a34dcd2d0bf9049e19581268c8b08346f5430b83a637aa14dc325040e24a432241b38d9e1a6a0aac2e304d206d41929093033a1a6c09a8139023636fc035815501be3d7414d85cb061606cc3db8dea900f1f9414e412785aa049a2b7c11d0add18d637586591ec117761918f1c8b2702e439144398aca41121f6c6e90dd634ac6c982fb876a16146b18f3d07da10e417d86348a7f17440ef42bd8a7e0af401788610962064405c86711c5215f42ee889c857b066c29f82bd03522274250802f1b66218215ec1a9005e14fc15e829513210af62c9802f096214fc25a82bd0646064420080b9225a2bc40358e29123515be03582d502b10af6250847f097a1bac32c86e91a5600bc6d982bd0ade3dd44be42bd857a2312401c8611f9620fa29fc53f0962064405c8efb1fbe00bc42f83b5035221a419687ca8fff09940d591688a7f066c29f47fb8f2e09443c04701862e1c023fcc1ad23491fd604d88c28fe73db44614701865a02e43ab45938352164a30fc5890ce1164e30f85930fe61c040cd886e8fe7164c30f819b11391c062c9861f005e066c78888608b27187c3808593033621da2c9cedb0172128423e85850b263ca2380c7f31db602e435d802f0e011fce0cd861e8fdb066441c47e38332211a3dec19910691c0638088688c33128439e86188c3f14fc3de861f0fc5) (q (ReplayFast.packedGroup 6 0x203489a420b884e082c12e43c58f6e19f43db847f097a1bac6968f89052a21821dac50520f1086e10d883286af0a5445542f386121d120c9c3bb032508f614a891c84370d5c424420b84ae35dc6ba85370619073621091488397083471c40f581ea086c0d291530325072626c84d50bcd071e2ab857282ab12543318c74828f07fc20e838681c71edc44c4095890211ec46b40199b66259a00bcdb312d9000e00c801700063f4c4d3849d012a0c8407188cf090206641788329135612f437486eb1a56196478185b5133e037c33740e3802e006400180951a4208f404789a3135602e41794095802e00640018965012a3f3446740958eba0062001c0031fa6000488e8719036a025423f849d033212f437486eb1a5619640718f0320e226ba071c7c91381025636f8719036a447446a88d111ba15948aa4003828e066438c81b5223a000c4db85970a69000e0a3819909023f4c000849d097a1bac69686590dd234ac38c8105036a3e5c88e8f030fba24c44e284591ec216d46a385630ac2025404980e30b7230140e581c90005051e88e8fd30002127475088dd08fe051c0da88d10e7a3c0a0a3d11d0107237422288be8033005c00c886b0f6e005c00c886b0336020c4d584a108fe36cc25e89650dd61bbc69087c70cb21ad44678d0308b2440c2da8f61134a157c2db80df012240e452589a106aa01bc4924083802e0064435819b043e233c0b0903712c9006600b84b50836006415e87b710e621dc437849d08fa1f2441b810b10e2165c2008585096e101c1da8ab70105006618f814710ee11fc2508019106e066481b84bd10b61ba437587c71a5611844454019863e226c0e680010aa600620a3c1c703360c7c1e287c7093a051c37586ef0dda196469686b50caa05540cb84610b6a3d848008d4701be02442af85b707ae082c81c8a4b08a626b41aa806f124d05560cd88dd08a623440aa88ac8663237419888be878b066c1e284bf0dd6118437486eb1a5619647ed896d1eea259a0e3c2ed1a42071a1ebc9b70ade24c21e2c295117d0b7e2b788ac841726c42b7892a839b0b7c0d340198216077c4384017839a005c00c820b06420d368528e45024612cc6048e910c0e1fc4341830f05161652194c62d1e6508f625986070dba0ca41eb8d431812429c1e2828b02fe0c3c8298e5f1dc5082e1058017039a006401782f10002127411e88e90902066425e86eb0cb234b42da8d47097a1bbc38886e91b26165c05e858907ea1c8c613871d0b4508f60e6802f069d08a60f1816a8417073400c802f1a42000423f802d0d9a277a016c49d0059023e36e808f098107360e680171c8a046c7e98001096618b48bc80b70b9e15f424e847f08aa12da0f8c5b304e5073600b8fd30032000424e875d039a06644608f1111d107360a484811f960d344bd41c784c61e42068c099012e25ca00bc0d10032005c0b0c3210966460c6eb862d22f20456259860720b2082c11e40d18032005c10f84b3096a034421b91830c5a45e405b85cf0afa04520a4cdb3118103460d480d0822b045442e8fcd107104562c984b501a2127423f873f0dd204547e5896f023a073208ac8c1038e237a06bce1701ae0aa200bc019002e05843e381150b2621ec23f873f0dd21bac69586591a5a07c42da90291a8e037c2db823b017a279481c876d029105866908114829311fc1a689d6802f006400b859302920b9c131855d045205847cb8aec845317ec66141f19e2623a200bc019022a0c8c44d8d8909321a9c00b80a31d1207940a482e71f2e098c8cf85fb18a6156a0f2c75303c72ba40c541158f6e21f439d8882802f38ac01183231b12126435390a71d1207047dd846b09ae005c21581148293006413187910b26078c2ae81e51dde05245f941e584523a9458541e38032098c3c885930b2e3bcc0f2855b03c613746d2861a83c717bc0f18dc51b860004030842483cb006477982631ee615746338cb303ca07c46448b2500ae370a2c9c19b0fd905866d2916103163b6c0b0455d915e1d2c48a43dd89d63bcc1ee455b909a223c49f45238ec64002269c6eb0d39117e2dc86ae87e70a5441a401988360062195c55b07e5071e19581c688ab1ba40e6c0bd08bd071e0ff849f017a38b4321868708aa20fa041c6fd0dd5006604185230e723f4c000849d063e12040cc8719036a3e5c0e6849d0332120425e86e90cfe165c00c81c6839b0bbc7a68d450322019c2c941c793fa257405e85890d6500660cc849d05de101c602819f0332120425e86eb1a5a19640b784591e5a3d842da8d470dfa157c2b08563061209b404a809301be038c2dc83b30aba42e400c851f039a134c4a381c70c711ce60cc823a8a47357c36f852304c606d445e88f5038a11fc7e98001093a02f42c4823f1e421a1a291cfd3069f00041a787390d7e212a082c2eb020a172c7a68d4520721b94291484b893a11fc25b471984c6357a36fc2eb1a963a8407e8f9110961b7a041c719010510e62af8a228107020c45b8438917311fc01648b788fe12840164439863e12d4423847f08720ff445b44398dd61bbc6968711070e21a469084391139020e44787b701063624048819b0fbd020e05e8083117922de068889b8fb60af216fc2df18323f3a447c19b0475020e0cd80828fb71264744834703091c6638c87b70902) (ReplayFast.packedGroup 6 0x9462c286188417128410841a38346082c463862d016e15f410d420b8346391408d8fd30966082c00041a383462434463823d8b0a086a0d1cfd30002015424e823d1fb20b9409584b70dd234ac12881df0b9e0b3416583031d3e3c4c12581a284a30844474423d9fa608f2105c49d096e1ba436981838306366a0d1c00301c7127c10888d680ab11fc02a40818ffa2322031c64f1e05015620d80e304ea068c001831f00c6226c00080550336020202ac2ed063e09a472482930d320152040c49f096e1ba43758d2b1a5a0e1c210406381c6066c0d180e30486094413a800305da128425a825300c6172c040820a80c7068c071824304a209d400180630479094e3de84b5016a15dc401840103ba4462128c0e31db602e40cd8e290f79090e0cd87e28347038c13a82eb00063f4c6af843f083608f407e8d4b1d42395c23181910e16068a11ec001047a00041c3872b0d7e0ff211ec49d0e7a083a10dc31b1c3d083e0cc87fc81c709d40718002839b1ec430041a3817e030423c41058322083470640e380820bac6af843f0082447402082eb213e01047e98001093a12d4071847f080202d425e8b690dd634b408281a3021a1fcc476410d8132204a082c743070e2642071c0411fa611fc0e681a3021a01040828fd30002038c375869d052a25fa0e6c04108fe3f4c000849d097a1bac69681cd01c734b432c804101c60c7c17584b520023cb42da8f611a8e157c13580df012216dc1508eab07be100c0b684f3017e38e20d1c001032717441968ee481c7357c175831f06120834123818b0252090c8b3816c813b0af4071809d1085043614a88c281f31c5c873853d0899010625a87ef04ea000c0c9826104ea000c0c980410b96068c086820701ea03e40d2410d892a0d9c086864908661e9453e419383260af4000849d078a042c02041938082042c020827500060c7c1768f510102069474882750006010425a82ed0102064c2e5820b863e3d440d28055032210f42368bd7027e02bc0308239224a0c2413641cd870e23320c9c5cb09620ae407c8025034a064c38a40818b961b9202ac31f04d23d9414f829d20ee203a020c275000603fc02a8041096a10043db82bd093e11fc0008577097a1ba469583c5043e293c61b87970842020478181cc8083127c02041cd8aca221a020c27500060104123820d040e0c1402a87b705da11fc25e86eb039a0644231906c839b09d40018207060a0c241eb40b385e60c3a040c7b706662272020c055096a020402a82bd00820b8c13a8003096a02cc20081cd01821bcc33b803704162c7c0e8820f074d082e25a8055008210042fb8c3c839b19ec0c540b380aa0af40208275000612d405980bf018210040e6820b0436074461e85fb075d086e25a82bd0f6e10040e680b9040e09447ee8ed30986253c10d420b841607441d7820f8bf6342a105cfdd060a0c2476982a2839b17dc68540b380820b8c02a82bd04ea000c25a8401039a02cc07a41cd8f4a062a020c055096a0104040c4051971010602a87b7057a09d400184b5010202fc0608401093e01043798505039a14446fc829b100607745bd41cda0c23f72020c0550f6e09d40018081093e12d420080c100821bec33b864708c231cc2db847f0aee12f43c986eb10c234b42b2860c8083015425a82750006020420080c1057a01040e68fdc83a336a473341cd9da63c52020c055057a09d40018081093e12d420080c10b92171423f84bd0dd2364c0e6804103a217d4685404188020c940208fdc83a31edc2bb8dff017215f412a8777161621420e6c207041e094c2bb87b11bfd020604081cd217a01da0e6c05504ea000c3238039006e0fec24f90e903a23a6a040c055057a09d400184b5039a1004059825b04ae109c1d4857d096a10043db83ab1da60dc404085131a461072059c207041a02cc5cf41cd80aa12d420081cd226e2e7a0e6c0550f6e0af425a82750006127c200847f000212f43748d2b039a068c13482931c92074619383c4839b171400287a5226a38fc1848305040e083c1058421225207343d883ab0f263b4c639405580aa31220d3ce49052503d689c818a80e3332415d8b2480ab09d4001805504d20b8c7b281a700c70b8c134831f1c920a4c14f9077053a376401187fb0315015620d82750006012c13082ed04ea000c18f80550bea018c89691611dd24484150406380aa17bc62385f504ea000c025831f01ea018c0c580b90182092c0d3807080c708d43d28bd71d660d8484880c100c2018c12f84550f7e1cc42c88551184231046198c45180a149c27f85a7055a074207ac275000603d476d80b9049601c63f5823c80ab09d4001804b063e01c4896916100aa062c21e80b9049600e401b83d5028a086a02ac67b00aa3b6c33b80b904960f5411e407184ea000c0258071031602e4060824b034e14ca136cd7f04bd01c6025831f04ea000c03885350f4a2f5c3e983610182018c1364361834e0ed2136c26d06c20eb2136c27500060c7c844830904da0e3c12f90c90c0101c618f85c90a6a1e940de90d7224e04fc6108c33187e2bcc5fb8061071601c4602453584ea000c07a8edb0172092c299c7ad047b08f410d44618cee438222ac54b0ca614cc12f42a3808a0a8a210c85f1e0621a220ec67110910f5e79683f2847b0d5c333823c84bb))) (q (q (ReplayFast.packedGroup 6 0xc1c0408311033220da188c3070102187c3de4307843e0bfc001808100aa15ac14a8835089e218c04087c910c212d424f84bf017a162429486e90bb6157c6c9832a85ff020443242b5893a1284453420f8c1234720c3cbe71dea061a034c11d093a01a20acc65b0caa056a086c467047102ee086820e80d3347417f86e90dda02ec34886d30caa0ad422084430ade056420480690c6d0c0e168835883032f9c77a818080bf0df4776805f0315063616c818c85ff127425c42f788c6061211ec85b047a21da179c047208d08c68c08230823f161c133811e80c7174403142e185c210fa142c31505090b8e2428f5885930c8c44d42c386461f6a15dc47f00510ae600189a883e3050402040db81b607c2151c0a5081d0a7e13a8002835f09840d7427183361e2a12ec2e10825084e2c285168423162446e41379f9241c2097c4f3025e004a051cce91b12028c09b420f8fea23b20e5cef51d4a05b20e0c5670cd105de18981ad05a245aa092c1250ead042674688ee8103020474884b303961a0c0018e45021205dc7e990a500aa12d4200902f016a0bc43169179187a2e343d38cd7019607045a18c73202a183a0e5c2810101071e12782471c1e414a0bdc17b0426414a0b3c8e11fb625c2084c08102ee12d430384b3181239140918167081a11c4178862d22f20a043d38109214e08e20bdc21307b1059e24a847707762072040c081030504163a384bc81eb292c715863a81071934066408182ee40bc04084b50802127402a847f05e215dc0418199097a307c61b86eb1d9e0f9a041c08102ee04141788167010604ac6a18fd908d6118c05c80f51c52231435d88be82cf04141088f030e6634b43d185fd118904164668efb120d03d60b5842d01e502060bb8167010103266d988cc81030324040848102ee125425a8d1d0dd618d469684e501224004238876281930664040c2f102ee020424a84b50546020c0958d431fb205ac079846b08da388c02982391fe215cc26f82631b8e3952041c8f5088a230a040c0810902127404185b71b15020e0418003213212d40bb82f105460a9c02a80c90316063c0b591511c4611ac2378053103a08e42f5808b0c4e16bc7fa8273061e13d419a81c68193020c0019099096a05dc17882a30102120416c81051e720c1c07a903901be03240cc90c481eb0c54240849500aa12d420182c318e6032407a8189010a0bdc1388bd5187605cc5c541058106098a07ac19108d6398c2f580df06ca05ec04880f48193120424e86591bc60a9c32b86611a561cb46a6820e810712d40bb82f105460204153843700aa03cc094812305b2069410681cb03220244235846f0106170c082829f04ba12d40bb82f1054603cc09482a7066a180c064854b03c20664295429f8592179a041c2f102ee020424082a7093a015473185eb01be0d7c0418f39062205ec32b86590cc234ac375872d097a0e1c1074083868a0cd404141c7896a42640c7818b08d6388c2f5823907a232e2064c4b52219020e18784e116dd02060bb84b50422020404182f1213221fc1518f030e6634b40e3819108d60a7c0c585b705b2398c0ae80c8853f11fc3ca41c7896a388c21c82388193125425a819108d610ac064836501eb08e40e38e38810305dc1538437096a0bc415180f3053e12d40bb82f1054603cc09181a5032211ac16c81cb04220a9c21b80f50192020423f85b70b1a1cca079c43d01e605a214fc129024640540d2819108d60a7a07ac4b502ee0bc41518211054e01540b5812305b2069410681cb032211ac0648fbb020a03d415c833507ed0ae68ab88bc819301542f58e2b07a631cc15c827917422ca40648c1e857330ec5a080c9174d0a8e003800502060d9c2628475080600d4740429fa29601ea082c12305b206942d681048423015447491571181047e168811e84171274108417782ee087c0bb875d041605dc3c28fd30002015414f82a301f612d415c82bb1e060b2e34d873285773bec4bf42b98f0a262c191895114da1fe2151c9751df6276214fc9971df6283a105c20b0546128423d8211057103ee6a1812b05d20a7c23180fb1ac2060215cc4a100aa12dc377871107ce205a105c17705461e14105800285473f4c1518001080e1274108805512f60bfc4ef42a382ee1e1424f82a2855b079424442a38422000a14fcd4302561d620d1c6e71e0505de0bb849d03073f4c0004177834605dc0c182a300060a7c46382f10c5a12046168ecf1bc50a8e0bb82818c5a0a0214fc1a31b650a6e6d988c683073f4c0bb84b30346000434e86e90da6060a12ac7a10d39060e0c7811b030505de7e9817683bf4544341811702d105de12a81df034609b424080551f9a34744c989750dd21bac18a8d2b0cb23c0c0bb897f01be04ac172816884db3f344cb42559fa6077c48688c7121209540d184bf0dd234ac78188ef02563f647bd829283bf068c23d826d0f360a6c0018fd3053e04ac7ec82930b9e077c000429f80aa0a7c7e68976853f128402a8fcb0a7e25ba14dc47b00aa327c8b8902712f509b6136800308f6068c3ec426d9fa6000423d849f034612ec3758d2d0dd234ac02a826d1fb204ac746829a85270b94149429b91d20b940ef85cf05271704166426d80aa3a34135c8e91e06237a12acf1111ad094e78982fb11a9068e23f81990345) (ReplayFast.packedGroup 6 0x1c600b807100020434092877f0101049603880010f6e01a412a88410e92225a086c06904aa04da04ec7b700d202543e3809c81af005c410808080d3061c086812501ae01a40f887b7002e114c0e68d89012209c4499412581ae01a40f880650f6e348414a897a821b01a40f887b7093205041918e891b121a9c0488e171442062a06bc187021a005c03487b7062e035c03e855f08ae128423f84bb0dda195424c87831d1236cc06f815b122d043600b80690f6e035c250847f09761bac696831700fa157c22b82e7062e11fc30885b700d20c8c0f88a6d0aa904168a682832285035e034814101ae041418b847f093a1cfc3758d2d0c26157c6d9801700ca01a43db84570e7e1bb432a89850ade248a06bc0690282035c082c16107c9035e034804d0f6e005c24e8d21039a11fc0328575132d01a60868069020a128406b847f1b661b8c42f410d80d2041406b80410f8e043443c847f032504363e3810501ae348425082bb097a1ba46958f030d56221a034c12500d2043400b817b039b0c8c335417b82f6061e0b0800082f7035c0bd81259a4204361738323024a043424b80d70576041425084bd0dd61ba46c98d2b00e2000400b8041096a0e04200837b1c2244b40c5846f05f6307c0c387b914b22142092c01704c21772086c0d700e20004173810d02f601a2086c01704c21e42082c06501ae0414690829510d1041603280d700820b7c44140d7802e007e35c8080802f000c00f82a3020a005c23f8003062e12fc3758d2d0c2216dc3748d2b003e013446b806511ba1edc25a8597066216146b18f750f8e00bc3b985cf11a237dc17381cd0806234c1ba805f19f900662db8650802f05840008003003e005c3c187b7044e126c69081050032007c3db800304ea050406b832301ee12646c380a9012228847e74017803e01943db8227093634840828016803f041400f809510e6058441b848100ca21dc2c28815057d02563e38080803f043424e81050006019425a8597003e21dc41b823b0b0a120418a8281102a12f443682e70dd619646968ecf0c22431466a85b701be40e4201401f821a127400184b504da0254178801f2132049424084bd0dd6196469681790122148a092c2f1010201942cb8105000612d42c2847f062e430461c88150abe100c46881b9098a0494097401f820a127400184b50f8a100400f8c1f0dd21bac6958d931d9e094a04ac10d04da01942cb849d020a000c04a82f1097a085437585851d9e309a136c49d020a000c03284b511ba09b424084bd0dd619640bc82b70122270484c87cd047104360828065096a165c08685851872100469082fe821b12740828065096a21dc817810d138a0abc20089c1080e1a22136c105000601944e280b711b908ee0828003106e02dc438422385a21d32082c23b020905867e982c8820b000c082804d062e088c0b087c7000209b414882a38cda3f82148c47f00ca1edc25f86eb0dde02f4696864d14ae18443d588fe84db0194136890c82c30134032878d02c22432111c1050f6e362404887de82c31edc25a849d097e02f42c486e91f8e1fdc6c980910abe0c1a06bc4990646362474486a701ad041603281610446211c08287c71f9a21a2082c49d044601940828161108e000c22788a3062e11fc25a90c1097a157c37586ef0cb234b476786b51ec216d4308809101be16dc81c8a4b112a0d540378d950521088e0828003062e426411180810f8e127423f84b5097a4304377855f0c9a117411c4223820a4264040832100061f1c12a849d062e11fc0b0827500ca24344ae82f11e7212f486086eb0abe18ec111804707c6118c6a189fd1f2e417a082c00302c20414001827500e2000412a8137093a0c5c23f82f1054612f437586591a5a18ec2da82f30c210a8e0328071000212743558906826f01940388001093a11fc5078137121902de05b9170820b0a8c0328071108e227415a810485470194240847d120d058623f81611b12024468e86f51e7d058615181610006019416fc071113a0ad435542a380060194151810d1146095416488a68547000c03280710002127412a86ab141d0a7e8a8818a85031edc001886f0e9220da10ac00304aa235a0fdc2390abe14a20dcc2a3010a45d20bdc49d04aa36cc43141619b42020208ac3051c7104366908080816f19642694071857a00bc0404065822a124c259808100aa019408a84b50c5a06a410f8dd7016e00042c9847f042a12740a484bd00d240dc33386eb0f6e11644ba86590abe05ec08640698102015414a885c80cb0454249808100ca3a4472284b304ea045431681a9043e41048bc918906821e942f986f31e5606e403840658966045411a81610f6e019431681a9208245e405b80010b9e15f4798878d097e1bac6968069070e230a034c4bf0dd21b4c24e82d3023a456403440659d2212640328e4482c304543168f31022a06a4140849f043e11fc25e86eb1a5a196431680b70966375c10a8001096a058433e82550c22184c6d988630b6e157c41a810d86ca3d84048810c82c30af4000849d04ea200c2b59074822b16c40b08003033611fc3db84b3044e0a7c3c6873f0dd21bb434886550c5a410414a811505be234208ac4b3044e18b482091790b9e375c0fd88c306420452183c2390b1215620b0c307000609d40b04307843e)) (q (ReplayFast.packedGroup 6 0xc2bb9085011206b4891882d05a227da044c003128a258c41289548103000c18b8983132a267403ec5bf090a01ba034c77f003d019607d801f89e2007c03286df05710196001801f00d240bc36186df13a2278c4f58065090a3c0c4bc87330636159c859406f95ea1842032c0031a420d4c4ee401f89e2000c00f902f13861b0c4e58069034626d202ac00300ca280a028c1ff077d007e18b86c3205e01a402a806f094a3c0c3998d2d1d1a014469080bd003d01be001806f222a2672037c0031a42023c50a919301721ada02ac003140601544fd406586a627da016c003005901568858e8c803f000c00f8a1880a3000c50c8b0d141900be0f9903c805b17844c1401f80060f2c4ca40178242000e00b8199003e000c016819b002d00b6016801700ca090c23f85850ce21ef4017801700ca090c6e782e70a120942016c0170336019442384a1117220da001c01f005a000a020c0610f5d00b600b819b00ca00b46908055008221742228882808300b46c480911a420584000820b0082014403781cd070e206c3908aeb109d01be40d885280a30c8c3538d2110c621240e680f710be088c21e404180ca21a440d8858805b11fc016804100aa21743ba887c80830584032849f000203fc441887d07da12da016c4b5080205840008323225a09d418b820b005a29b46398041092e1a941c0837b20da384481f846f03160c3c5eb82050582079c12f8f9310a1010644b877510c500b60b08323225a01941038dcf1e62098478e85fb035e03040e8835b075e214c04488908007007c00b819b02c211fc03280031a423624048802d069e08f2016c06510ee051c434400382c200040018317041600b4020886f10e21a9404883c880830584000849d002e010435280911e261cdc32686850e2218742c385a3017a1d3c42881ef019901065868896805b019443b86cd1139007e040877f003e000c0208051062e0204017800108fe01bc01688ad11ae23441788f0304ce0b4439980eb1a5a046c3088f890316063c0b4816b0b6e23542358463020644fc85d402d810211fc0178001005a0102037c003062e12d409582e51a8611b40378f1301c616140b583cf0a52078c3b188d480df0b940408a550612350c231846b1fb24544341812b00060c5c13a832108fe1ccc69686110c2616dc2af816902d6045c0f1842b008e08ca028c081005e082c00040418006019446e88bd05e201047cb88f5038a0b442cb8589192501060328081005e0004001820b121a0bc446e8317096a04ac6a1816b08da078c366858903f6241a00fc081005e00040328da10dba348400f80030082037c028806f00fa26ec4a88a0f023e27ca03ec081005e0004165807d002e3c0c30e89b080fb019436689c480df007c034c12b05ca350c23182291b0d01062418e568043062c0c780bf018211ac2318020802f005c06b8040809b1f4404a4017814a01f400b860b094211fc04e804d00d240dc25e845912e61bac377855f0cb234b435a85b51ec2351c06f80910b6e292c1aa835f02ce01bc48a40a5824a005a04ec01700fa1284026812501023f2c4ba819710b9005e23f807d09420134034801700ca05243e384bd0dd21bbc695864d04d60c841308e9f10721edc07987af01720f04457407d809a01a403288e9206e04944bd407185d20292026c04d016e035c03884a100fa120425d86e90dd634ac32c8fe1024a03240008831013903260328fdb084101f603884a1009a02dc06b806908fe0c5c25d86eb0dda196469686550c2216dc03e87c70002027420584951a66194406f810d02b622c41968ee50b9e0e5203ec04d016e01c423f8317094212ec3758d2d0c2216dc377864d0dd234ac03e80d700d20194781883b01921e8c3fe40c98f6e157c00b8069040e0c843e8830f01b603248a088ea8193157c00b86a90122034a038c04d016e035c0648481024a01c400081550579032606b806900ca211c47a82d3062e032423f80650f6e01a439f811d0dd61bb41078d2d0caa23fc308904b02ad035e04083210ef6005a05bc04d00d2035c05b8481062a0b9c08484a109761bac32c8d2d1fc205e4862809101be049403e8d4703ba157c2db8fcb01ea2182084c04d01ae02dc09280710211049600b81250f8d04261f78000816f035c02680b709420c5c084847f09761bac696810d0f6e0b9c30885b70dda195409b8f8105ae01ac0ad80df04fa40e403f8b00826f01a41ab410d80d20fca084c2e71b9e005a079c32104c207646e740b780d2019405b80c98f8e0a5446640b785ce01a40328017093a373c06440a582561b44079407180ca12743c68fcb10d1013600b847f00e2013425084bb0dd21bac6958659014a0c540868fe102f245c478180911112020403e855f0d510296034847f009a128425d86eb1a5a1ba4695807102123c0c3e38665053501c623f8017009a128425d86eb0cb201c418a8fe102f245c404880d700fa3f142af86a910c501c6034847f009a035c08984a109761bac6968071002e199418b807d0c22157c2db82e704f60a6c04ac20706421aa418780ab014a09bc0d2828f0025013604a804d016e127c0864095809a005c0408095024b0984190848b0e3501360348065121a013412a8095108d04363e38095090212ec37586591fc245c47e58862816f01943c680b71145) (ReplayFast.packedGroup 6 0xbdc0c7400d8002007c6908013001600b45eb84f10646005406a800d015a0bda00ac0151cad00b6043801380160c8c0098dcf040e018c05380a1016610f432f81a50081004e009800b0002007c19187a50d4e062c3aa818e802700b419180cf026a000400f912d001613c409f81910316118c5eb8d871d1241b406a8013224e01840a7824902a201a42c2827d02ce0b540358ad307d62c9a034c00b09e201a413e816705aa01ac59840699b0e002c00084f100d2041c6b18d6f0e6e15043888afd0b42050e2b3819a820f17440cc814302fa13ba034c00b000213c40de81810392042c08380c90ba201a413641518416000c0ec81d70b0a177c2a081c90f0d053e016813f031606442318e8901aa000400f800b17ae0c8c836801300c2046c23780cf026a44b4278830f04be09942be8d771aea09cc742810b1afa050c0a780eb2332174419681510e6a35bc0ec86950565054636d82d502c1053e08f81c102cd050e0cc81c103f504fe05f82470166069209ac00b0002007c7488e4500b602fc12387a5016604fa067c4f1016f0cdc00b402d8016000400f83230f22018c896802c80c706140f28463181100b63c882ed233e1e44167800b0002007c278821f0bf62f9c016820f0416087415a402d805a047c113816700d606b457f402d805a0a3c0d7811d00c6070c629402d8f0606640168d80804f055c1a981a2801713c4000801f001639140c580b9031e126c09a8d21029e0b7c0a184631b0e0214061805d0f02024424380df054e0c2c121811f055e02dc197815f0f121ccc39b8eb104260bd417e868d0c9a13dc29280cf019a0544013827e86234454090430b8016062c0a78e4509e20b7c05c845082870a8c10581430569053e005818b031e118c6c38085090e00f419181a50166091c78e41358016062c0c784631b0e0214243803d0646384404381a5040e02ca043c4f1031e0c8c0c584631c22361c8a880ac8017000400f832302722e5c09c800b0322118c6c381350cbe1e3c2bb8086820f311c5ad815119cd021e09a81390f1e13c4005819108c6361c32f82bd0646000400f81390016064423784631b0e3a2401e838d010e0c3c10281350f1e13c4000801f0052197419287e08017000400f813502721e3c01484f10016395c32f870b05ce0af42bb80439056010c57b814d15c1010e0a781511765002e17383230672002c0c2846902720d6c05c8001003e04d43c784f1043e0c4c365843501b2041c70b804306161b843dc84dc86170c8c0058313020e13c409a81390f1e02e40c284690d96087c06c8001003e10d4188835b00520c9c34582d7047a0ae435d8226820f06142348139026a041c1854327805201ac0ba8dbd15de200416b823c864b054466d431389e204d409c878f062215dc15e8d08862304e409a878f09e210020f2c17f030a36e438941d79ade082a006c191001a063a00ac0a1002a3a2206cc16703461aec0ab40b3864602cc0c8818f01b2003418784691d1102ce191846308de36bc74440ad815a005c05080a709c6000400f80290646197c604846308de12cc7448401062207941898337064a081c06081d7016610f2192c59705be32fa189cdcf0b2e0b7c66a41e589c60b3c0a88dcf0b2e0b7c0f28b3e862302b42008313059e373c1884313815a100400b84fd183d0c462cb82df18710c1e2af8d3085ff15940a440a98152043217dc3a507fd0bce1d1803b06dd000e001882e85df000c34f42df8006464a165c0030ea10b2600186728053000c01442c180061d9a15fc0030b050af6001908482eb000c0ba42bb8006444a15bc0030f850ad60018866855f000c4b542a3800621d214dc0030fad0a5600189b48523000c479428f80062742141c00313ed0a0600189f084fb000c501427b80062832138c003114109b600189fa84d7000c4e1425580062862129c003140d0946001890e8487000c4bc423d8006277211dc003110108ce00189e2844f000c4f5422380061d6a10ac0031149083e001888c8417000c4544209800621120ffc003112507ee001898283e3000c4c741e7800626520eec0030f5107660018856839b000c4af41af800624f20d1c003125d066e00189208333000c4a241978006232a0c9c0031225061e00188fc8307000c482417b8006239a0bcc0031215059e001896282c3000c4ad415b800622ea0abc00312a90556001894c8293000c4df41478006236a09bc003138d04960018a148243000c4e5411f8006267208ac0031411043600189d48213000c4dc41038006261a07ecbd9178207a45de40fb99b207a464640f789521eea071c54d01c618ac80d85f3126d03d607a88ab013622d207ac0970132246a071c62b1dc2175408c40d78412130202ac00300aa26d2069c003117607e44aa40c98006260c2e88998816f000c4cc896b21a62672054c00311fa113c50240a58d820e6c83540958006025204ec00313d63a3450c409592f23a344ca4013893202a400981150309023e1e98ed481132cec6788d0680cb060c00fc06505de03f400f86b9210501967d3806480fb12b41e34069890a086a032c065003e000c35c878512f23bec4ee406580ca0c8c817806914da0bc436187910102022424c8d891d12024406f807d011e159c7b5408f800627ec74685670f3901f60018317128a256c03e89628113)))) (q (q (q (ReplayFast.packedGroup 6 0x18e02880b7002a002c031407789d212cc7488101049e0a842f4862880c7005c31680630ace418c00b862d00460c6c04387290cf201dc13e8291012e086417c8f68810f0c6c3098d4d090a05e203bcfd30002128c8aa819304aa05bc2469001012e359c03484070e421ca4350864d0cf20fa406681f5042d018e10582090ace008c8008f77041d01867508d4b1452007c15e857708ca118c2fa85e90002112c4144051802e09843168051032a002c0cb81931c52161425385670636031c39785a105f2386a028c141002a02dc00b806b00a2458403f8175066a018c0308fdf1db612c4123824b05620f542f7839c80c710f401b814480c3050403f8385002e19ec09c8e7300ee00ec03083d50bde17d41d2808d188d018612582450c421ee2028c141066a287c3df824b1b5a062c76d83968083175c119403f806a09840cd803f03b2148401c403f806a005c01f862d02cd00fe130819b0ace02dc00a803f035e008c030403f84c2066c2b380610ace3f7c0e6801f02b6400404b872b00e2190473081608073002c0ad4023863e09a40d3829c802b02dc1308039002e0cd453680151dba050c7528ef51de606ac2b382bd032e090c7c081e7050a16fc34980ed03ee2f7200ac01704c200e47c183351dea3a9400a803f1f063a9477a8ef30046066c15a882702ca06ec12287b8807f29b47528ef31f0606ac01f882700c6056a01fcf8314da3a9477a8be70046092c0dd82450a021ee481b8165041100e60ba8051063e098475581ab0016010401f803902b61f3c0cd403f8046416c01f8ea920e602bc26a84d71d2208343228591213900e601183df08061fa40c882470496093c0439069052e0c3c1dc8039051a292c3d880a701422dd456681eb1709028612580a103ee07bc5b940a18046021c01c80a11595029e1258023010e00e44138247061e0a3414b824f02ea032c05380a10b3a2cc2053cadf166e2d4c0b9841902f1028601180870072092c2a081ed104e008c125824f010e00e42ce8b16810f091c35181a480830af406980b5080201045c48cd31dce3ba406384d51a1a2e9473881ed1935014618f9003045605fc1308f8d000a14542af802303563d8c02880b9063e0cf40ba8087032e123418e8195056a34c42c28329023d021e0318e290c5a064a031c0970e02085a030d155033101463138013061a097c3cb81e0806b005c14d81a3066e0cd438f82af0016051c0b78051006a3f4c12e8137052a01842db84a30c5a048416f832d1e0617446b7872f063a123439985450a86151c17f8561021241ec13585b90af61b541db81a10602099440340618c5a30ac090403d891a01ba01ac337066a1c7c157800b057200f401a8147062a0144246862d024205a4030826b05b2018c16f8307037101860a3848d062a16fc7e9812b026e01bc14a403580a2051c0d1806100ea00ec01a81090a8e0c5481e814900d2157c7e140699a5e4002030cfd3026e059408d812b052a0b4413380eb0652048201ec3370016014438f82af066a018401b803d069a1a0c16f85970e1215fa030c00b028e0ae418a833700a21c7c1578335069a018c030811701aa0a7a031c2df079e0522030d0991fa6051c09082df00c234b403187370e2216842af81b9055a08e2031cfd3026e3c0c14a812b02d6078c291406185be04847e981370e661c3c78185a1052a157c0958229047101460a381a30546065403581750572039416b8043975a2bbc016d16122d9009e248902c8027135489e400da0fe0a42005c00b035213c40098323001612c40c786ff030a11a40bf800d1fa60b0c014838118123b6c7ef827d04aa0cfc1138027172e059c035822d1f2e43e4090401380160b0c76d84b118123f4c2788013046a0af42bb90a70d0601dc020401580860cdc5e48c1702962c82009c015001613c41618edb005a138c0098fd300520af42bb8401186e2f4c0a58b3c802b002c27882c31db600b42718013068e0af42bb8040801b002c2588c091fa60c8c5cb800b1fa60b0c01484f1001a005405b82bd0aee010c1a3804188022cf461b80cb171100b605f81491df60aba00ac32300160b0c76d800d1c22119400a4027883e022c1444015a33e1e440058fd3058600a4258818f07023f7c2788323057a15dc17685fb14da0e442f181af03320cfc0b0400d801612c40c782c309e21bfc00684010d2d0036006800b1db602e41618fdf09e2098414a8ccb0291004e01b80351cad003611a861700163b6c05c82c31fbe13c402a8789038a009a005c4f10002007c0058013001a00545eb9065096600b4151820b0006014415a402d8082004c000801f001600545eb90650936046c2788061005a0a52030c041001a002c00084f10b163c440fd87830db6090c085806080bb02f40d1404189e2004c000801f001600545eb906509660034188811e802b0034009800b0002007c278818b031e39142318d871c26078c02e8069008209f408e8014808313c4000801f0026003472280690016010403140698546082c78882b480c70a5478881fa80830104000811d031e126c00684f10ba21e0c78187350c7a354c030810b1e22090a030cf1103cd0106000811d031e126c722801309e20484016c5d10f063c0c15c8735021618f46a9826a802b0b240b3806b15cd00360058001003e0c8c00687a5014e) (ReplayFast.packedGroup 6 0x434c0048d25021a025c1cf81548027004c31385e6813b037c7828506810b065400a407388ca2462032c4a9098d018e05088e280bb0284480809713150156113825501da064a01ac035041208ec0768270806b0bbc051817a802b061c01a818700aa23ec00a88ff00c620f478d80471e061ccc6968e8d00b9018e0c3805500c623ea00ac18700aa23ec00a883d00c7252c02e4055830e3f7c0238fd3107a015402ec4cd11f101560c3833f006b00844704015830e00545f788f6802b12ac01a88f900aa1c9c34785d9008e3ec47d288e1064216fc00a8177116501562b286c51f622382023c281058a0a04023800b11d606544428cf9001623ac4f68565013215dc05a83ff1711011e023800b11d5011e1408021099a273422789ee8083005c31683210ef6019402381a302ce01040d7815b062a0154165832f02de3f4c00081991e061ccc180820302ce068c2c381991e061cdc31f86850e6634b419781dd00ba08fc36b8f690426073c27b85490e0a351c2dd86ae80ab011c0b381a3065e3f4c00084a5054e017416f87891ed2084c78984f70e6e18fc36b83f506ee0752023c0650082005c1908fd301b201541728e9f104242946a18fd9001202e48a8868305be04bc00780470386371c11f84d50cfe06fc38690971c0d011e7ec868322a204bc042800f025605ac236846308d60b340238e070bd2045a023c50f008e1dbc200853a80ab036402080170642018c094807300ea1dfc7cb80dd066e0b7c2cb876b00aa0c3c3f280d70442381a02ac0d9025201d4031877f0082019403980dd0b2e0b7c00b833700123e5c09c8fd3064202740c581230ebe04dc7c58054813b036c16f85970ed601d4039800122a20a2c13985ad09b2139c0df8e070abe045c0c790150ae218048a585410b3e1c343878d2b1a5a434c04e411780ea118c0c48169022e10ac1af8db71d1611ca06ec32106721a04753816308d6062c70980dd046104a6190877b00c6005c094827d052a162c05e832f0f12204419b8597042607b437c41299f2e018c09c832105a204a40e282f105be0482031c0d90082005c190834d1c8a3a4425980631fa609841038dcf0bf6074434083e118a504e600b862d00820a3c7e980010642089c2e8851d0253002479c40d981b20b94410812b1fb21a0c85d816a81b33f4c000832105e20ca479c8dcf080600247cb859705be335464e81ed0592161c6b690d28083010417581291e8e062a020c4c904ba357c00480bd1fa6000403281751abe002406c90d30992076c05681930592123418e859705be2e7434191511c2634c40e98b790abe05cc0208bc281b3357c00480bd00ca106c26487370d0a06d46af82df001208fc06c811902b503663998d2d0e6e1a1431f81b50992357c09c8fd308360c8400482bb002e0bac2f482df048207f483485e70a3e08fc16485810b2e00048008d4701b2066410981ed19b903662b1819f05be071406c86d7042605542cd907b0e0a117c0b041398836132409b82df00ca106c00482bb09920bac11f82c902720a446a385b71f7e084a09ccfd30002019426482eb04ea05042e881c5039e056c6a3859719ce1b5c10982dd0e0e3a3a09bc0bd001104d618f86ce8243165c6494119852207140a3409b8142026c0f8410b8016008a084c00b02f5010e16b806b0085041e184914481ab035401440fd9b5236aa07dc569103d03be364811281ab044c2bc40d38ace090a067c5670aca246a063d0ad02b5026e04d8097030502de35884ca8167113c10480a7867e0a42051c0e70465028604c809b0045024e1488195041d023601c819503b1021e78185871ad901de1af83ac80c7365c392862880c30f5407e814d01f631a2028c5850b122702020c31f079900fe2328dfa806b18ac364402f81ca06540ac85b48047065c2568015106a008c7808631118e132c4a5833f08ca23247f788c2802b3f4c46481971e36008c00a87fd0e6634b474684cd118d008e4608197004318c43b44015802a065c71080b9023215f43bc841b099a192c46488c1118e231418b85bf10163d5200ac1971c163eac7b7400d801a092c710400d84c2382c318902d0922072c1ee82fb06b9002601a803f002a002c13080b7002e0cd40068051056a02840cb848d048607ec16882671e9e079c12181fb04ce0c5c7e980010042047c30384e91d2200240e3402180de03ac2db811b0041005601a8261007e003402882b5056e005c19a80b7002a008c750819702de0c742468fd305c200040fd802f0ac61584316811f20c60cb4046806f1eea084c0f380930b6e16e43998543053a1b5413281a1060100be17081fb002e01dc8aa811e8047005c0f8802300c207e40cb400d80a202dc00a826100c605d418d800d0476159c81b817b205e007c02080010e521c442d282bf01de028c2bb823d010e00bc612400d80a2018c05b8015035a2fd4168800b014e159c050800c814f40dc1044087857a15dc5fd406380c6029c00580170ace021c1479155015f18b411340878ace0c6c00b8087018e025c148862d0fce064a043c56706360e7c33a86790e1e1ca42d28ddb0c26353404381870b6e39ac148835f0862037c7b540a78016018c02880a704121f5411d40ad8c5a005a053c0b701433f64095901904de06947fe816a811b1234781806f0e6616dc32c879f0541)) (q (ReplayFast.packedGroup 6 0x8240ad8f9702320b5409040bd814e01e40ad8f970232320a053c0a7046a02ae004804a814f005c31680790522064c05391570045029e03c8291065a05ec18b82350012099c0208207041201bc169878304a212c420584a71e7a112439980d90d1a34b40828f89030501e603c815b1dee05ec05382090082350c011846308da06b463086150215029e0ad80791dee05ec16b82e7195901e688f8009046a098c02080171fbe094419b819321a61cdc34281930b0e0cbc0ad820900d608d42cb80bd04261d3c0f68ba31b4a2cc2022c1230045005603780b3032a04bc00a80e502a6125408e80011a6610ac07680452286100c00a807880df01bc05580db014e06540bc40db832a05ea053c195014d02ae01a820f04e208ec17182d103b101be055820900de09c2055c0ab016700f40bd40ab816605e41368233050e195c69580170c5a3dd4160408782ea01be227823a803b01a400e8cf680d301bc1078003056a007400582091ef23914034406f80060ad40438ef701ee000c15a806f0e6e1c442b38816810f4454004406f800608ec17382b500523c4c00481d9035a31847c082710b7e31847798ea51dba317c59181f7198d000e061820b042a000c0258009017a0372001c2150186082c0058209091a00a411d8317003a161400182e700de0c1c026406f8416161400b823b094600a415185971e260cbc05e8eb10ee61e2410987330e6e157c0e185411a5a18fc16382cd1d1a039c13785e9033a09c481c810f036e40ea001c0c3042a082c11d83170016082424682230052083c0018f7500de1ccc39a85b70b7a16fc2dd8d2d0d2a09c4800856101560a8c07f830321ee021c0e7863321c502ae69690010abe125419082610fa2004c6ac80db01560ce4378842e81ff162c05e91990d8e039a06ec00b0412389415a90d30b0e1ccc39b8d2d0d0a351c11f85b70265007600080dd0c62037400582090c5a082c2c2801d1ace0ad200ec0dd003a18b4105811b01fe08ec19082350012373c78e82cf04b2083a00ec2a3003a038688a82b4803b0a8c2c480bd0016082411184a300520c742468d310abe1584061820b21a63f44197852d0f12084c399873704020ecc29286591a5a18fc6a380e30b6e0ddc099823b1d1a007413880e11e1208e2099c1b3041e07140ec40dd81ba00a43b0801681bb00a406e8133004f009c00b41338c623bb420180f70c5a161467e8597046a002465a40f780d2030e0568bef005101a6105802909223ea406180f700d2082c1e180c280d3082c005884720021ca433c864d1c4202e44348097019a085c03481f510b103de10584ad181233dc2af856710d2373c3e882050025030e10580290016211c18e848d095a3024710849110ee03dc84c8539214e030c88a8d31011621a42af83210d7903de07b820b095a302467b8e6d1c4103de10584ad0052426424880f7004a11dc38a800b108e0c742468c091c4214e485380c30d06022c10d8d3110d2157c19087c1217d042e0c18efb021504be16982d7033104a6254909a803f007c000405b8186016c67b41239e22064a08bc03d02110456789826a821b166438190e2820712a426784cb0736430a080c48f0b8d03d628682f281db004440440e387ea116c1f840319c82102c1a14013840e1052006c00d1ce6004c01883ad018e0fe421440318c620e0c30182f105da002c2668112802718c430282f105ce0bb4080400d81c639cc01880ed02063e9c3188d5d0be6365c739812b0ed224dc2768fd30a5e0cec00980f5001a033a081c5f3006218c40058769099a0352076c0ed05e20b9c17685f90203002c0898823091e1892076c0311ce618c42ff829901da0cec7b980b51c420d042bb8ecb01ea13ac06740f58cd203c607a8b8e81db18c449b40b7895202da036c58504210056036801481cf1b5c00a40d189a23642031c0d100c5022604483b1002903761ba8014815f1df411787ff061d00f607680dd015e06540ba803d065e039a01ec321007903b6057819502ea0a3c19680e7815a089a057c19502ea050405782b9015a089c0ba90eb047a161c0b88f3d017a3da42ed8f0d0e66157c04883b30cb208e401a85b4815f06540ba82350012037419080171ae21ccc79e80ae81bb06540ba9037048500be011819b048600bc15a40d99b5203f411282a50275035e07280e712e9031e1d78c6b0029028e7d68014807b002478e40398072031c0cc803d035e05d4046804103360c64051403d80720c5401e40c780160b3c0d580d7035e09dc13c80d9011a031a06cc041214a3f640cd86d902cd035e0ba813504d20234078810114aa06947ec40a3833200f40d78175011a02166af80479d2a002201ec03904f20b4c0ec862d1fa6059c01e8000802b002c00a80a3008e035c0518631010a009c0144085808e002c04240d7832a07fa023c0d7008d02762f282690c060d4479a8e7a808f011c31880a30016133404e836281af008402340a985ce17942b68602808f028c0ff800b002a05d400b82bf01ca02a42da90370cae040c3168d2b022a011c1a4800907de434c12940479eea011a051c0d71c16028c7d5902c81af005c051c631001600547e980a3008e035c1298d4d0e4234ac781862d0229035e0208102814704cc318804102060b94005801504a618b408a8d4d0ace1c843948d2b0cf2) (ReplayFast.packedGroup 6 0x31a00cc0190035002630186051e2e00e400440258ace02f2002c03f10320094205802f005a11dc06b836d100a0014041403f9b960da4024836b09aa4044063403b802e00de01b8034807339fc0b64037804e0ffa015c0cb16c9001e0158007006900ae17881311fad001e178802b000d00ce00b8602805700dc8664007825a001c03d83a507360bc40b48033053200ec0158039199d00ae015807a807700ec67685031a0900ee27d84f919dd00e664b8cff0a4a07b45f6810d009d00ce03d839b074a00e467f80870736001c17881410056333c2268ceb007600cc16d85e91a0100ee3da8bec80730e6c638402b814a03e2003c02f000e00e402c8eac800f00ec003851b008a019a003c02f0076001c01583a118e500ae3d982f1005600fc1d08ccc807f00bc01d8007800e42ec0c6402b81ea1ecc01d814119fe02445e8815d010a2fb401f83a11d5a023c37b8057170e34040158c9681231ecc01d82f101be37d41d08cfa801f0f6c04686ac800f001c007807a810700b40418007013d02062058080805700ac15582da811b142c0d885fe8007036400140878206000a042c5d30005020e080800281033a4c001407d8252000a02dc05b00050036006800280f31d940014077816e000a039c073000501c6077800280cb0194001406f8ee2000a034c4cd00050086010800280cf0344001403f807e000a02ac07d0005014e2578002809b0934001404b9e16000a023ccf70005011688380028087388400140418d92000a01ecd5d000500e671e8002806b382c001402f8952000a016c48f0005008e2568002803f133c001401b8996000a00cc4910005005e3188002802b31040a58b4680230654011400b800611bc2348fa080130eb40514003802200540618015002201a4005800904ea000c037840b0052125410784b104163dd43998d2d002e0ad420b800300de102c01484950412351c00c834a802f00540088003041e3dd40058d690411004600f8041008e005c31682f1001601140168041001209d419c8305006a019c1c48039023e12346a68087005e1cac2be82df0c82004412d801b017e11d402a4039806a019c714800b008a00b4020800904ea07ec1968f750b0a084c39987370a823f4c696863f0002025407180e706e601da01ac00b008a00b402080091fa6000401a80391c5203240fd80811ac60cb48aa87370f96157c32683b3047202440664039805a010408f8d4d005e020c39440359fa600041788339060a002c0228041001202e40c8818b0936046c01a811f1ace15f412d82de806b00d46b581fa806b02e418a816f04ce03ac2e88f031dd61ccc0e182371a5a095c6a682ae805b010415e857702e2026c05a804716f9002601a80ab007200540708015007200a40348035005a348400180c31db6024c105804b017202343a08008807301040428035802a08ec020824301a6002c0228e251a9a025c0018fd305720024390872909b60a3c0008d2b0e2207f478185a1044e15f42c7906e805b05d400a823b0082090c81b8108802b005401a81750016029c01c80ad0166011400090ad050e43ac2db86571b2605d40a080a71756044c0018823031e062c5f2846b01720474016827d0b0a45040734039802e18b4004803502ea002c0598045002a000414386571a561a44869800304fa04740938166802b005401ac1950016011200ac175006a12c400181a90282002c02280a700de102c01c803d04fa42b487585b7024a450400a403d88163dd47898d63052a00242e790ad21d6081c22384230b6e00b48a080fc807305d40058117008a1ccc32c8286806b000c0d4800b008a00f40ca9037023e07ec3178286805f024404b8d89008900b61418003a23e000a00fd0a500070b9c01a800b00f2007c1f7802f0082000c44f8001022e029c14386571a5600b400490d30086059a016c035001600bc1f780410006227c08b80a705ce00e40168166807300bc01a83ef0002007c005807921d60104001889f022e0a1c32b8d2b091a029c21d855f00720b9c2528feb014e068c016c06b05ae2c6c0168bc680730c840058079040e098402680af05ae055a017c039003e014c0058175005d014e005903700f100e600b801f006a01c46a1862305be310a00fc03507de00e409582e900e23f646a1816b017211b4029801f0552011402082df063a12341e784511a621d8c0f8408788a2047a01cc03507de002c0228195003900d60058079006a06547ef801d008200e477b82e104c500e601a800b00f206547ef801d1fb20b94020812b214a005c00081df046a0a4c08380090b9e074406d81cb18c2030401c81f31add00d6005807902ea00d40208087206e079a043d037089e090a01ac00b00f2447c17380ed027a397401a8087001601e488f80ed027a0b9c72e80e5006b05d401a90eb206e16d413d81e70cae03cc69580dc81db05d488f800b058200d403c801d000203b48759037087616d413d81e70abe195c0268d2b21a609aa076c00b00f203960ba844f022d037608a825481b732b42f884248183047c0b381ad044d004600880050182459421e40a7814e011206bc4d501ae003c6d540d989521c5c1c885d281af135c1b283bc804703ec01140bd81ae008a053c0e50079011600b862d014e051c0228193017a029c0a38587002e0cdc03c82910082))) (q (q (ReplayFast.packedGroup 4 0x3e5dc801117c1000601180170076003c02980090002003400c4001801e15e400080091b4a010a000c01d002e181400785790042146401180170676007401d8079001e0004029802109aa439c03080568043005c00e87690b51007601d800f003a15e41d28034803b008c00b803b001a003c00480530033044421a90f4801f008c00b800900a900060118017001200042f280330bfe0234007802900f200f405480310b561732007c023002e00042f28033011a014c004800f007a01fc2a78531009a044c208400f8002005c2f28033001e003400c807300fa0dfc2084019802e00042f28033073201da007c44d00ca0e640074007813201ac06288ad0d7600e2000c023003a005c02980090086009c0348021067a000406a80710642215401f806312960172002c037000a011402480c6800b017c00b8373000e00bc01b801907fe001201bc5fb006d015600c8028802b0054570401d80120072024c2f100fd001e003807e807b0c7c176809c801300d401e8009008a01d4024832100aa098a024c0171e65011601383fe80130bc400b804500923f4c004404585e20112024c2f10092009e00b802680af02d42bb80cf01e1013e1c98e04809300d41ff82fb008b05b4006816a807f15dc5c78011004a2d8a01cc8bd0132255a002c089000a) (ReplayFast.packedGroup 3 0xde400c8c63003e006c79883a508ca15dc0508ea5004a000c5c88b7703d22dc200cc00d000e0056011800900020bb400b8053000a01e4014837900d6044c7988577004a0052003c0230012005c029800105da0034089800500f200a41738043008e002c8328da50116001c074837900d6159400a8ef90aee42ac20a40078046002400080431b4a429c00281a9002e014c176800d022601e401480190056165c5da8b63000e014200cc59715c62b6c0ca806c801b008c0008005002e01bc0068e410f3217b41c9804a801b008c205801700de00b400082ed000a014c004800d0ca202042f6804e8003008c00b80410001)) (q (ReplayFast.packedGroup 2 0x14c00082cf000a0b9c17680790052000c021804700d23024005807117ae1e9433d820500b602c400a80130022018c02e82e30175000e0118009002e014c00082ed001a044c00280790052001c0018f310aee003a008c57716c600445b340038046001c004801700a60004176800d000a01e401482e701d2) (ReplayFast.packedGroup 0 0x118009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25749 : (runProg 6 (evenMask 217) (s25749,get4 s25749 0) p25749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h96 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25749 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4556,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1056 29),Z5697,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7411 u24 24) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4986,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1329,(R Z6460 u24 24),Z1329,Z1329⟩,⟨(R u45 Z2333 45),(R (R Z7570 u24 24) u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3538⟩,⟨⟨Z499,Z5158,Z499,Z499⟩,⟨(R (R u29 Z1483 29) u61 61),Z6795,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2528 49),(R (R Z7779 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3774⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5448,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1815,(R Z6984 u40 40),Z1815,Z1815⟩,(R u56 Z2791 56),Z4156⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4656,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z5984 u24 24),Z1125,Z1125⟩,⟨Z2170,(R (R (R Z7437 u44 44) u80 80) u108 108),Z2170,Z2170⟩,(R Z3237 u61 61)⟩,⟨⟨Z281,Z5037,Z281,Z281⟩,⟨Z1357,Z6560,Z1357,Z1357⟩,⟨(R u45 Z2385 45),Z7618,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3591⟩,⟨⟨(R Z537 u15 15),(R Z5322 u84 84),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z6824 u24 24),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,(R u49 Z2576 49),Z3873⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5511,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1857,(R Z7120 u40 40),Z1857,Z1857⟩,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4914,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),(R (R Z6208 u44 44) u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2212 u44 44),(R (R (R Z7469 u44 44) u80 80) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3337⟩,⟨⟨(R u79 Z343 79),Z5089,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R (R Z6648 u44 44) u108 108),Z1400,Z1400⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z7671 u24 24) u44 44) u108 108),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3679⟩,⟨⟨Z565,(R Z5353 u84 84),Z565,Z565⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),(R Z6860 u40 40),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,Z2628,Z4050⟩,⟨⟨Z934,Z5558,Z934,Z934⟩,⟨Z1943,(R (R Z7220 u44 44) u108 108),Z1943,Z1943⟩,(R Z2970 u60 60),Z4347⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4957,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1229 96),Z6360,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7505 u24 24) u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3458⟩,⟨⟨Z465,Z5117,Z465,Z465⟩,⟨Z1442,Z6759,Z1442,Z1442⟩,⟨(R u113 Z2512 113),Z7718,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩,⟨⟨Z599,(R Z5407 u84 84),Z599,Z599⟩,⟨Z1750,Z6897,Z1750,Z1750⟩,(R u62 (R u56 Z2736 56) 62),Z4104⟩,⟨⟨(R Z986 u84 84),Z5632,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1974,(R Z7286 u64 64),Z1974,Z1974⟩,(R u124 Z3033 124),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z5782,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2096 45),(R Z7419 u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z227 65),Z4995,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1336,(R Z6476 u24 24),Z1336,Z1336⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7577 u24 24) u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3543⟩,⟨⟨Z503,Z5172,Z503,Z503⟩,⟨(R u93 Z1493 93),(R Z6805 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7798 u40 40) u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3799⟩,⟨⟨(R u79 Z768 79),Z5472,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1822,(R Z7011 u40 40),Z1822,Z1822⟩,(R u56 (R u39 Z2797 39) 56),Z4167⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4676,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1137,Z6008,Z1137,Z1137⟩,⟨Z2182,(R Z7441 u80 80),Z2182,Z2182⟩,(R Z3263 u95 95)⟩,⟨⟨Z291,Z5050,Z291,Z291⟩,⟨Z1362,Z6584,Z1362,Z1362⟩,⟨(R u109 Z2409 109),Z7628,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩,⟨⟨(R u79 Z543 79),(R Z5330 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1534 93),(R Z6831 u40 40),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2590 49),Z3877⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1866 u108 108),(R Z7166 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2921 113),(R Z4293 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4937 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1178,(R (R Z6304 u24 24) u80 80),Z1178,Z1178⟩,⟨(R Z2237 u108 108),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3375⟩,⟨⟨(R u8 Z358 8),Z5096,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R Z1408 u95 95),(R Z6688 u64 64),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7677 u24 24) u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3688⟩,⟨⟨Z573,(R Z5373 u84 84),Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6865 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2652 u60 60),Z4064⟩,⟨⟨Z944,Z5576,Z944,Z944⟩,⟨(R Z1948 u40 40),(R Z7233 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u124 Z2987 124),Z4352⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4965,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u93 Z1281 93),Z6392,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),(R (R Z7515 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3495⟩,⟨⟨Z475,Z5126,Z475,Z475⟩,⟨(R u124 Z1449 124),(R Z6779 u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2516 113),(R Z7729 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5425,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1759,(R (R Z6938 u40 40) u80 80),Z1759,Z1759⟩,(R u56 Z2750 56),(R Z4128 u84 84)⟩,⟨⟨Z993,Z5642,Z993,Z993⟩,⟨(R u39 Z1993 39),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z3079 124),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z5802,Z1091,Z1091⟩,⟨(R u109 Z2121 109),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z247,Z5014,Z247,Z247⟩,⟨Z1345,Z6516,Z1345,Z1345⟩,⟨(R u109 Z2357 109),Z7583,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3572⟩,⟨⟨Z507,Z5182,Z507,Z507⟩,⟨Z1500,(R (R Z6811 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u113 Z2553 113),(R (R Z7816 u40 40) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3829⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),Z5480,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7022,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R (R Z2834 u103 103) u120 120),Z4172⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1145,Z6036,Z1145,Z1145⟩,⟨(R Z2186 u108 108),(R (R (R Z7446 u44 44) u80 80) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨(R Z295 u72 72),(R Z5076 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1382,(R (R (R Z6601 u40 40) u44 44) u108 108),Z1382,Z1382⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7640 u24 24),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3642⟩,⟨⟨Z547,(R Z5339 u84 84),Z547,Z547⟩,⟨(R u96 Z1643 96),Z6835,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨Z907,Z5525,Z907,Z907⟩,⟨(R Z1870 u108 108),(R (R (R Z7195 u44 44) u80 80) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2934 113),(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4943 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R (R Z6321 u44 44) u80 80) u108 108),Z1186,Z1186⟩,⟨(R u45 Z2297 45),(R (R Z7488 u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3427⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),Z5103,(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1415,Z6727,Z1415,Z1415⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7706 u40 40),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3712⟩,⟨⟨Z582,(R Z5383 u84 84),Z582,Z582⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6869,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2681,Z4086⟩,⟨⟨Z958,Z5593,Z958,Z958⟩,⟨Z1962,(R (R Z7258 u44 44) u108 108),Z1962,Z1962⟩,Z3018,Z4388⟩⟩,⟨⟨⟨Z165,Z4972,Z165,Z165⟩,⟨(R u93 Z1293 93),Z6408,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3512⟩,⟨⟨Z488,Z5132,Z488,Z488⟩,⟨(R u124 (R u96 Z1458 96) 124),(R (R Z6785 u40 40) u80 80),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u113 Z2520 113),(R (R (R Z7741 u40 40) u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3762⟩,⟨⟨Z671,Z5433,Z671,Z671⟩,⟨Z1763,Z6954,Z1763,Z1763⟩,(R (R Z2781 u120 120) u126 126),Z4136⟩,⟨⟨Z1003,Z5667,Z1003,Z1003⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z7398 u80 80),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,(R u124 Z3085 124),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1119 u24 24),Z5846,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2156,(R (R Z7430 u24 24) u80 80),Z2156,Z2156⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u8 Z262 8),Z5023,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1353,(R (R Z6541 u44 44) u108 108),Z1353,Z1353⟩,⟨(R u109 Z2364 109),(R Z7606 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3581⟩,⟨⟨Z511,(R Z5317 u84 84),Z511,Z511⟩,⟨(R u29 Z1508 29),(R Z6817 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),(R Z7845 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩,⟨⟨(R u8 Z792 8),Z5494,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1850,(R (R (R Z7075 u44 44) u80 80) u108 108),Z1850,Z1850⟩,(R (R Z2838 u103 103) u120 120),(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4908,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,Z6136,Z1161,Z1161⟩,⟨Z2203,(R (R Z7464 u40 40) u80 80),Z2203,Z2203⟩,Z3327⟩,⟨⟨Z300,(R Z5082 u84 84),Z300,Z300⟩,⟨Z1386,(R (R Z6632 u44 44) u108 108),Z1386,Z1386⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R (R (R Z7660 u24 24) u40 40) u44 44) u108 108),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3672⟩,⟨⟨(R u79 Z555 79),(R Z5345 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z6849 u44 44) u108 108),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,(R u113 Z2614 113),Z3885⟩,⟨⟨(R Z930 u84 84),Z5546,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z7201 u64 64) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u62 Z2952 62),Z4336⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4951 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u95 95),(R Z6336 u80 80),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u45 Z2302 45),Z7495,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3452⟩,⟨⟨(R u65 Z446 65),Z5109,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z6747 u64 64),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u113 Z2508 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3721⟩,⟨⟨(R Z590 u44 44),(R Z5397 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1735,(R Z6877 u64 64),Z1735,Z1735⟩,(R u113 Z2719 113),Z4099⟩,⟨⟨Z980,Z5618,Z980,Z980⟩,⟨Z1966,(R (R Z7272 u44 44) u108 108),Z1966,Z1966⟩,(R u124 Z3029 124),Z4403⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4979,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1322,Z6436,Z1322,Z1322⟩,⟨Z2329,(R Z7556 u64 64),Z2329,Z2329⟩,Z3531⟩,⟨⟨Z495,Z5150,Z495,Z495⟩,⟨(R u29 Z1474 29),(R Z6789 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2524 49),(R Z7762 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3767⟩,⟨⟨Z695,Z5438,Z695,Z695⟩,⟨Z1789,Z6967,Z1789,Z1789⟩,(R Z2785 u126 126),Z4144⟩,⟨⟨(R Z1010 u24 24),Z5687,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2067,(R Z7405 u80 80),Z2067,Z2067⟩,(R u124 Z3093 124),Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4571,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z5701,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7412 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u1 Z195 1),Z4990,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R (R Z6464 u24 24) u40 40),Z1330,Z1330⟩,⟨(R u45 Z2334 45),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3539⟩,⟨⟨Z500,Z5159,Z500,Z500⟩,⟨(R u93 Z1485 93),(R (R Z6799 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3793⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5449,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z6985 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2792 56),Z4162⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,Z5996,Z1133,Z1133⟩,⟨Z2171,(R Z7438 u80 80),Z2171,Z2171⟩,Z3245⟩,⟨⟨Z282,Z5041,Z282,Z282⟩,⟨Z1358,(R (R Z6573 u44 44) u108 108),Z1358,Z1358⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7622 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3596⟩,⟨⟨(R u79 Z539 79),(R Z5326 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z6826 u24 24),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u49 Z2578 49),Z3874⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5512,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1860,Z7124,Z1860,Z1860⟩,(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4915,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1173 u24 24),Z6224,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2214 u44 44),(R (R (R Z7470 u44 44) u80 80) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3339⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5090,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1402,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1402,Z1402⟩,⟨Z2469,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z2469,Z2469⟩,Z3680⟩,⟨⟨Z566,(R Z5357 u84 84),Z566,Z566⟩,⟨Z1659,(R (R Z6862 u40 40) u64 64),Z1659,Z1659⟩,(R u56 Z2635 56),Z4052⟩,⟨⟨Z936,Z5567,Z936,Z936⟩,⟨(R Z1945 u40 40),Z7223,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u124 Z2975 124),Z4349⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4959,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z6376 u44 44) u108 108),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2313 109),(R Z7506 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨Z466,Z5118,Z466,Z466⟩,⟨(R u124 Z1443 124),Z6760,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2513 113),(R Z7722 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3738⟩,⟨⟨Z605,(R Z5411 u84 84),Z605,Z605⟩,⟨Z1751,(R Z6902 u80 80),Z1751,Z1751⟩,(R u62 (R u56 Z2745 56) 62),Z4119⟩,⟨⟨Z988,Z5633,Z988,Z988⟩,⟨Z1975,(R Z7289 u64 64),Z1975,Z1975⟩,(R u124 Z3034 124),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z5796,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),(R Z7420 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z232 65),Z4996,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R Z6480 u24 24),Z1341,Z1341⟩,⟨(R u45 Z2338 45),(R Z7580 u40 40),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3563⟩,⟨⟨Z504,Z5173,Z504,Z504⟩,⟨(R u93 Z1495 93),(R Z6806 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7802 u40 40) u44 44) u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩,⟨⟨(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),Z5474,(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z771 u77 77) 79) u80 80) u95 95)⟩,⟨Z1828,(R Z7013 u40 40),Z1828,Z1828⟩,(R u39 Z2807 39),Z4168⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z6012,Z1140,Z1140⟩,⟨(R Z2183 u108 108),(R Z7442 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z292,(R Z5073 u84 84),Z292,Z292⟩,⟨Z1368,Z6596,Z1368,Z1368⟩,⟨(R u109 Z2411 109),(R (R Z7635 u24 24) u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3633⟩,⟨⟨(R u79 Z544 79),(R Z5333 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1564 29),(R (R Z6832 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z883,Z5520,Z883,Z883⟩,⟨Z1867,(R (R Z7190 u24 24) u80 80),Z1867,Z1867⟩,(R u113 Z2927 113),(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4938 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1180,(R Z6308 u80 80),Z1180,Z1180⟩,⟨(R Z2238 u108 108),(R (R Z7478 u64 64) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3393⟩,⟨⟨(R u8 Z364 8),Z5097,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R Z1409 u95 95),Z6720,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7681 u24 24) u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3707⟩,⟨⟨Z576,(R Z5375 u84 84),Z576,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6866 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 Z2662 124),Z4068⟩,⟨⟨Z945,Z5580,Z945,Z945⟩,⟨Z1949,(R Z7240 u40 40),Z1949,Z1949⟩,(R u124 Z2988 124),Z4366⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4966,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1286 93),(R Z6400 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),Z7516,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩,⟨⟨Z476,Z5128,Z476,Z476⟩,⟨(R u96 Z1451 96),(R Z6780 u80 80),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2517 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5426,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1760,(R (R (R Z6939 u44 44) u80 80) u108 108),Z1760,Z1760⟩,(R u62 Z2754 62),Z4130⟩,⟨⟨Z997,Z5646,Z997,Z997⟩,⟨(R u39 Z1996 39),Z7349,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3080 124),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4603,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z5806,Z1095,Z1095⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u8 Z249 8),Z5016,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1347,Z6520,Z1347,Z1347⟩,⟨(R u109 Z2359 109),Z7584,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3574⟩,⟨⟨Z508,Z5186,Z508,Z508⟩,⟨(R u29 Z1505 29),Z6812,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),Z5488,(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨Z1845,(R Z7030 u64 64),Z1845,Z1845⟩,(R Z2835 u120 120),Z4186⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4905 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R Z6056 u24 24),Z1146,Z1146⟩,⟨Z2187,(R (R (R Z7454 u44 44) u80 80) u108 108),Z2187,Z2187⟩,Z3318⟩,⟨⟨(R Z296 u72 72),(R Z5078 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1383,(R (R (R Z6604 u40 40) u44 44) u108 108),Z1383,Z1383⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7642 u24 24) u64 64),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3647⟩,⟨⟨Z548,(R Z5340 u84 84),Z548,Z548⟩,⟨(R u96 Z1645 96),(R Z6838 u64 64),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨Z926,Z5526,Z926,Z926⟩,⟨Z1871,(R Z7197 u80 80),Z1871,Z1871⟩,(R u113 Z2939 113),(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4945 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R (R (R Z6324 u44 44) u80 80) u108 108),Z1190,Z1190⟩,⟨(R u45 Z2298 45),(R Z7489 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3433⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z5105,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨Z1416,Z6737,Z1416,Z1416⟩,⟨(R u49 Z2505 49),(R Z7707 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨Z586,(R Z5384 u84 84),Z586,Z586⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2708 113),Z4087⟩,⟨⟨Z959,Z5610,Z959,Z959⟩,⟨Z1963,(R Z7267 u40 40),Z1963,Z1963⟩,(R Z3020 u60 60),Z4395⟩⟩,⟨⟨⟨Z176,Z4973,Z176,Z176⟩,⟨Z1304,Z6416,Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R (R (R Z7539 u40 40) u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3521⟩,⟨⟨Z489,Z5133,Z489,Z489⟩,⟨(R u29 Z1468 29),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2521 113),(R Z7743 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3763⟩,⟨⟨Z682,Z5434,Z682,Z682⟩,⟨Z1765,Z6960,Z1765,Z1765⟩,(R (R Z2782 u120 120) u126 126),Z4138⟩,⟨⟨Z1004,Z5673,Z1004,Z1004⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z7399 u24 24) u80 80),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u124 Z3087 124),Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1121 u24 24),Z5856,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2157 u44 44),(R (R Z7431 u24 24) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u8 Z263 8),Z5024,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1354,(R (R Z6544 u44 44) u108 108),Z1354,Z1354⟩,⟨Z2382,(R Z7607 u40 40),Z2382,Z2382⟩,Z3582⟩,⟨⟨Z512,(R Z5318 u84 84),Z512,Z512⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6818 u24 24),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2558 113),(R Z7847 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩,⟨⟨(R u8 Z795 8),Z5498,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1851,(R Z7078 u80 80),Z1851,Z1851⟩,(R Z2839 u103 103),(R Z4263 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4909,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z6144 u44 44) u108 108),Z1167,Z1167⟩,⟨Z2209,(R (R Z7465 u40 40) u80 80),Z2209,Z2209⟩,Z3331⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R Z5083 u84 84),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨Z1388,(R (R Z6636 u44 44) u108 108),Z1388,Z1388⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7661 u24 24) u40 40),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3674⟩,⟨⟨(R u79 Z556 79),(R Z5346 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R Z1654 u95 95) 96),(R (R (R Z6856 u40 40) u44 44) u108 108),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,(R u113 Z2615 113),Z3886⟩,⟨⟨(R Z931 u84 84),Z5552,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1906 109),(R Z7203 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u62 Z2953 62),Z4342⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4952,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u95 95),(R (R Z6348 u64 64) u80 80),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u45 Z2303 45),Z7496,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩,⟨⟨(R u65 Z452 65),Z5110,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1437 u60 60),(R Z6749 u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2509 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩,⟨⟨(R Z591 u44 44),(R Z5398 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1736,Z6879,Z1736,Z1736⟩,(R u113 Z2720 113),Z4101⟩,⟨⟨(R Z983 u84 84),Z5619,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1971,(R (R (R Z7277 u44 44) u64 64) u108 108),Z1971,Z1971⟩,(R u124 Z3030 124),Z4404⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4981,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1323,(R Z6448 u64 64),Z1323,Z1323⟩,⟨(R u45 Z2330 45),Z7558,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3533⟩,⟨⟨Z496,Z5151,Z496,Z496⟩,⟨(R u29 Z1475 29),(R (R Z6792 u64 64) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7769 u40 40) u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3769⟩,⟨⟨Z696,Z5442,Z696,Z696⟩,⟨(R Z1812 u103 103),(R (R Z6974 u24 24) u40 40),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2786 u120 120) u126 126),Z4151⟩,⟨⟨(R Z1015 u24 24),Z5688,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7406 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3096 124),Z4495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,Z5769,Z1065,Z1065⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z7416 u44 44) u80 80) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u65 Z221 65),Z4992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,(R (R (R Z6468 u24 24) u44 44) u108 108),Z1333,Z1333⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7572 u24 24),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3540⟩,⟨⟨Z501,Z5160,Z501,Z501⟩,⟨(R u93 Z1486 93),Z6800,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2531 49),Z7784,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3794⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5453,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1818,Z6986,Z1818,Z1818⟩,(R u56 (R u39 Z2795 39) 56),Z4163⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1134,(R (R Z6001 u44 44) u108 108),Z1134,Z1134⟩,⟨Z2179,(R Z7439 u80 80),Z2179,Z2179⟩,(R Z3260 u95 95)⟩,⟨⟨Z283,Z5042,Z283,Z283⟩,⟨Z1359,(R (R Z6576 u44 44) u108 108),Z1359,Z1359⟩,⟨(R u45 Z2394 45),Z7624,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3613⟩,⟨⟨Z541,(R Z5327 u84 84),Z541,Z541⟩,⟨(R u93 Z1531 93),(R (R Z6828 u24 24) u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2579 49),Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5514,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,(R Z7147 u40 40),Z1863,Z1863⟩,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4916,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1175,(R (R Z6265 u44 44) u108 108),Z1175,Z1175⟩,⟨Z2235,(R (R (R Z7471 u44 44) u80 80) u108 108),Z2235,Z2235⟩,Z3341⟩,⟨⟨(R u8 Z354 8),Z5093,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1406,Z6656,Z1406,Z1406⟩,⟨Z2475,(R Z7673 u24 24),Z2475,Z2475⟩,Z3682⟩,⟨⟨Z568,(R Z5358 u84 84),Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6863 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 Z2641 56),(R Z4058 u84 84)⟩,⟨⟨Z941,Z5571,Z941,Z941⟩,⟨(R Z1946 u40 40),Z7224,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u124 Z2976 124),Z4350⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4960,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z6384,Z1254,Z1254⟩,⟨(R u109 Z2314 109),(R Z7507 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨Z471,Z5121,Z471,Z471⟩,⟨(R u96 Z1445 96),Z6761,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2514 113),(R Z7726 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3739⟩,⟨⟨(R Z612 u80 80),Z5418,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1755,(R (R Z6910 u44 44) u108 108),Z1755,Z1755⟩,(R u62 (R u56 Z2748 56) 62),Z4120⟩,⟨⟨Z991,Z5637,Z991,Z991⟩,⟨Z1976,(R (R Z7295 u24 24) u80 80),Z1976,Z1976⟩,(R u124 Z3035 124),Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4599,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z5797,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),(R (R Z7422 u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z233 65),Z4997,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,Z6500,Z1342,Z1342⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7581 u44 44) u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3564⟩,⟨⟨Z505,Z5177,Z505,Z505⟩,⟨(R u93 Z1497 93),Z6807,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),(R Z7803 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3826⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5475,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1834,(R (R Z7015 u40 40) u64 64),Z1834,Z1834⟩,Z2828,Z4170⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1142,Z6016,Z1142,Z1142⟩,⟨(R Z2184 u108 108),(R (R Z7443 u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨Z293,(R Z5074 u84 84),Z293,Z293⟩,⟨Z1369,(R Z6597 u64 64),Z1369,Z1369⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R (R Z7636 u24 24) u44 44) u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3635⟩,⟨⟨(R u79 Z545 79),(R Z5334 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1566 29),Z6833,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2602 113),Z3879⟩,⟨⟨Z894,Z5522,Z894,Z894⟩,⟨(R Z1868 u108 108),(R Z7191 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2928 113),(R Z4295 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4939 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z6317 u40 40) u80 80),Z1181,Z1181⟩,⟨(R Z2239 u108 108),(R (R Z7482 u64 64) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3395⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z5101,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨(R Z1411 u95 95),Z6725,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R Z2485 u80 80),(R Z7697 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3708⟩,⟨⟨Z577,(R Z5377 u84 84),Z577,Z577⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6867 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2668 124),Z4070⟩,⟨⟨Z953,Z5588,Z953,Z953⟩,⟨(R Z1950 u40 40),(R (R Z7241 u44 44) u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z2997 u126 126),Z4367⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4967,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1287 93),(R Z6401 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),Z7517,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩,⟨⟨Z478,Z5129,Z478,Z478⟩,⟨(R u124 (R u96 Z1452 96) 124),(R (R Z6781 u24 24) u80 80),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u113 Z2518 113),Z7735,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3760⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5430,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1761,(R Z6942 u80 80),Z1761,Z1761⟩,Z2770,Z4132⟩,⟨⟨Z998,Z5663,Z998,Z998⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z7363 u44 44) u108 108),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u124 Z3082 124),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4604,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5810,Z1114,Z1114⟩,⟨Z2133,(R (R Z7428 u24 24) u80 80),Z2133,Z2133⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u8 Z258 8),Z5020,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1348,Z6524,Z1348,Z1348⟩,⟨(R u109 Z2360 109),(R Z7587 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3575⟩,⟨⟨Z509,(R Z5314 u84 84),Z509,Z509⟩,⟨(R u29 Z1506 29),Z6813,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3848⟩,⟨⟨(R u8 Z788 8),Z5489,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1847,(R Z7033 u64 64),Z1847,Z1847⟩,(R (R Z2836 u103 103) u120 120),Z4187⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4906,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,Z6068,Z1148,Z1148⟩,⟨(R Z2188 u108 108),(R (R (R (R Z7461 u40 40) u44 44) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3325⟩,⟨⟨(R Z297 u72 72),(R Z5079 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1384,(R Z6612 u40 40),Z1384,Z1384⟩,⟨Z2435,(R (R Z7652 u24 24) u40 40),Z2435,Z2435⟩,Z3656⟩,⟨⟨(R u79 Z550 79),(R Z5342 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1647 96),(R (R Z6841 u44 44) u108 108),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2612 113),Z3883⟩,⟨⟨Z927,Z5527,Z927,Z927⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7198 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2942,Z4314⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4946 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R Z6328 u80 80),Z1193,Z1193⟩,⟨(R u45 Z2299 45),Z7490,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩,⟨⟨(R u65 Z434 65),Z5106,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,Z6743,Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R Z7708 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩,⟨⟨(R Z587 u44 44),(R Z5385 u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1712,(R Z6873 u64 64),Z1712,Z1712⟩,(R u113 Z2713 113),Z4088⟩,⟨⟨Z960,Z5612,Z960,Z960⟩,⟨Z1964,(R Z7269 u40 40),Z1964,Z1964⟩,(R u124 Z3026 124),Z4396⟩⟩,⟨⟨⟨Z182,Z4974,Z182,Z182⟩,⟨Z1307,(R (R Z6424 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u109 Z2325 109),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3528⟩,⟨⟨Z491,Z5137,Z491,Z491⟩,⟨(R u29 Z1470 29),(R Z6787 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2522,(R (R Z7748 u44 44) u108 108),Z2522,Z2522⟩,Z3764⟩,⟨⟨Z692,Z5436,Z692,Z692⟩,⟨(R u39 Z1770 39),Z6965,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2783 u120 120),Z4140⟩,⟨⟨Z1005,Z5674,Z1005,Z1005⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7400 u80 80),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u124 Z3089 124),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,(R (R Z5926 u44 44) u108 108),Z1122,Z1122⟩,⟨(R Z2158 u44 44),(R (R (R Z7433 u24 24) u64 64) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z267,Z5028,Z267,Z267⟩,⟨Z1355,Z6552,Z1355,Z1355⟩,⟨(R u45 Z2383 45),(R Z7608 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3585⟩,⟨⟨Z522,(R Z5320 u84 84),Z522,Z522⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6821 u24 24) u40 40),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2574,Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5502,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1854,Z7103,Z1854,Z1854⟩,(R u56 Z2841 56),(R Z4264 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4911,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),Z6180,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2210 u44 44),(R (R (R Z7467 u40 40) u64 64) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3333⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z5087 u84 84),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1389,(R (R Z6640 u44 44) u108 108),Z1389,Z1389⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7662 u24 24) u40 40),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3675⟩,⟨⟨(R u79 Z557 79),(R Z5347 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z6858 u40 40),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,(R u113 Z2616 113),Z3938⟩,⟨⟨(R Z932 u84 84),Z5553,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1920 u103 103),(R (R Z7208 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u62 Z2964 62),Z4343⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4953,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u95 95),Z6352,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u45 Z2305 45),(R Z7500 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3455⟩,⟨⟨(R Z455 u77 77),Z5114,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R Z6757 u44 44) u108 108),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u113 Z2510 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3733⟩,⟨⟨Z593,(R Z5402 u84 84),Z593,Z593⟩,⟨Z1737,(R Z6880 u64 64),Z1737,Z1737⟩,Z2731,Z4102⟩,⟨⟨(R Z984 u84 84),Z5620,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1972,Z7280,Z1972,Z1972⟩,(R u124 Z3031 124),Z4417⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4982,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1327,(R Z6452 u24 24),Z1327,Z1327⟩,⟨(R u45 Z2331 45),(R Z7560 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3534⟩,⟨⟨Z497,Z5152,Z497,Z497⟩,⟨(R u29 Z1477 29),Z6793,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2526 49),(R Z7772 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3771⟩,⟨⟨Z715,Z5445,Z715,Z715⟩,⟨(R Z1813 u103 103),(R Z6977 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2787,Z4152⟩,⟨⟨Z1042,Z5692,Z1042,Z1042⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7408 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u124 (R Z3099 u108 108) 124),Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z5774,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R Z7417 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z226 65),Z4993,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R Z6472 u24 24),Z1335,Z1335⟩,⟨(R u45 Z2336 45),(R Z7573 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3542⟩,⟨⟨Z502,Z5164,Z502,Z502⟩,⟨(R u93 Z1488 93),Z6801,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z7797 u40 40) u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3797⟩,⟨⟨(R Z722 u77 77),Z5468,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1821,(R (R Z7002 u44 44) u108 108),Z1821,Z1821⟩,(R u56 Z2796 56),Z4164⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1135,(R (R Z6004 u44 44) u108 108),Z1135,Z1135⟩,⟨Z2180,(R Z7440 u80 80),Z2180,Z2180⟩,(R Z3261 u95 95)⟩,⟨⟨Z290,Z5046,Z290,Z290⟩,⟨Z1360,Z6580,Z1360,Z1360⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7626 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3620⟩,⟨⟨Z542,(R Z5328 u84 84),Z542,Z542⟩,⟨(R u93 Z1532 93),Z6830,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2589 49),Z3876⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5515,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1865 u108 108),(R Z7149 u40 40),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2895 49),(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4920,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,(R (R Z6268 u44 44) u108 108),Z1177,Z1177⟩,⟨(R Z2236 u108 108),(R (R (R Z7472 u44 44) u80 80) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3357⟩,⟨⟨(R u8 Z355 8),Z5095,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1407 u95 95),Z6676,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R Z2482 u108 108),(R Z7675 u24 24),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3684⟩,⟨⟨Z570,(R Z5362 u84 84),Z570,Z570⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6864 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 Z2647 56),Z4062⟩,⟨⟨Z942,Z5572,Z942,Z942⟩,⟨(R Z1947 u40 40),(R Z7227 u24 24),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u124 Z2986 124),Z4351⟩⟩,⟨⟨⟨Z141,Z4961,Z141,Z141⟩,⟨(R u29 Z1255 29),Z6388,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2315 109),(R (R Z7511 u24 24) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3493⟩,⟨⟨Z472,Z5122,Z472,Z472⟩,⟨(R u124 (R u96 Z1446 96) 124),Z6766,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u113 Z2515 113),Z7728,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5419,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1756,Z6912,Z1756,Z1756⟩,(R u62 (R u56 Z2749 56) 62),(R Z4126 u84 84)⟩,⟨⟨Z992,Z5638,Z992,Z992⟩,⟨(R u39 Z1989 39),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3051,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4600,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z5801,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),(R (R Z7423 u24 24) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z244 u77 77),Z5001,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1344,(R (R Z6508 u44 44) u108 108),Z1344,Z1344⟩,⟨(R u109 Z2356 109),Z7582,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3566⟩,⟨⟨Z506,Z5178,Z506,Z506⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u95 95),(R Z6810 u40 40),(R (R u93 (R Z1499 u77 77) 93) u95 95),(R (R u93 (R Z1499 u77 77) 93) u95 95)⟩,⟨(R u113 Z2552 113),(R (R Z7814 u40 40) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3827⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),Z5476,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z7017 u44 44) u108 108),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z2831,Z4171⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1143,(R Z6028 u64 64),Z1143,Z1143⟩,⟨(R Z2185 u108 108),(R (R Z7445 u40 40) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u96 Z3300 96)⟩,⟨⟨(R Z294 u72 72),(R Z5075 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1381,(R Z6600 u64 64),Z1381,Z1381⟩,⟨(R u109 Z2420 109),(R Z7637 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3639⟩,⟨⟨Z546,(R Z5335 u84 84),Z546,Z546⟩,⟨(R u29 Z1568 29),Z6834,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2603 113),Z3880⟩,⟨⟨Z906,Z5523,Z906,Z906⟩,⟨(R Z1869 u108 108),(R (R Z7194 u40 40) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2933 113),(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4940 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1184,(R (R Z6320 u40 40) u80 80),Z1184,Z1184⟩,⟨(R Z2240 u108 108),(R (R Z7485 u64 64) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3399⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z5102,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1413,Z6726,Z1413,Z1413⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7698 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3710⟩,⟨⟨Z579,(R Z5381 u84 84),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2677 u84 84) u120 120),Z4084⟩,⟨⟨Z954,Z5592,Z954,Z954⟩,⟨Z1954,Z7243,Z1954,Z1954⟩,Z2999,Z4368⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4970,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1292 93),(R Z6404 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),(R Z7521 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩,⟨⟨Z486,Z5131,Z486,Z486⟩,⟨(R u124 Z1455 124),(R Z6782 u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2519 113),Z7738,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3761⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5431,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1762,(R (R Z6945 u64 64) u80 80),Z1762,Z1762⟩,Z2779,Z4135⟩,⟨⟨Z999,Z5665,Z999,Z999⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R (R Z7382 u44 44) u64 64) u108 108),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u124 Z3083 124),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1118 u24 24),Z5838,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2136,(R (R Z7429 u24 24) u80 80),Z2136,Z2136⟩,Z3211⟩,⟨⟨(R u8 Z261 8),Z5022,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1350,Z6536,Z1350,Z1350⟩,⟨(R u109 Z2362 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3577⟩,⟨⟨Z510,(R Z5315 u84 84),Z510,Z510⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6814,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2556 113),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3852⟩,⟨⟨Z790,Z5493,Z790,Z790⟩,⟨Z1848,(R (R Z7070 u24 24) u80 80),Z1848,Z1848⟩,(R (R Z2837 u103 103) u120 120),Z4188⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4907,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,(R (R Z6076 u44 44) u108 108),Z1160,Z1160⟩,⟨Z2189,(R (R Z7463 u40 40) u80 80),Z2189,Z2189⟩,Z3326⟩,⟨⟨(R Z299 u72 72),(R Z5081 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1385,(R Z6613 u40 40),Z1385,Z1385⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z7653 u24 24) u44 44) u108 108),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3671⟩,⟨⟨(R u79 Z551 79),(R Z5343 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1650 96),Z6842,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2613 113),Z3884⟩,⟨⟨Z928,Z5531,Z928,Z928⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7199 u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2946,Z4318⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4947 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u95 95),(R Z6332 u80 80),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u45 Z2301 45),(R (R Z7494 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3451⟩,⟨⟨(R u65 Z440 65),Z5108,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,Z6744,Z1427,Z1427⟩,⟨(R u113 Z2507 113),(R (R Z7711 u40 40) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩,⟨⟨(R Z588 u44 44),(R Z5389 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1723,Z6875,Z1723,Z1723⟩,(R u113 Z2714 113),Z4094⟩,⟨⟨Z979,Z5616,Z979,Z979⟩,⟨Z1965,(R (R Z7271 u40 40) u64 64),Z1965,Z1965⟩,(R u124 Z3028 124),Z4401⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4978,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1321,Z6432,Z1321,Z1321⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7552,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3530⟩,⟨⟨Z492,Z5148,Z492,Z492⟩,⟨(R u29 Z1473 29),(R Z6788 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3765⟩,⟨⟨Z694,Z5437,Z694,Z694⟩,⟨(R u39 Z1783 39),Z6966,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R (R Z2784 u120 120) u126 126),Z4143⟩,⟨⟨Z1009,Z5675,Z1009,Z1009⟩,⟨(R u39 Z2003 39),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3091 124),Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4655,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5972 u80 80),Z1124,Z1124⟩,⟨(R Z2159 u44 44),(R (R Z7436 u40 40) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z272,Z5036,Z272,Z272⟩,⟨Z1356,Z6556,Z1356,Z1356⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3589⟩,⟨⟨(R Z535 u15 15),(R Z5321 u84 84),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z6823 u24 24),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,Z2575,Z3868⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5509,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R (R Z7110 u24 24) u40 40),Z1856,Z1856⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z4268 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4912,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1171 u24 24),Z6192,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2211 u44 44),(R (R (R Z7468 u44 44) u80 80) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3335⟩,⟨⟨(R u79 Z340 79),Z5088,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,(R (R Z6644 u44 44) u108 108),Z1396,Z1396⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z7663 u24 24) u40 40),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3677⟩,⟨⟨Z562,(R Z5351 u84 84),Z562,Z562⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z6859 u40 40),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,(R u113 Z2617 113),Z3970⟩,⟨⟨(R Z933 u84 84),Z5554,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1924,Z7212,Z1924,Z1924⟩,(R u62 Z2965 62),Z4344⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4954,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1200 u95 95),(R Z6356 u24 24),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 Z2306 45),(R Z7501 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩,⟨⟨Z459,Z5115,Z459,Z459⟩,⟨(R u96 Z1440 96),Z6758,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2511 113),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩,⟨⟨Z594,(R Z5403 u84 84),Z594,Z594⟩,⟨Z1749,Z6896,Z1749,Z1749⟩,Z2734,Z4103⟩,⟨⟨(R Z985 u84 84),Z5624,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1973,Z7284,Z1973,Z1973⟩,(R u124 Z3032 124),Z4424⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4985,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1328,(R Z6456 u24 24),Z1328,Z1328⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7567 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3536⟩,⟨⟨Z498,Z5156,Z498,Z498⟩,⟨(R u29 Z1480 29),(R Z6794 u24 24),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2527 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3773⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5447,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z6981 u24 24) u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 (R u39 Z2790 39) 56),Z4155⟩,⟨⟨(R u29 Z1044 29),Z5693,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z7410 u64 64) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 (R Z3101 u108 108) 124),Z4511⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25749 ok25749)
