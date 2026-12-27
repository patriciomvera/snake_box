import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s40112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 972885281047347212) (lf 57349)) (node (lf 88255274414894044227608610) (lf 954868685058244672) (lf 9076870049835984470086) (lf 88255274414894044227608610)) (node (lf 2056363) (lf 7896017203845363302440) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1135019264605536332) (lf 6376054863) (lf 6376054863))) (node (node (lf 40133852209157) (lf 3473755) (lf 1153011674492731412) (lf 40133852209157)) (node (lf 128105521160357) (lf 7526956208386795044880) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276964839618) (lf 864785691287486508) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638257863) (lf 1130534358286712852) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745239183) (lf 954852740864573456) (lf 7231952429390097743908) (lf 11745239183)) (node (lf 7583686697) (lf 9298023783451228373008) (lf 7583686697) (lf 7583686697)) (node (lf 12322920480632667160590) (lf 918829986730311726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211053) (lf 1130538761970434152) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429642899) (lf 819749701120606252) (lf 1153056755678101542) (lf 14429642899)) (node (lf 93696104730989123407757334) (lf 8264952076524132401176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 9298023804341949300790) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585126035516) (lf 7231952413996934955016) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1335443) (lf 3424567) (lf 9076842996352382992396) (lf 1335443)) (node (lf 1368103) (lf 116561319460936) (lf 1108019663248212084) (lf 1368103)) (node (lf 12685058221) (lf 864783494948585512) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 1008923971792142422) (lf 827427) (lf 827427))) (node (node (lf 92919001391241) (lf 3309929) (lf 9076689878363098628116) (lf 92919001391241)) (node (lf 11745452171) (lf 756683909751963664) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 7896125292435443646508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 138003206144036) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956873) (lf 810737553325326360) (lf 1071975469576732708) (lf 9731956873)) (node (lf 11216124825265393434640) (lf 79172354031632) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14295916691) (lf 9298122879135705120814) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 8559919828922833928200) (lf 7852564533) (lf 7852564533))) (node (node (lf 31337759285257) (lf 95662746656814) (lf 8707908139066776682552) (lf 31337759285257)) (node (lf 1515577) (lf 864774698855563288) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 963870383332311094) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304157438144) (lf 8781541966586139164680) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 972867688995258382) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 123151745400899) (lf 1153056760912593012) (lf 8486285992611741450374)) (node (lf 1564847) (lf 963862686750916648) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 1130534357481406472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3539321) (lf 1153052356423565332) (lf 1155085)) (node (lf 130303739076749) (lf 7084333429808762830864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1135001672419770412) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 1130512370469748792) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5704687637) (lf 1008895936929988632) (lf 1153056755543883812) (lf 5704687637)) (node (lf 64324987297813) (lf 7527028270378879615000) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 864790092018352180) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 7305577260705321746440) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972878684850651272) (lf 918833290969448500) (lf 1153030369411907652) (lf 972878684850651272)) (node (lf 4362543145) (lf 83570400542744) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 918839884616663104) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 9076861008551869251592) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3440975) (lf 1071975468100337678) (lf 4764852231)) (node (lf 7046766629) (lf 117660831318102) (lf 7046766629) (lf 7046766629)) (node (lf 581699) (lf 6715425585324827770924) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1130494775464869902) (lf 15906676933) (lf 15906676933))) (node (node (lf 774698310208405636) (lf 3539327) (lf 1062968269382451222) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 9297969740255699828752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832738501) (lf 9297978763947629002798) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413527748780) (lf 138003206422598) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447000599) (lf 864783498371137576) (lf 1071975469710950438) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 6641611576436974796824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 7896161325630509187124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913385) (lf 972867688592605192) (lf 7986913385) (lf 7986913385))) (node (node (lf 794641) (lf 963870386754863158) (lf 1153055658179723332) (lf 794641)) (node (lf 833265998702641304) (lf 7895981175048344272936) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241820749) (lf 1135012667536048192) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 6789140486433576091660) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 8707754992490189996044) (lf 1106053)) (node (lf 99517413531813) (lf 963877535526600768) (lf 1062977069904658536) (lf 99517413531813)) (node (lf 4362575917) (lf 7084369471799921393704) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 9298167931624653324364) (lf 1843423) (lf 1843423))) (node (node (lf 40134926082057) (lf 3375457) (lf 8707610881700160389140) (lf 40134926082057)) (node (lf 1044936279962468516) (lf 8264825971336519286800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412670172895966150788) (lf 7896071249239915102252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 1130494776001740822) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 1008885487811190800) (lf 1153022670682914852) (lf 1187857)) (node (lf 4362444841) (lf 963849490866438160) (lf 4362444841) (lf 4362444841)) (node (lf 15101173905) (lf 918829989012013102) (lf 15101173905) (lf 15101173905)) (node (lf 7986913395) (lf 1130538762238869612) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 94568939372588) (lf 1153029269094957112) (lf 14429905047)) (node (lf 101717107859607) (lf 819738699897421848) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 100063074910262) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 9076626821371245559816) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3359035) (lf 9076861010750892507148) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 13087146056) (lf 1153051262549065832) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 1008898681950765096) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1130480481410842632) (lf 1990885) (lf 1990885))) (node (node (lf 756688309946753158) (lf 3244399) (lf 1071975468502990868) (lf 756688309946753158)) (node (lf 3020251173) (lf 6715389541134645952528) (lf 3020251173) (lf 3020251173)) (node (lf 57729259986953) (lf 954857684640317484) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 1130538757407031332) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1543675923) (lf 864774695835664408) (lf 8707908128071660404772) (lf 1543675923)) (node (lf 3691421747) (lf 9298113855443775946768) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 7084369478396991160372) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 5460875831733246869512) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 119307280507029) (lf 1008901984982138926) (lf 9003074058645175894072) (lf 119307280507029)) (node (lf 3825655861) (lf 963853888912949272) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687700) (lf 1135007169977909302) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162371) (lf 1044953869933412360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 972868788506902542) (lf 13221601413)) (node (lf 2751782949) (lf 13087146062) (lf 2751782949) (lf 2751782949)) (node (lf 532541) (lf 1134999473396514856) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3391869) (lf 7231871356900223533078) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 7895990169053459496976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601153092) (lf 810743595673223214) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 1130534360702631992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283283) (lf 83570400452632) (lf 9076626837863919976486) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 756688307798474776) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134705007239381) (lf 954862082686779444) (lf 134705007239381) (lf 134705007239381)) (node (lf 974935) (lf 8781316786604770230280) (lf 974935) (lf 974935))) (node (node (lf 761869) (lf 1008905283517022260) (lf 1098997069488488516) (lf 761869)) (node (lf 106115288719541) (lf 8265105198911463276568) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 1008911876090347584) (lf 1827027) (lf 1827027)) (node (lf 3260681) (lf 1153052355618258952) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 8781713106670514438158) (lf 9597689991)) (node (lf 3825541129) (lf 123158389456992) (lf 3825541129) (lf 3825541129)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 138003205963790) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 774708755769425936) (lf 1153049058022850582) (lf 918828891447050372)) (node (lf 855780147877691534) (lf 7822239221555506102288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906480269) (lf 7822284274044454305838) (lf 15906480269) (lf 15906480269)) (node (lf 7584210991) (lf 1130537660177088582) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517546404981246148614) (lf 92369916117032) (lf 8707908129171172032550) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 7527055291976643887128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 8265105214304626065460) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105818216) (lf 9002749773083725561864) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1297089473536000016) (lf 1008906378532118582) (lf 1071975471858434118) (lf 1297089473536000016)) (node (lf 516147) (lf 6641611585233067819048) (lf 516147) (lf 516147)) (node (lf 761933) (lf 7516831816) (lf 761933) (lf 761933)) (node (lf 3490077) (lf 8707601870102859120652) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1044953870201847820) (lf 1597573)) (node (lf 99517413499013) (lf 105564055928896) (lf 140753059381352) (lf 99517413499013)) (node (lf 499765) (lf 8264961092519480180776) (lf 499765) (lf 499765)) (node (lf 15101321433) (lf 1008923970718318670) (lf 15101321433) (lf 15101321433))) (node (node (lf 79791760605869320014209030) (lf 3514795) (lf 8707691946493453205524) (lf 79791760605869320014209030)) (node (lf 1044936279962452104) (lf 6641584550441164013584) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 43435608825863) (lf 918828887084433452) (lf 43435608825863) (lf 43435608825863)) (node (lf 9076870068535266164902) (lf 1130531059885998102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973577) (lf 107212048302096) (lf 1153029267752779812) (lf 1140973577)) (node (lf 7583834157) (lf 7822338300747308433424) (lf 7583834157) (lf 7583834157)) (node (lf 1835152) (lf 1008901980485697582) (lf 1835152) (lf 1835152)) (node (lf 16309182643) (lf 140754334629998) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910037) (lf 94568939651116) (lf 9076689898154307928120) (lf 1677910037)) (node (lf 135802505322663) (lf 8264961083723387158552) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 954863182198456374) (lf 122609976533143) (lf 122609976533143)) (node (lf 210014640652382) (lf 8560172030501967134728) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1153052355886694412) (lf 1409392645)) (node (lf 100617059377319) (lf 954875276826345539) (lf 1153056760107286632) (lf 100617059377319)) (node (lf 4228309039) (lf 918826690477129768) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130493675550572552) (lf 1990887) (lf 1990887))) (node (node (lf 9814001136676590682123) (lf 3482023) (lf 8781695095570539806740) (lf 9814001136676590682123)) (node (lf 3020201997) (lf 774698305979777040) (lf 3020201997) (lf 3020201997)) (node (lf 1663051) (lf 1135001672419491884) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535279146) (lf 1130512369261789222) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 12013723795) (lf 918817891968114712) (lf 1153049058962374692) (lf 12013723795)) (node (lf 16308936883) (lf 1008885488885170192) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879364) (lf 7896026217641687826484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664461525) (lf 972855593964519432) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094446217) (lf 95665028358190) (lf 1153052358839484472) (lf 101715094446217)) (node (lf 31339772715033) (lf 918817892102406168) (lf 31339772715033) (lf 31339772715033)) (node (lf 123159866671256) (lf 963875879145504832) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227907) (lf 1108004264716713992) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 1153022669206519822) (lf 7231862348606289805445)) (node (lf 3825541159) (lf 1008922871206674499) (lf 3825541159) (lf 3825541159)) (node (lf 106115624304824) (lf 783720897994670124) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 1130511268005314572) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 9076626829067826954262) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 7084369475098456277038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 1130512371275055172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 1135014318682636312) (lf 8781532975879558823974) (lf 117110136283269)) (node (lf 134702322573477) (lf 7084324427007554584600) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 7822338320538517733428) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798679) (lf 7305586267904576503816) (lf 7986798679) (lf 7986798679))) (node (node (lf 14899396750) (lf 107214464221236) (lf 8781695121958818873412) (lf 14899396750)) (node (lf 106115288719513) (lf 9298167903037351002136) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 8265096213702441074752) (lf 2056403) (lf 2056403)) (node (lf 3457291) (lf 972855594232954892) (lf 3457291) (lf 3457291)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 6789077440436839301140) (lf 10134610055)) (node (lf 89464347826474012186542088) (lf 138551552344176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 140754333843470) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863536647) (lf 819734301515366416) (lf 6789149506826970382372) (lf 43433863536647)) (node (lf 1071961176664227982) (lf 9297978747454954586128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 9298023799943902789678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 138004548747372) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118207768879251) (lf 1008913530189774888) (lf 8781713119864653971494) (lf 118207768879251)) (node (lf 65424767508519) (lf 783709905562746904) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 1135006070466281524) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206715971502136) (lf 7305658325498614562824) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 417827) (lf 1135007172595253302) (lf 8707908146763358076998) (lf 417827)) (node (lf 1548467) (lf 7895990182247599030312) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1008923970718318664) (lf 16980386013) (lf 16980386013)) (node (lf 3277089) (lf 9002758782482003574796) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1108004264985149452) (lf 1597575)) (node (lf 8412526040113757855906) (lf 1135014321366990912) (lf 140753327816812) (lf 8412526040113757855906)) (node (lf 1024061) (lf 864783492666884136) (lf 1024061) (lf 1024061)) (node (lf 17248821469) (lf 963886876006727764) (lf 17248821469) (lf 17248821469))) (node (node (lf 92919001325703) (lf 3342691) (lf 972885281584218132) (lf 92919001325703)) (node (lf 7181033515) (lf 756683907470262288) (lf 7181033515) (lf 7181033515)) (node (lf 127008023044231) (lf 94565516771372) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161865) (lf 140754333909014) (lf 7584161865) (lf 7584161865))) (node (node (lf 139277) (lf 756694357796782104) (lf 9002902910864219226148) (lf 139277)) (node (lf 7583637521) (lf 9298077826646756917264) (lf 7583637521) (lf 7583637521)) (node (lf 7718215763) (lf 954858786031042606) (lf 7718215763) (lf 7718215763)) (node (lf 7852679221) (lf 6124949611188743929864) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410071) (lf 810743601377476654) (lf 1071975470918910008) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 864774696573861912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1135007169977630774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 1153029265873731592) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 972859992413749262) (lf 4630683653)) (node (lf 100617059360903) (lf 1135019264605519939) (lf 1153055660864077932) (lf 100617059360903)) (node (lf 12953575599) (lf 92366493564968) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 1130512367248523272) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3408249) (lf 9076861015148939018260) (lf 11476787339)) (node (lf 95119232770189) (lf 774698308261478416) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214667) (lf 963864885774172204) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 1130537658029604902) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 954846689523949592) (lf 1153051257985663012) (lf 1220629)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509764628) (lf 864790089736650804) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980628) (lf 5534689829625983565832) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 972886384317087812) (lf 828746454143238280)) (node (lf 35737953542169) (lf 918817894384107544) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 918839882334961728) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 9076842994153359736840) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 8707754993589701623822) (lf 2617319431)) (node (lf 57728185999399) (lf 1135023662652096579) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922744) (lf 7895990184446622285868) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 1130534357749841932) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 3408255) (lf 972886381230080022) (lf 95117487743109)) (node (lf 7449468967) (lf 7822230214356251344912) (lf 7449468967) (lf 7449468967)) (node (lf 13758980237) (lf 7822239238048180518958) (lf 13758980237) (lf 13758980237)) (node (lf 1135037413930598572) (lf 1130534361507938372) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 878297596123529256) (lf 8781541983078813581350) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 7895981166252251250712) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 963869282075787316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928128694) (lf 6125057697579801018376) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 204817) (lf 878307492667850806) (lf 9076861041537218084932) (lf 204817)) (node (lf 101716973658265) (lf 7084324435803647606824) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 963875880890449984) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 972858892767887372) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 6125057704176870785044) (lf 13355901063)) (node (lf 101716168335497) (lf 6641512492847125954576) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 7896026213243641315372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1130511268542185492) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956875) (lf 89619861930000) (lf 8781397866791225835556) (lf 9731956875)) (node (lf 3154485265) (lf 7822284257551779889168) (lf 3154485265) (lf 3154485265)) (node (lf 52232104501263) (lf 963865983540854830) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040935598) (lf 17181925592) (lf 16040935598) (lf 16040935598))) (node (node (lf 100615582834823) (lf 1135014319756378152) (lf 9076870032243798425638) (lf 100615582834823)) (node (lf 65424633159703) (lf 810731500642664472) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 7822284278442500816950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 8781397851398063046664) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 918839882200670272) (lf 8781713137456840015942) (lf 1466531)) (node (lf 1564843) (lf 7084360464600666636328) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 138546787516488) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 8560117989505461846028) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 8707745985290935238668) (lf 90119)) (node (lf 88255274378863047984037892) (lf 954868679756505152) (lf 1153052359779008582) (lf 88255274378863047984037892)) (node (lf 1126004373065187498) (lf 8264952085320225423400) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778327) (lf 954875278705459276) (lf 778327) (lf 778327))) (node (node (lf 22541666230281) (lf 3490139) (lf 6789149498030877360148) (lf 22541666230281)) (node (lf 128104447385737) (lf 684626313432203280) (lf 128104447385737) (lf 128104447385737)) (node (lf 954875284410613892) (lf 7527136367765052981292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257831) (lf 1130537656821645332) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222795) (lf 954842291477438480) (lf 8560118002699601379364) (lf 11745222795)) (node (lf 4362461201) (lf 918813493921644560) (lf 4362461201) (lf 4362461201)) (node (lf 12322920488879339945998) (lf 7822338317239982850094) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211049) (lf 140754334580840) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145171) (lf 864785697394393132) (lf 972885284000137272) (lf 118209782145171)) (node (lf 101717107957927) (lf 810731503327019032) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 954863182198407222) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088509751603462204) (lf 972878683709046792) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597587) (lf 3506487) (lf 1153049057351761932) (lf 1597587)) (node (lf 30239724216359) (lf 117660831105096) (lf 140753864687732) (lf 30239724216359)) (node (lf 16980091061) (lf 918826688061177896) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 9298167937122211463254) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 684626317392527492) (lf 3391851) (lf 1153030366190682132) (lf 684626317392527492)) (node (lf 15772016811) (lf 9297915697060171284496) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249700) (lf 1130531060825522212) (lf 15638249700) (lf 15638249700))) (node (node (lf 9731940489) (lf 819744752580083736) (lf 1098997067341004836) (lf 9731940489)) (node (lf 11216124835161132302352) (lf 1134986279256702992) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 16309215443) (lf 1008901981559586862) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 8707493781512778776584) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 107214061289518) (lf 8781695115361749106744) (lf 3825410057)) (node (lf 35737953558581) (lf 9298023787849274884120) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764505) (lf 9298122883533751631926) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304157438144) (lf 9002902895471056437256) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 9076536752677232869390) (lf 13221568645)) (node (lf 8486322021408760414342) (lf 123158389325902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 9298122875837170237480) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130537656016338952) (lf 1876069) (lf 1876069))) (node (node (lf 5167489035) (lf 3187075) (lf 9076897043945958047764) (lf 5167489035)) (node (lf 130304812884109) (lf 783705504831881232) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 7084360467899201519662) (lf 1679437) (lf 1679437)) (node (lf 62129722662989) (lf 138003206307896) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 83418980840614172431630340) (lf 1008889885857701912) (lf 972878685722312742) (lf 83418980840614172431630340)) (node (lf 93089501971846011145191444) (lf 756688305516773400) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 9298023803242437673012) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 972858892499451912) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 172045) (lf 98966985883700) (lf 1044953873959944260) (lf 172045)) (node (lf 4362543129) (lf 1134990677303214104) (lf 4362543129) (lf 4362543129)) (node (lf 1810643) (lf 9298077853035035983936) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 1153051256106614792) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 1108004265119367182) (lf 2617434119)) (node (lf 31338833158153) (lf 1135024762163740739) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 810742495758942252) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1130504671069667342) (lf 15906676901) (lf 15906676901))) (node (node (lf 918813498284261508) (lf 734170311808974864) (lf 1071975468637208598) (lf 918813498284261508)) (node (lf 96218744414351) (lf 7084369458605781860368) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480325) (lf 864786790799114286) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 92369916067880) (lf 1098997067475222566) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 6715398552731947221016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 8265096207105371308084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913337) (lf 8560027915313891016712) (lf 7986913337) (lf 7986913337))) (node (node (lf 794689) (lf 963870381587324982) (lf 1153056757691367492) (lf 794689)) (node (lf 864792845495894168) (lf 8264916056523206393896) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8389369941) (lf 112157702848584) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 7231862344203410636812) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3375401) (lf 9002902897670079692812) (lf 1138821)) (node (lf 95119098552453) (lf 1008911880586788928) (lf 1071984269159415912) (lf 95119098552453)) (node (lf 532541) (lf 819747495990444072) (lf 532541) (lf 532541)) (node (lf 1827031) (lf 1135019264605814860) (lf 1827031) (lf 1827031))) (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 9076545763175022510100) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 684626315713904656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1130504671606538262) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 1008913528579162128) (lf 7305793448880598712356) (lf 9346855575561)) (node (lf 3020234769) (lf 1008885487811231760) (lf 3020234769) (lf 3020234769)) (node (lf 1835212) (lf 9298077843139431333934) (lf 1835212) (lf 1835212)) (node (lf 16577896691) (lf 140754334613612) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 954857684640227372) (lf 972886383511781432) (lf 118209782145159)) (node (lf 135802102669479) (lf 7527091320773662916632) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1135007169977581622) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 1153022668803866632) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1153051256375050252) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 138546787188803) (lf 9076870068527682142312) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 92366493515816) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1130481580922486792) (lf 1876163) (lf 1876163))) (node (node (lf 756688309946753156) (lf 3285391) (lf 1098997066267262996) (lf 756688309946753156)) (node (lf 3020251149) (lf 7084324422609508073488) (lf 3020251149) (lf 3020251149)) (node (lf 57729259970569) (lf 963864884029276204) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638249640) (lf 140754334023716) (lf 15638249640) (lf 15638249640))) (node (node (lf 10134659219) (lf 878307490654584856) (lf 8781695104366632828964) (lf 10134659219)) (node (lf 7717969971) (lf 8265105194513416765456) (lf 7717969971) (lf 7717969971)) (node (lf 46734814781461) (lf 819754093060210740) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 6051171642093026263048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462601) (lf 1008901980485607470) (lf 9076861034940148318264) (lf 101715094462601)) (node (lf 35737953558569) (lf 1008889885857742872) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627905638552) (lf 918839882200711232) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3187075) (lf 1062968268442927112) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 8707610878401625505806) (lf 11074183301)) (node (lf 31338833174565) (lf 138549404860494) (lf 31338833174565) (lf 31338833174565)) (node (lf 532537) (lf 6641611587432091074604) (lf 532537) (lf 532537)) (node (lf 7047258149) (lf 1130485979237498892) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020005381) (lf 3416479) (lf 7305658333195195957270) (lf 3020005381)) (node (lf 1062952877763674252) (lf 8264925050528321617936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249052438445024641036) (lf 7896017207143898185774) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 1130537659237564472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190661) (lf 107212585173016) (lf 1153022670817132582) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 6420241640352802766872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237781) (lf 1008905279020531764) (lf 121510599237781) (lf 121510599237781)) (node (lf 974903) (lf 1153002877594271752) (lf 974903) (lf 974903))) (node (node (lf 1279072875734794252) (lf 1008905279020490804) (lf 1108004268743245892) (lf 1279072875734794252)) (node (lf 101717107974313) (lf 963853890657894424) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 105560633098304) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 9076897037348888281096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 9076861011850404134926) (lf 10134560903)) (node (lf 7046897705) (lf 1135030262339436640) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130531059349127182) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 783715955024183312) (lf 9003074039953478221846) (lf 918828891648401540)) (node (lf 1071961176664260774) (lf 7896026197850478526480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 7896071250339426730030) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 1130538759688732742) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10256777044238822162438) (lf 954855490918711336) (lf 8781695105466144456742) (lf 10256777044238822162438)) (node (lf 9002857885867424645268) (lf 783709903281045528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 963869283820683316) (lf 52232641372183) (lf 52232641372183)) (node (lf 1693418338862825528) (lf 1153011673687425032) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 303139) (lf 1008913531129298998) (lf 1098997069622706246) (lf 303139)) (node (lf 417835) (lf 6715398561528040243240) (lf 417835) (lf 417835)) (node (lf 1024093) (lf 1008922871206674504) (lf 1024093) (lf 1024093)) (node (lf 3522845) (lf 9002749775282748817420) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1062968268711362572) (lf 1138823)) (node (lf 125906229502117) (lf 105560633008192) (lf 1071986468182671468) (lf 125906229502117)) (node (lf 8389107765) (lf 819747498674798632) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 117655261069390) (lf 17248821471) (lf 17248821471))) (node (node (lf 79791760605869320014209028) (lf 3162467) (lf 8781478922788425629716) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 6715371526736136437776) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 94563235069996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841))) (node (node (lf 139279) (lf 1134986279256350736) (lf 972886382169604132) (lf 139279)) (node (lf 7583670289) (lf 7896125277042280857616) (lf 7583670289) (lf 7583670289)) (node (lf 15034056848) (lf 95665028448302) (lf 15034056848) (lf 15034056848)) (node (lf 2007157) (lf 1130538762775740532) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 107213927350316) (lf 1153030368606601272) (lf 13745439023113)) (node (lf 135801968320663) (lf 819738702581776408) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 963870381587415094) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652350) (lf 8707745983091911983112) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1153055654421626892) (lf 2483134469)) (node (lf 96218610196615) (lf 1008918473160097859) (lf 9076870070726705397868) (lf 96218610196615)) (node (lf 516151) (lf 9298077839840896450600) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1130494775062216712) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3277173) (lf 9076843000750429503508) (lf 9597722763)) (node (lf 7315234853) (lf 7822194185559232315408) (lf 7315234853) (lf 7315234853)) (node (lf 5302231115) (lf 954857686519414828) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 138003206160422) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 83568118751256) (lf 8781713118765142343716) (lf 14161207443)) (node (lf 12282388627) (lf 9298167898639304491024) (lf 12282388627) (lf 12282388627)) (node (lf 12544200348022960848916) (lf 8264961099116549947444) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461493) (lf 8707502788712033533960) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307280490633) (lf 107214061568046) (lf 9076897063737167347768) (lf 119307280490633)) (node (lf 3825655849) (lf 7822338305145354944536) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 1008911876090298432) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 140751984984072) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3391821) (lf 972885281181564942) (lf 1105927)) (node (lf 2751782921) (lf 1008922877850550356) (lf 2751782921) (lf 2751782921)) (node (lf 1153027620231151800) (lf 7527055302971760164908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1130512367516958732) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3539325) (lf 972885281718435862) (lf 95117487743115)) (node (lf 3154468903) (lf 7084360451406527102992) (lf 3154468903) (lf 3154468903)) (node (lf 12249124504285601103884) (lf 819750794525327406) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590573) (lf 138003206406212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810731505810817156) (lf 774711505823563816) (lf 1153029267886997542) (lf 810731505810817156)) (node (lf 103916265447589) (lf 774702703623634968) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 8265060178308352278580) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986667575) (lf 972859992011096072) (lf 7986667575) (lf 7986667575))) (node (node (lf 14899724438) (lf 1135006073083625524) (lf 9076843027138708570180) (lf 14899724438)) (node (lf 101717107875993) (lf 1134990677303492632) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 954868681635692608) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 9002650696090946486284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 972859992816402452) (lf 11208351879)) (node (lf 101716168335525) (lf 6198790635077291409424) (lf 101716168335525) (lf 101716168335525)) (node (lf 42336097181701) (lf 819749695013699628) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927751) (lf 1130485979774369812) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448974183116652550) (lf 864770297587589136) (lf 972868789983297572) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 864770298124697616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 918829986596061230) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040935654) (lf 138004682965102) (lf 16040935654) (lf 16040935654))) (node (node (lf 10268893319) (lf 92369916395560) (lf 9003074048749571244070) (lf 10268893319)) (node (lf 65424767508503) (lf 9297942723055982067736) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 864791188845625398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072827) (lf 972868788104249352) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 105564055601216) (lf 8781695123058330501190) (lf 1351843)) (node (lf 1548459) (lf 8264925063722461151272) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 117655261069384) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 9076545758776975998988) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 140751985016844) (lf 1204363)) (node (lf 8412490009117514285188) (lf 112163272884296) (lf 1099009165458571374) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 7822284270745919422504) (lf 12953559221) (lf 12953559221)) (node (lf 17248821465) (lf 1008922872280514644) (lf 17248821465) (lf 17248821465))) (node (node (lf 84122371432581) (lf 3178857) (lf 9076680871163843870740) (lf 84122371432581)) (node (lf 11745468587) (lf 7822176171160722800656) (lf 11745468587) (lf 11745468587)) (node (lf 126458200121538) (lf 1135001672419442732) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584161833) (lf 1130494776941264932) (lf 7584161833) (lf 7584161833))) (node (node (lf 139273) (lf 774708756306296856) (lf 1153030367264423972) (lf 139273)) (node (lf 7583834129) (lf 954842291477528592) (lf 7583834129) (lf 7583834129)) (node (lf 5704933395) (lf 9298113871936450363438) (lf 5704933395) (lf 5704933395)) (node (lf 64329148440629) (lf 6789032397843495747592) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 31337759301641) (lf 864786796906020910) (lf 1098997068683182136) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 7822284261949826400280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 7896161326730020814902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224555201) (lf 972886380290555912) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 8707538820807587446798) (lf 4630814725)) (node (lf 127005875364007) (lf 116553870327875) (lf 1153056760375722092) (lf 127005875364007)) (node (lf 1581247) (lf 1134999473396236328) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 138003205914632) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3424633) (lf 1153051256911921172) (lf 13624270987)) (node (lf 130303739125925) (lf 9297933711458680799248) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 9298122878036193493036) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 1130538757541249062) (lf 15772246187) (lf 15772246187))) (node (node (lf 3556974613) (lf 963859940656201752) (lf 9076870031144286797860) (lf 3556974613)) (node (lf 29140480991253) (lf 6715371531134182948888) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 7822284277342989189172) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980596) (lf 6051198663690790535176) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972861642219094152) (lf 864790095440904244) (lf 8707755023276515573828) (lf 972861642219094152)) (node (lf 4362543157) (lf 9298077831044803428376) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 7822338327135587500096) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 1153049057083326472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3539277) (lf 1153030365788028942) (lf 4764803079)) (node (lf 57727112241161) (lf 1008923970718318659) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441906360) (lf 8264925065921484406828) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241477) (lf 1130537656284774412) (lf 15638241477) (lf 15638241477))) (node (node (lf 112709673787525) (lf 3441023) (lf 8707754997987748134934) (lf 112709673787525)) (node (lf 7449468943) (lf 7896017190651223769104) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871749) (lf 7896026214343152943150) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1130537660042870852) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 954862087049461892) (lf 810740302842593320) (lf 1153030367398641702) (lf 954862087049461892)) (node (lf 103915996881045) (lf 8264916047727113371672) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 1008905279020580916) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1112522164304265398) (lf 6789140484234552836104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 532505) (lf 107214598111286) (lf 1153051260133146692) (lf 532505)) (node (lf 106115288604825) (lf 774711499716657192) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321741) (lf 9298122889031309770816) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 8707529812508821061644) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 128105521160359) (lf 6715299469142098378768) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 8264961094718503436332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1130512368053829652) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 107212047974416) (lf 9002758795676143108132) (lf 96216999387275)) (node (lf 7583686701) (lf 7896071233846752313360) (lf 7583686701) (lf 7583686701)) (node (lf 61028197523471) (lf 1008901980485648430) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040902830) (lf 1130533264412213352) (lf 16040902830) (lf 16040902830))) (node (node (lf 118207768879239) (lf 783720904101576748) (lf 1153052357631524902) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 7527082313574408159256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 7896071254737473241142) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585663037532) (lf 9002758780282980319240) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1351717) (lf 105564055650368) (lf 9003074066341757288518) (lf 1351717)) (node (lf 2056383) (lf 810740296735686696) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 954875276826361932) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 8707691942095406694412) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3260711) (lf 8781532961585907662860) (lf 155659)) (node (lf 88255274414891845003001860) (lf 954870336271843392) (lf 1153055658313941062) (lf 88255274414891845003001860)) (node (lf 1548349) (lf 810740299420041256) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 963882477960216652) (lf 778319) (lf 778319))) (node (node (lf 40133852274697) (lf 3539291) (lf 972868788909555732) (lf 40133852274697)) (node (lf 128105521160329) (lf 7822104113566684741648) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026932878448541828) (lf 864785691690139692) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577847527) (lf 1130538756333289492) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222791) (lf 963849490866397200) (lf 8707691955289546227748) (lf 11745222791)) (node (lf 7583834159) (lf 79170072281104) (lf 7583834159) (lf 7583834159)) (node (lf 12322920488879339913230) (lf 7896125293534955274286) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584194665) (lf 1130534364192292972) (lf 7584194665) (lf 7584194665))) (node (node (lf 12282159239) (lf 94568939323436) (lf 8781532985775163473976) (lf 12282159239)) (node (lf 101717107957911) (lf 9297969744653746339864) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 963870381587365942) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719085) (lf 8560117987306438590472) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 8781713105571002810380) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 123158389325896) (lf 140753998905462) (lf 56628540203047)) (node (lf 16980091053) (lf 92364211814440) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 1135024762163953750) (lf 1892581) (lf 1892581))) (node (node (lf 756683911430455428) (lf 3309933) (lf 1044953870738718740) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 6420241635954756255760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 918828889500385324) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542568) (lf 1130533259848810532) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 79724123619464) (lf 819738699561877528) (lf 1108004266595762212) (lf 79724123619464)) (node (lf 11216124835160998084624) (lf 8265096187314162008080) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 14430134419) (lf 9298167915131978907694) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 9076428662987640897544) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84122774184073) (lf 954858784151855150) (lf 1153049060304551992) (lf 84122774184073)) (node (lf 31339772813353) (lf 83568118792216) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509721) (lf 1008906379606097974) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248813248) (lf 9076689871766028861448) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 1153011674090078222) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 10939662414) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592313) (lf 1008898683024703528) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 1130538755527983112) (lf 7315726437) (lf 7315726437))) (node (node (lf 3020038157) (lf 3219847) (lf 1153055654958497812) (lf 3020038157)) (node (lf 846771849111306380) (lf 783705505234534416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710733) (lf 810743595270570030) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1130531062167699512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190675) (lf 1008913529116033048) (lf 8560118003799113007142) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 7895963151853741735960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 918833285130944564) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 8559955857719852957704) (lf 2023543) (lf 2023543))) (node (node (lf 761877) (lf 954862087988478004) (lf 1062968272469459012) (lf 761877)) (node (lf 3825541145) (lf 8265096191712208519192) (lf 3825541145) (lf 3825541145)) (node (lf 1810635) (lf 954868679756595264) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 9003083039456151584776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3490127) (lf 8707908115977032499214) (lf 4764917767)) (node (lf 57728185999397) (lf 123156241973344) (lf 57728185999397) (lf 57728185999397)) (node (lf 680003) (lf 7527082324569524437036) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1130511268139532302) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 684626312694005776) (lf 1108004265656238102) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 819734301850910736) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 7527136368864564609070) (lf 13758931085) (lf 13758931085)) (node (lf 7584211047) (lf 1130533262130511942) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632912558071889926) (lf 107213658587176) (lf 1108004266729979942) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 7084333434206809341976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 954862084565925940) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 8707601867903835865096) (lf 7986815033) (lf 7986815033))) (node (node (lf 4362280977) (lf 963877534855512118) (lf 1044953874094161990) (lf 4362280977)) (node (lf 864792845361676440) (lf 774711502401011752) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761941) (lf 1135019264605519944) (lf 761941) (lf 761941)) (node (lf 3440925) (lf 7305649320498383061004) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 9076689873965052117004) (lf 1204357)) (node (lf 99517145063557) (lf 1008911876090257472) (lf 1099005866923688040) (lf 99517145063557)) (node (lf 8389140541) (lf 819747496393097256) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 963886874261880910) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 7231952420594004721684) (lf 79791760605864921497911300)) (node (lf 8560118005452542083208) (lf 6346436645261274316816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 47834058006599) (lf 864785693971841068) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1130511268676403222) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973581) (lf 89619862257680) (lf 972885282657959972) (lf 1140973581)) (node (lf 7583670313) (lf 79172353982480) (lf 7583670313) (lf 7583670313)) (node (lf 1671312) (lf 954858784151945262) (lf 1671312) (lf 1671312)) (node (lf 16443662547) (lf 1130537662861443182) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 1008900885470511148) (lf 8707755016679445807160) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 819738700300075032) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 7822338321638029361206) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513899808129212) (lf 7305793433487435923464) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 9003083041655174840332) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 138551552344136) (lf 1153052362060709992) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 1134999473396187176) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 1130484879457419272) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3441009) (lf 140751985082388) (lf 1006739467)) (node (lf 59926403964965) (lf 774698305577123856) (lf 59926403964965) (lf 59926403964965)) (node (lf 1477237857281687620) (lf 1008900880974069804) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15638233256) (lf 1130504672680280102) (lf 15638233256) (lf 15638233256))) (node (node (lf 12013707411) (lf 83567716098072) (lf 9003056033251550101540) (lf 12013707411)) (node (lf 12282405043) (lf 963849492611383312) (lf 12282405043) (lf 12282405043)) (node (lf 51132995510293) (lf 7527091336166825705524) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 6124958618387998687240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280507017) (lf 1008913530592428078) (lf 1153051259327840312) (lf 119307280507017)) (node (lf 35737953558553) (lf 83570400493592) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311374647448) (lf 105558351347776) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195139) (lf 1071975467697684488) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 1153012773601722382) (lf 13221666949)) (node (lf 22542605918217) (lf 138546787237955) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 6715398563727063498796) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693637) (lf 1130494775330652172) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167489029) (lf 3441021) (lf 8707610882799672016918) (lf 5167489029)) (node (lf 8707709974640019669132) (lf 783705507516235792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 8264952088618760306734) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016382146554406048989228) (lf 1130538758749208632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235077) (lf 1134996726496591896) (lf 972885282792177702) (lf 117108257235077)) (node (lf 101716973740197) (lf 6641602569237720039448) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 98963563282484) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 6124994647185017716744) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966513807) (lf 1008913530995081268) (lf 140751985475652) (lf 14966513807)) (node (lf 101717107974297) (lf 9298122867041077215256) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 1135012667535769664) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 1153055654153191432) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 1153051256509267982) (lf 11208302727)) (node (lf 7046766601) (lf 1135030264486920288) (lf 7046766601) (lf 7046766601)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1130534357884059662) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 810737552788455440) (lf 9076861016248450646038) (lf 1171471)) (node (lf 1071952929991475342) (lf 8264961079325340647440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121509793800333) (lf 8265006131814288850990) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960527) (lf 140754334302278) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268893331) (lf 963862690173468712) (lf 9076843010646034153510) (lf 10268893331)) (node (lf 1499191) (lf 7895990173451506008088) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1008905280094470196) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105818168) (lf 6789149491433807593480) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 319523) (lf 100066497790006) (lf 1108004268877463622) (lf 319523)) (node (lf 1414164371881738282) (lf 7084333443002902364200) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101305045) (lf 116555749425224) (lf 15101305045) (lf 15101305045)) (node (lf 3178785) (lf 1153011673955860492) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1071975467966119948) (lf 1204359)) (node (lf 125906229436549) (lf 107215269527616) (lf 1099008065946943596) (lf 125906229436549)) (node (lf 499757) (lf 864783492264230952) (lf 499757) (lf 499757)) (node (lf 15101305049) (lf 123152819290190) (lf 15101305049) (lf 15101305049))) (node (node (lf 84122371432583) (lf 3195235) (lf 9002839851673342902292) (lf 84122371432583)) (node (lf 3154485291) (lf 7084306408210998558736) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 963864884029227052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 1130537656955863062) (lf 7584161895) (lf 7584161895))) (node (node (lf 1140957193) (lf 1134996725959720976) (lf 8707755005684329529380) (lf 1140957193)) (node (lf 4362412049) (lf 8265060158517142978576) (lf 4362412049) (lf 4362412049)) (node (lf 1728595) (lf 1135002771931119662) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 140754334679156) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759301653) (lf 1135001675037114412) (lf 1044953873154637880) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 864774696171208728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1008906378532208694) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 8781532959386884407304) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 6124994650483552600078) (lf 4630618117)) (node (lf 127005875314855) (lf 1008918479804039244) (lf 1153052362329145452) (lf 127005875314855)) (node (lf 516143) (lf 954855485617061928) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1130504670667014152) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3252619) (lf 1153049057888632852) (lf 11476770955)) (node (lf 7315234829) (lf 7895981161854204739600) (lf 7315234829) (lf 7315234829)) (node (lf 7181279307) (lf 9298113870836938735660) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 107212584894488) (lf 9003074047650059616292) (lf 14161436819)) (node (lf 16308953267) (lf 1134986279256981520) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879316) (lf 819754095744565300) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664330421) (lf 9002650693891923230728) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119309428007061) (lf 1135002774548742190) (lf 1153055657374416952) (lf 119309428007061)) (node (lf 3825655833) (lf 7896125281440327368728) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 105560633049152) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 8707908112678497615880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 8707745986390446866446) (lf 1006706695)) (node (lf 7046766631) (lf 116555749425219) (lf 7046766631) (lf 7046766631)) (node (lf 1153027620231151800) (lf 783720898397323308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 138003205947404) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 3359103) (lf 8707745990788493377558) (lf 112709673787531)) (node (lf 4228243495) (lf 810727102596153360) (lf 4228243495) (lf 4228243495)) (node (lf 13758980293) (lf 7527091332868290822190) (lf 13758980293) (lf 13758980293)) (node (lf 139104127393965) (lf 1130531062973005892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954846693886673028) (lf 878296496611885096) (lf 972886382303821862) (lf 954846693886673028)) (node (lf 101716973625493) (lf 7527046284777389129752) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 918833287546896436) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259798) (lf 8707538817509052563464) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14899724430) (lf 864791194952532022) (lf 1153049061109858372) (lf 14899724430)) (node (lf 106115288703145) (lf 6420241649148895789096) (lf 106115288703145) (lf 106115288703145)) (node (lf 1126021967398977738) (lf 9298113881832055013440) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3244301) (lf 1152999579327774732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 8707538824106122330132) (lf 13355835527)) (node (lf 92919941079177) (lf 6346364587667236257808) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926090784102505085681668) (lf 819749695416352812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 1130494775867523092) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723237347941498886) (lf 864780748316999696) (lf 8560036937906308562980) (lf 81605370723237347941498886)) (node (lf 3154485289) (lf 7527136352371890192400) (lf 3154485289) (lf 3154485289)) (node (lf 43435743043599) (lf 95662746697774) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877742) (lf 138005085618292) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12282175639) (lf 107213658914856) (lf 9076861025044543668262) (lf 12282175639)) (node (lf 30239992635415) (lf 6715425574329711493144) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 7527136373262611120182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056435) (lf 8560036922513145774088) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 107215269199936) (lf 9076843028238220197958) (lf 1368227)) (node (lf 2056381) (lf 783718701655769128) (lf 2056381) (lf 2056381)) (node (lf 16980353237) (lf 123152819290184) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 1153012773467504652) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 8707908114877520871436) (lf 1335435)) (node (lf 8412526037914533249156) (lf 13086867528) (lf 1108016364713328750) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 7896071247040891846696) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 9298167936022699835476) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 92918464454789) (lf 3211625) (lf 972886381095862292) (lf 92918464454789)) (node (lf 11611234443) (lf 7895963147455695224848) (lf 11611234443) (lf 11611234443)) (node (lf 117661100425350) (lf 918828887218683948) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129453998121) (lf 1130511269615927332) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724190736521) (lf 878296495538143256) (lf 1044953871812460580) (lf 79724190736521)) (node (lf 11215908652483279650832) (lf 963849490866487312) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14430150867) (lf 8265105211006091182126) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 7305541231908302716936) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677893641) (lf 864786790463569966) (lf 1108004267937939512) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 7896071238244798824472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 954863184077553718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042656) (lf 8560181037701221892104) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 6125057700878335901710) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 117658683621454) (lf 9076897093423981297774) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 954855487496159272) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 1130531058946473992) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3449251) (lf 9003083046053221351444) (lf 13624500363)) (node (lf 130303739125901) (lf 6641611572038928285712) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1008900882047959084) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 140754334040102) (lf 1941613) (lf 1941613))) (node (node (lf 5704458261) (lf 963853888912908312) (lf 1153052357497307172) (lf 5704458261)) (node (lf 31339638464533) (lf 7084306412609045069848) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 7896071253637961613364) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513849524) (lf 6124985639985762959368) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878684850667668) (lf 98966985834548) (lf 8781541999571487998020) (lf 972878684850667668)) (node (lf 3825639465) (lf 963853888912998424) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 7896125303430559924288) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 8781713103371979554824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3359055) (lf 1044953870336065550) (lf 1543626759)) (node (lf 3825541157) (lf 1008923977362178134) (lf 3825541157) (lf 3825541157)) (node (lf 1597507) (lf 783720900679024684) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 1130538755796418572) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3473791) (lf 1153030366324899862) (lf 112711552868493)) (node (lf 61026049810471) (lf 8264952072126085890064) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 8264961095818015064110) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 1130538759554515012) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 954862087250813060) (lf 878300894658461736) (lf 1044953871946678310) (lf 954862087250813060)) (node (lf 134702859460773) (lf 774702706307989528) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406036) (lf 98963563331636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805122822326) (lf 7231862342004387381256) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 794649) (lf 100060793167926) (lf 9076870048736472842308) (lf 794649)) (node (lf 864792845495992488) (lf 7527046293573482151976) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389402717) (lf 1008911877164236864) (lf 8389402717) (lf 8389402717)) (node (lf 3162391) (lf 9002677717688710758412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 8707601874500905631764) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 7084234350616960499728) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 819749697698054188) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 138003206012948) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 89619861979152) (lf 9076545771971115532324) (lf 9731956871)) (node (lf 4362461225) (lf 8265006115321614434320) (lf 4362461225) (lf 4362461225)) (node (lf 12322920488879339946054) (lf 95665028399150) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 131407344877742) (lf 1130534363923857512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 810742501865848876) (lf 9076897053841562697766) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 810731501045317656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 8265006136212335362102) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585663037500) (lf 9076545756577952743432) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 29140078370853) (lf 105558351306816) (lf 9076861042636729712710) (lf 29140078370853)) (node (lf 1466539) (lf 810740297138339880) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 963882476215320652) (lf 6510338127) (lf 6510338127)) (node (lf 3326245) (lf 9076626823570268815372) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 972886380558991372) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 963875879145463872) (lf 1153056757825585222) (lf 88255274414894044026257412)) (node (lf 4362575925) (lf 9297969753449839362088) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1008918474234003532) (lf 15101321431) (lf 15101321431))) (node (node (lf 40134926016521) (lf 3318163) (lf 8560036929110215540756) (lf 40134926016521)) (node (lf 828755251310133384) (lf 7895891089861657165840) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026937276495052932) (lf 7822284272944942678060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 140754333892628) (lf 16040911047) (lf 16040911047))) (node (node (lf 783705509597364358) (lf 1008895936393117712) (lf 9076626836764408348708) (lf 783705509597364358)) (node (lf 7583686673) (lf 954842291477479440) (lf 7583686673) (lf 7583686673)) (node (lf 100949364644899552838074382) (lf 8265060175009817395246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171752) (lf 1130537662727225452) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429642887) (lf 107213927022636) (lf 9076680890955053170744) (lf 14429642887)) (node (lf 105015777091751) (lf 7084369463003828371480) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1008906378532159542) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653533) (lf 8707691939896383438856) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1089541) (lf 3277113) (lf 9003074034455920082956) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 10939662408) (lf 9076861061328427384936) (lf 88858040197222780681601030)) (node (lf 1135012671898681516) (lf 963862685005971496) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 1135030259722092640) (lf 1925349) (lf 1925349))) (node (node (lf 756688309476966532) (lf 3162479) (lf 1062968269248233492) (lf 756688309476966532)) (node (lf 1417261) (lf 6641602564839673528336) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 9298077842039919706156) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542568) (lf 1130534359360454692) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1204243) (lf 864780748853870616) (lf 140751985213476) (lf 1204243)) (node (lf 1466419) (lf 954842293356625936) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1135002771931398190) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 64328208916533) (lf 1152998479547695112) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 101715094462613) (lf 963865983540813870) (lf 8781713129760258621496) (lf 101715094462613)) (node (lf 31339772813337) (lf 954846689523990552) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622493337) (lf 9298167919530025418806) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304157438144) (lf 1153030365385375752) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 7231871352502177021966) (lf 11074117765)) (node (lf 1384489) (lf 7516831811) (lf 1384489) (lf 1384489)) (node (lf 532543) (lf 9298167911833444024360) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 140754333794312) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167521805) (lf 3375485) (lf 1153056754470141972) (lf 5167521805)) (node (lf 1062952877763674276) (lf 7822203192758487072784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 7527082325669036064814) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 1130533261190987832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235091) (lf 89620399128600) (lf 8707691956389057855526) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 8264898033328603856920) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237829) (lf 98961281581108) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986896951) (lf 8707529810309797806088) (lf 7986896951) (lf 7986896951))) (node (node (lf 499725) (lf 954870335466537012) (lf 1071975471724216388) (lf 499725)) (node (lf 94298575369917379513745432) (lf 954846691403137048) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056413) (lf 963875879145553984) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 9076870015751124008968) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 1153049057485979662) (lf 4765048839)) (node (lf 57727112224777) (lf 123152819290179) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 810742496161595436) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1130512367651176462) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401546) (lf 756694357259911184) (lf 8707908120375079010326) (lf 918828891648401546)) (node (lf 131403384938639) (lf 819734302253563920) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 864786791201767470) (lf 15906611405) (lf 15906611405)) (node (lf 7584211023) (lf 1130534361642156102) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777027746147745798) (lf 918826693899681832) (lf 140751985229862) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 783709902878392344) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 9298113875234985246772) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852597305) (lf 8781388844198808289288) (lf 7852597305) (lf 7852597305))) (node (node (lf 6510092305) (lf 1008906383028650038) (lf 1062968272603676742) (lf 6510092305)) (node (lf 499763) (lf 9297933724652820332584) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 123151745400904) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 972867688861040652) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1153030365653811212) (lf 1335429)) (node (lf 125906229469349) (lf 1008913531800387648) (lf 1108013066178445416) (lf 125906229469349)) (node (lf 4094074925) (lf 7896026211044618059816) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 116555749425230) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 972878684514353172) (lf 79791760605869319544422404)) (node (lf 1044936279962468488) (lf 6420223621556246741008) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 56630151028807) (lf 9298023798844391161900) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 1130512368188047382) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973577) (lf 79172353941520) (lf 8707745998485074772004) (lf 1140973577)) (node (lf 4362444817) (lf 1134986279256653840) (lf 4362444817) (lf 4362444817)) (node (lf 15034056848) (lf 963865983540903982) (lf 15034056848) (lf 15034056848)) (node (lf 16577880275) (lf 1130538762373087342) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 1008913530458210348) (lf 8781541992974418231352) (lf 1253401)) (node (lf 135801968418983) (lf 7896026202248525037592) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 918834387058524214) (lf 135804653068487) (lf 135804653068487)) (node (lf 9335178535360133824700) (lf 972885280778911752) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 9076870017950147264524) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 112155421147203) (lf 1153055660595642472) (lf 88859811120685952352403462)) (node (lf 532543) (lf 7896125290236420390952) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1130485978969063432) (lf 1925351) (lf 1925351))) (node (node (lf 2885804043) (lf 3457393) (lf 8707908119275567382548) (lf 2885804043)) (node (lf 4094009381) (lf 7527046280379342618640) (lf 4094009381) (lf 4094009381)) (node (lf 1477220814650114056) (lf 94565516820524) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449976939) (lf 1130511269750145062) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 107212584845336) (lf 9076843009546522525732) (lf 14161191059)) (node (lf 12148170899) (lf 9298122862643030704144) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 819754093462863924) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 7231763262812585050120) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119309428007063) (lf 95668451278894) (lf 9076870042139403075640) (lf 119309428007063)) (node (lf 4362543159) (lf 1134990677303164952) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687640) (lf 954868679756546112) (lf 123159866687640) (lf 123159866687640)) (node (lf 3219847) (lf 1098997065461956616) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 9076626824669780443150) (lf 13221798021)) (node (lf 57727112241189) (lf 963886874261880899) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 7084333445201925619756) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1130504670935449612) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167751181) (lf 3473789) (lf 1153012774138593302) (lf 5167751181)) (node (lf 1062952877763625100) (lf 9297942718657935556624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285601153036) (lf 810743597954924590) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127639725) (lf 140754334187576) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136316053) (lf 1134990677303123992) (lf 8707745999584586399782) (lf 117110136316053)) (node (lf 134702591025331) (lf 6715389545532692463640) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 1135006070465953844) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896983) (lf 6789077433839769534472) (lf 7986896983) (lf 7986896983))) (node (node (lf 12751913102) (lf 98966986162228) (lf 8707908145663846449220) (lf 12751913102)) (node (lf 106115288719529) (lf 1008889886931681304) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 7896161332227578953792) (lf 1728715) (lf 1728715)) (node (lf 3391755) (lf 1153056753664835592) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 1153052356020912142) (lf 13355786375)) (node (lf 57728185999369) (lf 138549404860528) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 810742498443296812) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1130538755930636302) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863553039) (lf 819744752043212816) (lf 1153056754604359702) (lf 43433863553039)) (node (lf 1071961176664260750) (lf 819734304535265296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 864786793483468846) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 138004280311912) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615582834835) (lf 1008898686447255592) (lf 1153049059096592422) (lf 100615582834835)) (node (lf 31339772698647) (lf 8264925054926368129048) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 9298167918430513791028) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105719864) (lf 7231871349203642138632) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 352291) (lf 107214598438966) (lf 140751985492038) (lf 352291)) (node (lf 1564861) (lf 783718698971414568) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1135023662652096584) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 8560036924712169029644) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1098997065730392076) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1135012670153392192) (lf 1108015265201700972) (lf 6641602578041397330052)) (node (lf 8389107757) (lf 7527136365566029725736) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 138546787516494) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 92918464454791) (lf 3309923) (lf 9076626827968315326484) (lf 92918464454791)) (node (lf 3154468875) (lf 756683907067609104) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821735768159698950) (lf 1008900880974020652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 1130538756467507222) (lf 7584161893) (lf 7584161893))) (node (node (lf 1140957193) (lf 1134986279256612880) (lf 8781541981979301953572) (lf 1140957193)) (node (lf 7583834153) (lf 918813496337596432) (lf 7583834153) (lf 7583834153)) (node (lf 5839167571) (lf 7896161322331974303790) (lf 5839167571) (lf 5839167571)) (node (lf 7852679253) (lf 140754334695542) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677910025) (lf 1135014320024813612) (lf 1062968271664152632) (lf 1677910025)) (node (lf 9076653869361651925158) (lf 7527136356769936703512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 100063074959414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 9076680864566774104072) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 7231799294908138962958) (lf 2483200005)) (node (lf 127004935774343) (lf 112157702848579) (lf 9076897092324469669996) (lf 127004935774343)) (node (lf 12953575607) (lf 1008898681950814248) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1130511267736879112) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3375481) (lf 9003074038853966594068) (lf 13624254603)) (node (lf 59926403915789) (lf 8264916043329066860560) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 8265105209906579554348) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 1130534359494672422) (lf 15906726059) (lf 15906726059))) (node (node (lf 945853788350218387) (lf 954852741401444376) (lf 9076861023945032040484) (lf 945853788350218387)) (node (lf 8929043885775664726162) (lf 6420223625954293252120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726246480931749908) (lf 864790089333997620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134705544077493) (lf 1152999579059339272) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007049) (lf 1135002771931029550) (lf 1153056756886061112) (lf 119309428007049)) (node (lf 35737953542185) (lf 8265060162915189489688) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 1135012667535720512) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 8781695088973470040072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 972886380693209102) (lf 1543577607)) (node (lf 31338833174537) (lf 1135023665269669972) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922748) (lf 7822203208151649861676) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 1130531059214909452) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835723) (lf 3383707) (lf 9076680872263355498518) (lf 112711552835723)) (node (lf 3154436111) (lf 810727102998806544) (lf 3154436111) (lf 3154436111)) (node (lf 15906480331) (lf 819750794927980590) (lf 15906480331) (lf 15906480331)) (node (lf 1135037413930598604) (lf 1130533261996294212) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 954862087250813074) (lf 783718705078321192) (lf 8707755006783841157158) (lf 954862087250813074)) (node (lf 134702591025317) (lf 774702704026288152) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 9298077846437966217268) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928259766) (lf 1153003977105915912) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 122058542596238) (lf 864791188510081078) (lf 8781713136357328388164) (lf 122058542596238)) (node (lf 106115288703129) (lf 6715389554328785485864) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 6789068428839538032652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 1153003977911222292) (lf 11208417415)) (node (lf 128104447402149) (lf 6420151563962208682000) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 7822239236948668891180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1130504671472320532) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105863934074886) (lf 864770297789153296) (lf 8707610890496253411364) (lf 9961593105863934074886)) (node (lf 4362461229) (lf 864770298527350800) (lf 4362461229) (lf 4362461229)) (node (lf 61029271330887) (lf 954858784151896110) (lf 61029271330887) (lf 61029271330887)) (node (lf 131407344877742) (lf 138005219836022) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14429659287) (lf 1134999476013858856) (lf 1153051258119880742) (lf 14429659287)) (node (lf 34638307581975) (lf 7084360455804573614104) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248573974) (lf 864791189248278582) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056427) (lf 8707610875103090622472) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 918839888039215168) (lf 1153049061244076102) (lf 1400995)) (node (lf 1564851) (lf 9297942731852075089960) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1135030259721961544) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 972878683977482252) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 9003056020057410568204) (lf 1597579)) (node (lf 8412526040113556504708) (lf 116553870278723) (lf 140753462034542) (lf 8412526040113556504708)) (node (lf 16980123837) (lf 8265006128515753967656) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1135023662652325972) (lf 843877) (lf 843877))) (node (node (lf 92919001325701) (lf 3228009) (lf 8707754996888236507156) (lf 92919001325701)) (node (lf 15772000427) (lf 8264898028930557345808) (lf 15772000427) (lf 15772000427)) (node (lf 126457193447558) (lf 7822338316140471222316) (lf 126457193447558) (lf 126457193447558)) (node (lf 7047028777) (lf 1130512369127571492) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956877) (lf 783715955561054232) (lf 1062968270321975332) (lf 9731956877)) (node (lf 11216124835161132335144) (lf 1008885487811280912) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16309199059) (lf 963865985285799982) (lf 16309199059) (lf 16309199059)) (node (lf 8389566517) (lf 972854494452875272) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 107214061240366) (lf 140751985377336) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 8265006119719660945432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 8265105215404137693238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042624) (lf 8707754990291166740488) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 7231862345302922264590) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 117653516173379) (lf 1153056760509939822) (lf 8486322024707362447522)) (node (lf 1564855) (lf 8265105207707556298792) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 1130533257969762312) (lf 1990819) (lf 1990819))) (node (node (lf 909820592747806859) (lf 3506553) (lf 9076870022348193775636) (lf 909820592747806859)) (node (lf 130304812884133) (lf 6715398548333900709904) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 9298167914032467279916) (lf 15772246155) (lf 15772246155)) (node (lf 62129722712141) (lf 1130511270958104632) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46732801155093) (lf 963877532842246168) (lf 1153055656032239652) (lf 46732801155093)) (node (lf 64325255864357) (lf 756688305114120216) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 8265006135112823734324) (lf 119311307530389) (lf 119311307530389)) (node (lf 1103514964915290292) (lf 6789068426640514777096) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972878684850667656) (lf 107214463893556) (lf 9076689904751377694788) (lf 972878684850667656)) (node (lf 3825639449) (lf 1008889885857792024) (lf 3825639449) (lf 3825639449)) (node (lf 1558297154291384394) (lf 8265060184905422045248) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3547567) (lf 9003074032256896827400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 1062968268845580302) (lf 2617368583)) (node (lf 2751766537) (lf 117655261069379) (lf 2751766537) (lf 2751766537)) (node (lf 565315) (lf 9297942734051098345516) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 140754333827084) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3506559) (lf 1044953870872936470) (lf 112711552835717)) (node (lf 61026049777679) (lf 810727105280507920) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 819750797209681966) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 140754334285892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1062968270456193062) (lf 1237015)) (node (lf 134702322458773) (lf 9297933715856727310360) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 1135006070466002996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1112522164304265398) (lf 7305649318299359805448) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 532497) (lf 954863182198366262) (lf 1153052359644790852) (lf 532497)) (node (lf 864792845495992472) (lf 774711500119310376) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794717) (lf 9298167925027583557696) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 9076464693983683182604) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3440987) (lf 9002749779680795328532) (lf 1122313)) (node (lf 101716168319113) (lf 684626313029550096) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747289221) (lf 9297978762848117375020) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 1130531059751780372) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387271) (lf 79170072240144) (lf 1153012775078117412) (lf 96216999387271)) (node (lf 3154452497) (lf 864770300809052176) (lf 3154452497) (lf 3154452497)) (node (lf 12322848423038629232654) (lf 1135002771931070510) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856946281) (lf 1130537662458789992) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 878300894926897196) (lf 1153055656166457382) (lf 12282159251)) (node (lf 93696104703966975552176150) (lf 7896017195049270280216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 864791191529979958) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585662906428) (lf 1153012773199069192) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 88253503491431971867082756) (lf 107215269249088) (lf 1153051260267364422) (lf 88253503491431971867082756)) (node (lf 2056371) (lf 7822230227550390878248) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 112157702864972) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 1153022669072302092) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p40112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d5613f82c4a6a70b4437c4b2996522b8438e8ad896531c7c3918b28a6a302343fac7f5269f23143e24813916a204a9a6c6a104561bec44d480f9186203a9a5c4610926023442088c30f85235646a88d710cd3df612a826d1ef94d2614d82e8a60f10749834bff8e3a2ffa9a3c531119a21ae45e886aa68b119c02184868e1f19043ba870f0ba94d0e33e86a4a6830ed41e18d72840f07ac92c8206a67f2d2434f8baca67b233445dc76d0f731ee445d533b88be11da99cc7f3266f230c420533586e2302a999c1eb04054cc60ef81d917414cbe0ed8afea65b01ac0515071833a065c0d19070a6570ba437b53298cfa1a8a991c77526454c9e586869f15414c963ea87f6a6471c342ea53218e6a1e2a075c12b02a9039e073800b01d549a621f92688e571cc439586408b6f1d243c844d3882e1b2c3c044cd899a16dc269531f8bb2183a3c6c1d903be2e7a22dc5f70f1905763b9878b0f1a1c2c32f864082af055c006815c88b307cc020866706ae09fc10e40ab88b60fbc22c40a981560024054531d809a120a3d7c525004600542cc85970d16127a3d6c0070f5e1eb298dc6b90981128e03c84a2a633493c44444a388d2164c34584a2a62f196c24053158cba09dc353531383ea0e2413d8242a623192c10152fb88d24bea987c5830941154e2a085530ba94bfe1c992fe866b0cd4201530d8eca4592985c12b0319209e4558826893b11a424e53098a3a1752983c29b0589229e46188a6a60b39b42ea53038cd2013c242483d910e20f2980c8c50fe94bfe385875a893b161424e52fd8d024bca97dc58509414be609587fd80960d7c0ac47b78f6e1ff297bc0bf00494bd6234849ca5e711a424f52f18d0e1a3c17552e988d24ba2977c20b0049496e2f585df197d218e92d8862a5db1acc37952eb9036231a974c68f093d4b9e3468242a5cb07d412252e3828e053401252e184160b1296fc6370e754b7614d82eea5b717cc2ad52d988d2128a96bc4690d1e128a96ac1f50d1e09123eac8b50fa9217620f84569037235c42e47db91561f6a3dfc7bf10354b4e3b9878ca5a3231441c52cf8d1e090a438c8d710e14b363f1888a8f771eec43152cb9192222a964c87111ae231a43cc89110f149763dc8874904721e44488822a4b320f444387fa992717dc2784ac3883a4a7a3f2c819117a1f9247cc839118a22723e0c50924b223e43e0925d0f36324c561831906262fbc628841d08a207641ed8b66992710d4374830706022c145878a970c0a4914649525da4ae497457952578636495a963c42f086a338a3e0cb0d1bd233f40778605086a1bbc3cb88d511ba1f043dd88c710c6140c2db92c7060636d2963c79b1bf24b146a6924505fe30aa962c71f08261dfa961c6b30db14b0640c88bd11994afe3dc882106f94af634286f2a5770a6c17552b98cfe1a8a95bc6590e7627ce31886a28d5b18943ab46ab8d56189435648f993e61e6c92c85090c36184c2f788f8a56b18c431b86f2a567189431386f2a4ab181492a52b18f7a2342957c6850ead2c2633e86aa944f054495748f991f2289c5148b0d1bd237e40ec860508322eb493481d303aa040c9448d89161205b42198795004a23543e088c724da4a44389871d1a9a37b40a792af88fe158a457c7bb115d49f620a927ca4e30ea493852ad8c064aae3ca92a9a49e231a649c79715aa2ea646c88c9252123e60e981d502064a2407688f903b20c641898ba9118e1f0446a8c9316124a92649cc93184a4a8c5d252a58c0a1b9c3c84ba997524a949488c2d2546326a953c41d08a14a462089290a54b49d46318bfb25471074946c3db08a149d61eb924297532ebc59f841924da491438f8b7896131d243a58b09171205dc6c24b09a4d206245d448f9960a2c3c30286e711f21e443a4874b1612062457248f9883223e447d88d524921f0435e86c7118e2ab4936841d253e1c4c38e84e501be2c1c2ac8521004927ce92c85090c261e7c4f9927503be2b945868b0503a610cc3a583af0c0a1b9c0af879711b61ee4410928f252e4a3493b49f395e636d40e981d502064a244f952a183ee07e420149f393ea27cc3b983131902109436a829b058e4a7c20180470262009294fc29b05954a763ff88c3106d49de93b8b0d061e326294dc4bd0ba94a661f982eaa52f0c5c18a8b0ca52b1dcc21286d50f1d4a4e3e0881d06f94a462f5871f0efd4a3e2159270a51b142456a928d152d1f8e46587e2a51b108414d8209251613a4163528b841210841625289820a0752943c13303a5205e4658816a50b11ac23685d4a5070ca41a352818a2e14d293fc5170ae549f62f586c70f0149ee196927985361084201527786220c6c5565275a4d249ce0ed81df14fd49c6194837ca4df0f4c0df526d8bd61dfa935c14f038149a60ba81d2a4cf196435152658cca121a931c7f30df7230c3ff46f98df218bc37d52598a1210ec92c926303be36d2931c5090876496418d925ea4c31ba43a5879291271b9c302874b0f211eae3d588930c45497e220925d860e338a92dc8b111b949665868af30882495e1828ac2901b22c440652558dce1e5a929c12b0049494628e855c9193232c464524f91ae2352926c45124970fc41cb524991aa23743e087bb118e218c3c092478b6e140a922c3d52487106c22847e988420b1a3dec7bd0fd1) (q (ReplayFast.packedGroup 6 0x9160fa8244a75f07cc9d742038c9e080a9abc46d26ad4dbe033936ea63711ac98d445b8ee6116a98ec467263951de21c92a6893b01e424e531788ce4c5a97dc07925f54c563419314854b07dc152424183ea090211fc1f5047d130623584c0843f07cc10f421d83e6087210cc1f30431086e0f9821a847b07d411e448388ce120a244c46709111e2e3b9878a8f131dcc3c4433783f20cda293c46d0a4d085e0f982168f1f1dcc3c7526d883249b2242c467090912062338480a5cf01dc973531380ee4c4a96ac07b25a94c0e2339302a52b17dc94a547589ca1212a39c3e108360f8aa38c0250c660902a37c2e70df151b628e8594a8d705b401242cf81f20092164c2c907e60b3a417c5bf07da20bc441449384aa124aa34c06f28831a1c97952e980de4ba21cec4690b060e72a03c6b30dad4ff63309406a4f710f493d482f912220ba9a6c33902b12316036827927f92026419880890eb09aca204841807e03aa41cc383080514b63428754892707b4249452b8172041a249c2d90e064d3223bc03908c2200440488c5106620e4424847688f300e4230889d113623144618839108211de23b8479092a124c296852b0c0212cc2df88750ae5519e0058106a5cf07d41c992e6a8cb07d412281cea8c71f7444d546186e615b46c2545f83ea0e2c346823ea7fb07d49fe53b58d164ed2434c8cb10d1517699185d50266149aa2dc07b25ad4eae09785d48aab15549d5545988be11e2116c1ed0459515e2118402a7d707b4a1182df27d54e4603b81f507264e42a2ac04d00494f760f693dc90ff153c0da85ac90eb21d445e887ea8a702dc2ea545180ea4b62a27c6490cda513638186a0a897045c04653fd8d1a4ff23e7c5030162217c46587cea8931a343aa54478d6a1752a22c04d01d5510e08d808ca8831c14350542f836250baa02d3590115163e2c79404a87f202431188331131503e03c940ea87b065c045453f8a7e17529dfc063277d50ee2f9855ca8731a0424fc46900de127aa1bc46900f6127a3ebc8c30fad22a645a88a88d9b0ad432684c70d9950d60ce808aa77b016c0c98129277950ce3ff8320a77b0de42b693bd27dd203e0f6880ea86306cca17c03f014d50b62a685aca7e3196c9f8542b800a0592191c44b06454fc62a793f09053235c41483eca85307b408882d700024d64113542788420da29f6c1ed04a64fb2a12c11b0001508e33984fb26d9508601f80a2a83f1c2c3ab52cf83ea4b3a2b1c1a5014d157e2af85c30ac5507620e82c48fb322d43ec80f2890f119c243541b81ea4f1442254198cfe1a92407c22b06461ffe40787fea82f05f43aa541587e60ba2a09c437072a0fc422854118d0609f4a0047dd91861f72310c6210c3e0dbc116540788ce501a049c1ed01251b3635786cc82d304a40b4540f8d024beaa06c3850805502e1688106a81311841bc93d127de4f869f08846a80f0124277848489db13b426e85d4a80b16242ea530f8b0e06321c8c4690cfe4c3a1c7c38f0722100a44ac8c5112a188a121c1f50485500e34094018cb61aa29ffc01b01d14dde0f68059012719e49bb40918d661b6a000c0910002024a9fec38b04854fee22f802f08f14c2e0d3930aa7f319f437b53f188ce4fc22cec59d0dad4fde1518402a69f4d3c41c53f583da19e41bc822ca7e71c2c3aa53f1809a121a9f7c1ed0cf608b2989c68326254fb616b822aa7d7211c9f0822aa7d3002400c86650a9a121a9f3c8410336230c3e1808ea7cb4b4442153e38aa20d640ac53bb83da06641b7825902ca4eec11653e1910e201a9efc6850ebe18dc37e45818b0215f42ea53dd85b208aa2cec6370e71166e2cd85c90b394f6e03d92e8a7b3168c9ebc51d0b314f56332854d268949962339264a7a70de49e053d18cee15b424a47cb910e1f2a9e7c1ad094301ac053439d8d1601bc250439b87360fdc1ce53cd80ba059a9e5c6590d514f060f693c0a79307b416b822b01e64f1e40193c5916a1f629e1c1ed04ae08ac9ac808ea78319c4031822c893711a424d53bf83da04a40ca836f045a4ef60b493bb900a1f7e45587dea7730a14054436b80ea127a1b3c36b07e20d9a967c07b259d4ede0bb860b0b314ed62c1849aa767196c351474383e6011c10b473d8256054a370c7430c521cf236ec6e10c4e1b729d8c71f0e4637529d7c669043d4eb61c9838d05114eae2a185d4a7531acc37a53a78e161cea9d2c6650e754e8e1f793a18c120752122c43f088209129cfc43d07294e7631286270de94e6e42988cb10bd405e80b87672021080e0f58033056e080a9ccc12b016600923aec7730f411d663ac86310eb94e5e36a879ca72b07640f08bcea50f4a1c2ea539383ea4e463468244a71f10e496e538d87f20b1a9c5c3f307f2115a9c4c8e110630fb441a8830a70f0df49c2c8db104322f441053838eae1d541c98596a7030e342cb478d83c21e329bfc0b301c54df60fb829d00494d2e02d934aa6f749141ed8152a6f319f4379537786e208b29bac43908a14dce16886f6a6e3005c320536f8cf64db62308492a6d7119c242800b09814886910876723394da634386f2a6cf11840338494a6cb01640338fa2916722ac4595363865a100a9b0c76323294d7e0268154a6bb07d43448640a6b707b40cb8379011608b49acc6fb0f854d5e099857d0a4d) (ReplayFast.packedGroup 6 0x1e497e54f98d020daaa7bc653040953d619683988fb71f6c0a154c18ff23f04a6084a700924762a79c65b23b153c69ac822aa9df091c35554ed8ff23f040c994eba1da503c90b54e980f64bf2a73c19721d953863478240a8171fe47e0940b04be44daa60c7f91f82129ca6054bb8ff2065c7e0540b8ff23f04a05825322e9502e12387f91f8209b4913865d0d061a923fcd4bb048e502c90b87f9235606dc09180a8a977502c01e92170ff246ac0db94e123fa01bca5d54e1a81600f490b87f9235606dca70866f0cf6489c8ba828529c701b405354e1a816485c3fc91ab29c2489c09193b8a9c3502c01e92170ff246ac0db94e1002601b4034917520d64f8c4009301024602a413f913729c612948ec84e5090603942a782a7217200dc44354e3a42e5384036917500d241ac9f18807108e014c3fc91ab036e12542b294a90b5d5386a05803d242e1fe48d581b72977048c051540ba976091c3fc91ab04f245d4a0590ed00c60a14913867104fe44dc81480330562221c3f986fb290a41ac034822b05a2485c0db94678242519c05154bba052485c3fc91ab036e02a4084812120d602b4a5d806f00da47f48ba867b11860954a6bc6ab244d52ee3fc91ab297640a2a05d029281601ac3fc91ab297750bca5d540b8ff246ac123827f050a09e489b922722ea192c33894df0fe61bec9f1906b242e0484a05849d23f94ba60d6932c8ff3538c91994e129ae45d412892e90ff21aac28881090246048404b902920d64bf4056805f23fa13ec9b054e3a9c2535c8ba825125d21fe433e86ab0a221a8c14181230242190c89b902920d6537c02f926329095386a549216a9af5384974d217244e1d9c91b93d523b24ba48fe84a529ad4ba6a7192e922e9535ea71917500da489c91d92170c361d9c91b93d523b2535c1358511024640a401a850b09864cec41f87b729be070c89b90b904ea50c247cd33b11f21a82a71d22729c648ec90b861b0ece48dc9ea91d929ae09ac0848123024240a4835803527c6112c400880f25a21a6499d94e58986142aa71d23b242e186c28847f98ff2489c336866f246651a48fe47f98ff245d4a70c27d0d551fe633d87f8a9bf00cc1589332a9bb010414193cea817019c0359217035a028c0058027008200f489b902905624ccca0587f2a9b7018c1b7822ca9b316149f654d7a42e192432391d927aa48daa6ac6670439534e2e08598a9a3189497954cf88424a7aa66c14f24a1532e0b88136a99301ac0d580a6a98f10e4922542ba6022274350405d80ba1f5c3ee942b01e5531614280a6a987019c33d93dc901f017c16b8671101d53068ec865b115552fe32a933324b25162a5ec119155952ee0e190b8a9731a0c32e94b78486090410e927b043552d6334821ca967107422894b187f20b2aa57c669043552b602082168ff350e48fe47db8fb61fe2a55c043014952a630d923aa94f1d9c91b534d80765164102852926995296338825b0455528e33d806728171beca05822aa9430b9c34492e4a6230b9c988454b887e0e6229fc54b0a7d527e094819502c95276294833902ad4bfe34692fe857b0f4422840b5857a1adc05a549b886e114aa0dc06128460b6ca0d42a385461902a4cc1370049525e31786d6816b02d415240f780ba03daa4ac43b08ad524e2ac8158a9231f5c079482f8cae1a920e3c1c7039220baa47d2b50ebd52362f88788870b0e140c6548b8bda156aa44c149026d521e3289458a90b0b5c115548387de0e7aa40c0430cb612129b0c2d726c151fe0e7843f088208f2a3ec43b039d51ee33f93f2a8eb2b5c1dd8af6a8bb0ccc09b5321a642440c12a90f0a7cb4f9424a52f783a2172497b54298c120742a04c55724c94fb603792f4a5ef073c0e883f707f2172c09b92f6a7d712f405f531b9d3e175226ec0b709ba4c6a9f1c05f05ae19c411553e18c921a829e8d3e127dd4f2632b86a2a6b74d6c9b753c78cc212129e1d2b326514eee95a852ca70710fc9d0536181ea4f1c115535b90922024115532184d6094487a53118d120902003c7db000d4c360f18ba0a51f4a14a2e52898d1a4e0a513c05726b5235e1299428919719c49dd48c380be4f2245ec0592785124e338849290eb191443a48b58ce64faa458d30d228522ae2339474914706d49f146cd8e021b3244cc05927d918860318620912f019ca04489188c24f42447c76126c1221e0f59310910b1dcc99045b78c0616da441c5f3144d08060f5820083ff07ac0ff420583d6081223ac45f08e911ee22f847a91030e8c947422f83da08ba113c1ed044d12562308494845707b4115422983da08a241ac4412511125e2308496904b20d441247eb906a1faa415c89110552196448888e90b322444324833912221623e6c8330f991ed644387b4908f221c42340b1916202c242bc8b110ad213e458884e909b22f44264819917a2062358c8cb0d611f4646587d08f67232c3d948539196214a416c8d71059207646b881c8fe322ac3f847ef916a1fba3d4c8c30f511ac645186b08c472264311487d912e188a2dfc8850b7d21ee44085be905b21ec2df482b910616fa3e8c87d0b7d0fb641683ec8f6720ac1f640b18fa202c2003c7b3000d1ec63d880068f531ea400347b58f6a001aa3cc6870935508e0309422a77306dc9dc53ef80ce4fba1b5c46906d5))) (q (ReplayFast.packedGroup 6 0x204c1905425854a100a9eec7f91f82129ca7986a6a46750dc8fe47db805e023a27bc0f7242e1bdc2a881678c6e189c39f40f7a466502c07b922702ce40a427b87db226e4dae325866d0e0650aca6f47dba46603dc9138703242e1f6c3e588a126d51f6e3ed90ed0ff23f049ee805900b645d48fe868f25f6485a9eec4f70ff23f040b390290052502ca2547db89ee1fe47e08167205200a4a05805725ae485c3e588a10fb644dc07b922724661c0c9b5c4f7246603dc913866d28161a849f086430c8e476491b854d26c3013c24352d7832e023a3edc7f91f82059c814811501ee489c32587f91f82015c27b8167205200a4a05808d0f8a151e98094de89ef03dc91387db21da13dc89b864b0a8d13de3fc8fc10fb643b402b8167205203dc91384a923fa485c25591d9023200a4a058f090cd24c0c02784d509c2121c23c854f2172064c04592f50f861bec27b47db81ee489c3fc8fc1095247f424e92168a8f059c81487f91f820464014940b00ae50f43fc8fc101ee489c25591d9242e12a48fe8167205200a4a058f090f8a1f0c98086fb040a13dc3ed854708f2135497986250c5e4daa2a3c4e10a8e120498e866521720d0491b44f781ee489c91987f91f8201ec03a84f68fb71fe47e080f7244e12a497a91fc89ef45d427b906a88f315fc2bd85d482cf03dc913940b0ff23f040b384a9095647f490b91d90092139445593030906190c3128665226e14a42a792fb246e00b485c90ed0682064c094816b8fb608120b3d23301ee489c336940b0ff23f040b391370c9605ac38186a111421f2ca12416b88f247f43fc8fc1032e485c24e90ec82cf4d84a0587f91f82059c835805502d6043c046416ba46603dc913866d28161f2c450870327c21a848ec86431155059e0b590b9008e07cc9b0847923fa11a407b922728161fe47e080b300ea0094093811f286a4b5c04787c30df61f749ee85650302059c87652d78ff23f0402b805921da45d40c092d6a86b1fe40ce8fc082d750d4835811f0ff23f04023847923fa11a40f9943520d601d40598025025643b402b9361281652a404687c30fba1bec09380f7244e041c9ee82d10aca059ca52816b033645d41b691ab04e64b3a9eec0750ff23f0408392d905a21a3c9ee54a98ff2046c7e05435808e4d843fc8fc100aa48cc07b92270cda502c38182db022202343e387cb1026228419093e10d420a9c8ec8647275e0d7c91b44f785be529223cd23301ee489c336940b0ff23f0423c810909ee4d849a544f789f6047c83544798ff23f0402d923301ee489c336940b09ee009c024804523b242e432494350d4222843e584790326023aa1ac0f7244e1c0c91953dda94a45d227bc7f91f8248cc07b92270cda502c27b906b09f64d84087934a89ef1fe47e084f7005e52a227bd2330ff23f0402d80f7244e19b49ee936d09ee13cc24a80c1281650d485c819d011e1f1496894b929534764272937ea86b48cc07b92270cda1fe47e0805b27ba12542b2936d09ee13cc060940b286a485c2a8940923b252e441f87cd011e063ca5485aaa9731924a5c5435a4661fe47e0805b01ee489c33693dd26da13dc2798495242e03dc91392370c8e0304a1a889d25a252e48ec94c189ca51362a7931ca86b03dc91392370c8e48cc336940b28994f763fc8fc100b6502c42487cd28864d863fc8fc1005a00bc89b91d917b719a445540f78ff23f0408d80f68dcb196c45540f781ee502c91987f91f823c249ee91fd00b62f6ca6084a72052485c8ec802927e242e4a1a87c50f864c0437d867522ea1a0c03986e5226e0ac4a6f81ff0ca60cf491b9361235550d69f890b90ff23f04814802928692f6e91993dd23fa19cc3fc8fc100b6502ca7391d90cb62f6c8ba82d90456201c3e588ab011a00a48144bdba9ce47649ee91fd0ff23f0402d80f728163c240398bdb0dcb013c3724bdb8cb622ac81487f91f8244dc016808d0f8a4c0416482b129be07fc5ed865304f648dc8d5833d217253a602694089157012445554e7a4664f748fe86730ff23f0402d940b005e4d2c04684f309ee1f143e192d126021bec99b8675092a45d498a91370caa537ca5cd4592676178428b84cf10f7215c43d53dda9f203da9b0c27b27951b9613b94b88ceb19d49ee40f7a4661fe47e0906b05b6044437291ab26c21bec3eb950122ea4c4c87680f709f653a29b0c6e5235654143fc8fc102220154a0592330f861f4c046808b2a0e40a405694e7217253b40c991fd21da19cc27d931326c245d2a73d50720521fe47e0950923b2129ca7391fcaa13541432d804d2a06121489b84c305620342a83d4c123fa1fe47e094e7a42e503ca7355058ff23f04013802d005644dc85c950385021974a7ec35504391b963fc8fc129fa40a43728027005a00bc89b91d90cba22aaa74d4e923f91b96a7e90290ff23f04088923300aa502ca7f87c3266e540c37291fcaa075304a1155018cea2262a7bc33f29ed1b96919940b05b61fe47e0811100aa53fc3e187c710260c8c37d86e5290a53a48ba54fd8ff23f04088923305b60154a058029015a53fc3e187d729fa03d2a7fc7f91f820234045819b0342485c87690b9281e4fc48fe84a723b153f63fc8fc102220154a05923309f653f48fe90ed25fa066c03d808b22ea1f0c33a86fb113153f627d91fd29f7) (q (ReplayFast.packedGroup 6 0x9cc8ba5311a8160014039807122ea43b40b093eea477502c3fc94431f8141ae097815286b703cc00287f903f60d6c039828a86b7489c45e91fd06b640a43fc8fc12816016c2548b39805a045c9a894a886b71fe40fd80f3000a03dc059828b05ce0d6a46bc60b03a522f607b868706d600122b5c1150001151e059835b823e041a079d4d70ad60d6c89b864b01e60424288850d0f8248ea079c56b0ff23f041ad9137005a03dc00280f322ea0164a058a97011a047c3e28547205115ae00280f70ff23f043f791fd095215ac91347ef80ea51022b5c0f70cfa4f721adc0f70ff23f042b5835b288247f425487ee86b715ac07b835b288247f21adc0f706b61fbea8792268faf14bca43435b8ff23f0407b800501e645d402c940b06b61f5c3f790b90096539c1aa9237043a191c33491d9005e023c3e292d1242e51640da872316711fbe1ad80f7000a03cc8ba867b0ff23f0402c940b0056023c3e186fb26a608aa3ebc0f7000a03cc8ba867b23561fe47e0835b0fae42e4015935311791f5ea7394a686b71fe47e0835b0c43068c8d5435b8ff23f041ad8355033a42e21adc18f297643b41ad861fa86a42e21adc56b03e60014025812b06b6087410b862b004a4df405982ca8ad71fe47e0800500e243b40cb87f91f82001403a91fd2a26489c254940b0ad603f454b456b81ee0014079917500ea47f433d87f91f820164a05807121da544c91384a90c3e201c11593ef08c207b407686e3184a188404787c50f864cdc24a856b02c61eb425c8297022a1f3a310c7f909ea3f0230fd40b0ff23f043e5808f09eb00bc01494b923b103ce0399310800b1fe47e084f522ea53ac002824d2a06012c89b400581e653aca8280050ff23f048358055281247640179515011a1f0c37d84f522ea521407980050ff23f048358055281247640179515011a1f1498092d129d613d48ba861f0cf619c48fe922729fe44dca6f9029008a4d3400a92fc81e71fe47e091ab03461f5c079800520d60154a0491d9005e545404687c70fde18841d781e88faf00143fc8fc120d6015427a88d722e9188630687a5247503ce8d587f91f82110c002906b00aa50248ec802f2a2a02343e488270f8a4b44a7584f522ea03cc3eb92370ca2516490b81a921da1c8c31047d7888600143fc8fc120d60154a0491d9005e545404687c7102653ac27a91750fae4f3489b804b0cce087c15394eca79b00143fc8fc120d60154a0491d9005e545404687c5279a4c0499982a70fae1fe47e0940923b200bc002906b00aa545404687c525a24f3499d84c329d653cca4e80cf02b64ffc81447d7a79a00143fc8fc120d60154a0491d9005e545404687c5260253ac19c87d6a93b1fe47e0940923b200bc002906b00aa545404687c525a24cec98094eb0096011489b9029019e4cca9e6c0050ff23f048358055281247640179515011a1f0c37d84f522ea187ca4247d7840a0d7c89b40f3800a1fe47e0906b00aa50248ec802f2a2a02343e2930125a253ac079804b226e1954a2c949d040903ce00287f91f8241ac02a940923b200bca8a808d0f92209c3e2930125a253ac27a917501e60ce431090ed025603ac9a68529226e51641af8651246d18860cd836f078d03ce00287f91f8241ac02a940923b200bca8a808d0f861bec3e292d129d613d48ba81570e7a14a4876862128b1001683587f91f82043c07b87f91f8250248ec84ab244e19f425391fd0936159490b940f21da13d48ba906b00aa53043e187d70fba065c9e6800505ae03caa60d40923b21fe47e084a723fa485c2559227281e43b4017906b00aa50f2a04d4eb281240a4a609216aa0753ac27a91750ff23f04126825704b644dc8d59503244d502690b9517244e53ac0269409246e191c27a91750ce21fe47e0825b20d6153c2438669226e54744008898aa3b1fe47e08029260253dc10291ab0672546e0da8156aa2f53aca85d3f1242d53b616b831ca9d742e43fc8fc129da46ac0d084f522ea095c015906b00aa044416b950b0116489c3e186fb290a089c33d836f29d647f2a76d0b929da542c9135515aa2e41aa9b0c66926c1542e27a91750ff23f0412d802b20d6015407b811127c6201c3e5808b011a064c25490ed242e47f434392faa9db1fe47e0802b09ea45d4835805501ee19f4a8a9137049a542ca7691fd0cf60444a4288070f960234a8cc4a727664762a85c7f91f82545489b802b20d60154088950b246e196499480f6aa2f1fe40878fc0aa2b0a04a89c65d268603daa85c25f0ca60d0404587f5040953fe025950289eb13d491394ff2356542613d86aaa9ff13d491387f91f8209a4a849137005a41ac02a811129fe1f1498094f72a1648da9a6c6552699544630581d4aa1313d4913950901ed543e32e9342aa1b002410e550b8cb203dc34486a2aa13197413b9342aa0f01140ad5505836a485aa80c0770712090a1adc04b06b61cf2a79c551242d539e025866706be0872919c68928c913d607b868909ea48ca27cc049090513d690b84f509f24762a5ccbdb205113e63fc923b0c36142c28884e5024913d690b866f0ff23f04254826d20d6044402a802f0c9202349a587c50f8613d427c92d1266e4cec24a84c32972030491d861b024a143a2c8c59125b152a632594de891319a40278488a86f4b642c29216a857) (ReplayFast.packedGroup 6 0xdd646687b90ee1073626085d48173187c2a384370a12047c09083ed0f86186c3cd86190c26073420e845107a20f3c3ee8375019a02e460287cf1e9a3c247a8c1c321493d3698186611e8b0b1414f86d69e13157c3fc8c31027a11c4855871d1bf130c66f6869f18791f3e15381570a521ff42ac88270a3a1484162815305360a7c00486f90dae4bd4312824118621f3c6f48d4d1bf23c2467e47cf8df21f3c34f8c3918922fd4784c71f0dde486a618d15d223a470c7d491e50492129ca5f4c0597062f4c99f871f241922f62ae85590ffb01349e340b985960b2420080b9053e4c0c26085d50ffa209e025906a8ffb1fe426381c3214d1fe60e190988fbb1f1c16582c901720a7c33384c126461cea3e3c65f0e761eb631b86d686eb1eb435e8375175a353409d87c686eb1f3c3e3813902760dd45e9871f203d1eb616582c901720a7c26087ac8f9f30145c180890d3e3ea23e3c5e90822072c3f387eb10ae234c26792910966385a3d6c401250a03f4943937d00961eb45d68d4d1bf204ec38f8fdc8f5b40441bad33f0d3e301409d8fd8839b14242a3811f02420fb43e186130c321e6c30d861f039a0f3c147829104624c0c3d692690f8e3fdc37c82af019e33041ba8c6e8f8f405c0678c6f077e2d723d6c6e10cce087c39d804b0e1a156a30fc4370792490a0e6c7c30f361b7421b92690f8e1eb43e7861f03991f3e61583bd1a991f1e0e684150c3e32623e1c43708ae02ac202841b083a107c1d083d1079e1b743d6c5e9039a187c6158d4d193237e438f813b03fa033c0e587e5069507365ae8bd3267e073230fc61f011230145f28c490e3e04ec06786cb2026409c7ed87a98aa21b8230fc61f06ee033c79186cb0d3e312230fcf211f6a033c0e184c701fa18240e980f91322264c7a28f9102fe51521f6c1210a8e10dc2848de30c3e115c055841b083a0f441e78d55194a2ee461883ed03fa04ec0448f631e8a188602582168c3f14246f181210a8e186c309861f07a20f3c5dc8c3107da02247d4461f9bfe10dc228841b1aaa49a40808bb90df234241df86ef2331151e21b850908ee02ac228861b0f36184c20d841d256e4e8408f85471c16355438f926917720efc8cd4547a56e1b742a38c6f1ae2033c36590128a8f1b742a382af02021be40678cc106eb0dd438f921a8a8f187c08086f924d22f042a38bd28c3f0efc7fb45478e3e409c81686cb06e913de11882e889bb233c42b84b9819e133a23bc3cf0d550fb66f1869f18610dde5f2869f19310dd63778c5c855f32bc0678dfe839b033c365901c838f01e497a416582ca071c03380651e99071e0b28f7100c63d420b2c05700b2016c86541638caa537a093c65d01ef010410d40f380aa044404540b18b861514947400581ee001407981270fde47f4058867b22ea09ec23b40b189ee1ea4310861f01ee00143f791fd02ca049c079940b01da1fe47e081cd21da071c23b827b22ea4b5c0f584610f8a1f0c98086fb266e4ccc9f7936d092a0abc154837706ea058c1f687ad097202c223bc0050ff218840fd80f301ee51bc14341cd81ee00143e387c526024b4423b90b9025613dc3d4862103f6187c0b2812701e6502c3fc8fc11e12071c8148045039a13748ec934d034e05d41e3828689bb011432d84dd0a8d1f1e3d4861f02ca48ea27bc0f7024e19f432186a288ef03dc00287ef23fa03cc09387c7235609ec8ba867b0f52059433e87f91f821f3c0c986a32766190c31391d90dee11dc27b47cf81ee00143f791fd024e1ea430f81650cfa502c3fc8fc1011e1f0c37d84f70dee189c35147c78f52188430f80f702ca049c33e940b0ff23f040d0808f0f8a4c04a7b9267246d1ea607b80050fde47f4093867d0ff254647e04621a26e03dc093865d2651187e09387f91f8200bc01591d92a1642e22b4c07124a5151e2aa848689ef0594a05800501ee0b44173917509eb19ec115435b8e7e1ce41969456838f537c08b935082cb03dc00287f91f82016c3f791fc824f03dc3fc8fc1024e014c02b805900b643b48ba91fd0d1250da093c127117a47f2093c35b226e1fe47e084f50ff23f0491384a90cde0d6c89b80f32816001407b923b0f861f1c37d93370fba204c24a861f09ee057c90b81c7294a45d413983c723560db43b392370cce049c0dc804b06be046c225821f054e0c72093d49f02ca42e40938296878f01cca5042978aa21ff20e3c35b226e1fe47e09227095248ec3e193370cde13dc90b86fb092a187c3e488270fba03cca05800501ee071c8ba8073294209cc1b691ab0ece112c91b83c70672527c0b290b9024e012c2a8815a838f489c33787f91f8212a491d87c3266e125427b85690df64db430084612816001407680f70dc607b49f7843106ea058c3d484b9052e071c25c87ce89ef0014913866f0ff23f04254923b0f864cdc24a856521da502c37d84f722ea4fbc1b680710a8e46ac98590b9038618840c681af242d188681490ed28160014038801b023e528a2a3c7f901e60e8414744f7800a03dc17384f72172001403881c30a8e40a227bc35b226e489c079827323561d9c91b80f7000a0b9c344835f09ed187e2b2835b226e03cc3fc8fc126224f34876861f04e6188230fc7f901e6502c8ba828f27de0db4985861ea79b03cca0587f91f82066c0b091ab27de)))) (q (q (ReplayFast.packedGroup 6 0x35729b6cfd91aa9489e25985eb226e236446492c5244e49b438e8d64a5574aac27e5351a5820d1a618c8d90ef7232496242cf855a1074167949486ef30e43778bf4859f0ddc15680b90a12186c30982cf0ef636246cb8d9d096611c438e8c30a69b1e5c43185029863179c93688cd119e21ac42b85390972132c09c87f88ef70ddc15685090172186c30982cf0ef618143a5913711b2236c46e87b90f7630c27a6c6bd0a2a3d32618c8c910a618141bb84b30a1202e4156861b0c260b3c2f3841924da1f443c0871d0a2a30c280ac43b24e930c66f686bd0a120ab425984b9083a3d34263901502464d3421c9477248a0e84618876ea69b181437c8d190dde13f42538faca02b533c37c8d190dde40527a6c4cb1da603042ea8a45859602f435d84c08ef7179c6f48e0f0e3a11c493688c7119a493c43591370b7214c2167c41d0ef21dec5248a451b2e4d343018e130a3a10ec0e98181059e084406c815105923d342ad534d8832179c89b88d90fc62324913926d0f02131438986bd039604e42af9303267f0da44f6c3fd058d1dee3bd84b30bce181499f89ed0aba157c28a887b097127b64f789ed02a20524167c43b03a64e8403882cea67f179c20e871324da231c467882d10ae145425c855b06b222ee21d84508ef712cc2f3841d0c0a44dc46c8853119212e445d87130ef61af43e885150ab60d641af938d08a112e623784b90d7a132245dc8bb0ab1489e46488530bce106493687d10f021c4c28a86bd0ab212e62379303099603041644377855a02e42848d8f1bc637fc2f584190972489c302874b226e236446d87e311924974936878106ee1c4c35e85590aba4c0c09c82c9265303040e55311855a48ee20e9494a44f0ab420e861b292912e62848dff0172363c70182af8e961c7430284330f2a4aa493642ad81721424156923b0c361e6c30c9227055e363c6ff8ca50866105c3a586050f2a236446484b91c0648de2f1871d0efd12e63028d8f08661d2c3ca88db24ba236446487e3082e378c2f5926d0f021c4c1bb85590aba4c0c0268139090a072c3148625056e1d5c89243778a2a1474702848d0add0abe2f3923706ee1b2c26988c7119e493c42b84b91b2e0abc89b85bb099d12e636585e7096612e21bbc5e718fa32bc25984190c0a1d2c99488d911b623243e887b90efe145438985590aba01340a7848516ba18a431283b50eae1dbc8ce83d506ed48de9888caf1c1e0abc3658417246d4c4698888cf10ae231c92785e70966181499486cb09714ca689b8c7ca623179c2698cb325af1c7493652279c2e382c6fc8da9198212cc30284330e961e5446c885325ae387c2f08471244d4b5e42987e30bd2105406787d10996072c28a92b788de04e42ad52ab90c61e62929c74b247d48ee156841b292948de2f3871d0f06233c42b84cf099a12cc2388de8a44f033c26552178eda47f63dc88daa02f4aa489b48339066237a45dc5150fa120ae28b87990fcf20ac46f42ad8172142415685f10f36107c3c592d30cbe1b6c31b862f0d6a1acc42d88bb0e7e365c6c485f10ee61d5c80f849b1b421d243f348bb855a1e6c20f85090be21e2c969865f0db618dc39f82ad0f3617c480f82ad083e1e6c2f8878b25a6197c28486db0c5e10cc42d849b1176347c65c8e131ad61bbc14a8605081e0ca43a590ec917702e4156841f0f3617c43c592d30cbe142436d862f0c6e1d5c219885b0d661ad438987730c061d4c80b881523fa1f9c6a68c9919fa22ec2078329052a43b69c487988fcf43b43f351fd995e3574207832907520d1c1a281fd187204ec05583db178143b6377848d2401405e3a9860301720ab420f879b0be21e2c969865f0a121b6c31786370eae10cc42d86b50ee6493c3cc88bb202e1f9e3f38d12a02f1d4c3018433249e1e643778caf1aba0a5420790ec917737a43778cfc90b710e422b47e7891a1f9c30891ec8fcf18741a4c53d0ba90ab605c8509202e0d246c78dff1aaa382c30282ac89bb181424687530a2e15ba156c433081e0ca41d4871f226e236440b88c9068a1df415687b28693405c45d84b309ba35c430280b91b5210cc20785e9019e1f9c70f85ed10b6133c265846f06921f840e5813902762f4c2d3855b0a2a14743e88e2511b247663a98794869317b405c8da90866103c194881d105a20a428a82ad0692186c2d385a101562f4c71283a10fcb1d2c0b0837c8693156c2ac81390e26072c3f2834890b717b420780b91b520ca4284885110b620b441487eb0a2a0a540e58d27027204ec5e985a70aba156c33288ab090a026c080812489bb22ec25990170172179c36584dd1a6a181406784cf10a246ae927913689bb105c36585e709661c7c26e8782a2eb181489bc4330e961e52876c329105122ee05c90171c2e179c6ae8d9709a623341d4874b0e3e22ea80fc607203d1f9e2f0840f0fce1b2c392878311a21ef486547e78bc237e423880cf21961f9c26550cb881e178406790b98282072a835c101274140b62d385ed0c3940a61ed80aaa03f168430e5017817214246528c7d195e330463785e71fef18147ecc4330e964aac9624fc182020bba7c8c683047d3dc63dc88cc817310dc05c93a08fcf215c3f34f09a03a048c7da4c058082029a3eec0a102491f3e43c88de8f871a2c24f4547906623421f6c6670431) (q (ReplayFast.packedGroup 6 0x5676333959c8faf00e43eb45918d0e164297fc58725fd4f8e12a93e2a76b11a49da489180ca2242b07c43b2741488627d87010ce60b6c35786f0a33748843b08765233513ae33184eaa95f013ca57555b883e556a093c283024d4ebe02793aeac1b1dcc26a85d4ac1710ecac456098c12169c30e5607a6064ff416256058846053c39a8364a73f08c49cf51d98c064762b01ce550ba900c61fc83ef058d001e0568031000d13de21e84f68b7f12cc2f085beac0305d421f8394abff0ff41f88209058d27b621089ed06c557f6206923688b71b5422d45678ace1f42afdc209052113ae02382c1043d136e26d84eb0ba90e0632f935c86ff0e041f4837eabf309140e954a580b25292afbc043014d57d6035812b034a0632af9c5830eb1167632f859cabe31e14af7c61b0f3957b61a08204abd71b9c66b55e987b60a1aaf3c0dd0dad50ae089942aa6b7019c9ad48b580ce22d2af2c67b00ce1becadb55e380761954999537180324dc29adc67b26b55786274850cabbf050409e8a78abbb1a2437955db8c924ceaaecc4e326051bde34386f6abaf011c33182c1043557563778d9282d7194c1a0816a944f19e451355bd8cca56f2ae9c123007a0292ae8c5a50935573e322825b0d414ffe2f593fea9c301eca7055cd90220c82a19c1a30115050e16c94330ce9001e0038142a4b300ec32a925902c556ae33080432b55496692c933aab970f6414355c983460002a02c059280a19d2ae3c2810d55570eae195c515560bec57f55c585ee0c1455c55c3954a570c56652dfa5be1b62ae1c31115814c9699280d0ab83498c33a55bf85a2204c18e55bd8a9a1202a0dc06709250436056810d09f6506aa54c261295156ee359866109c61b6aadcc68725d956de9b9822aab6b016c24a535d8d664d72ad9c38b0ead56c631786daab5f084416255ad8cc256ae2718484ab531fd404555a7815a043406855a5850a1aaaad1c61b0a154ece33e93b2914b229441e933a90234c04408416980ae064c0b4530585b24c12acfc6332b3d568631a863b0de5567e31c86f2910b17d42118884ab3b0d5c10c559b8cc2197c2ac46b98eee1ae42ea55998302061c01255978bfe177c3e8559585420bba399c5db2a811cb639687330c81564e21f860b0312074aac8c6310c4a1cfaac7c43f02ea073aac6c60b02ee0742ac5c749091a15bc27f87bb10ed5626305817703a5561e21f8185039d56160f088f4ab071ad426042f19eca44a412d90f685db0bc41fc82ec89a7176c87684d2ab0308c41cd557f8f821432695c3bb075e34aaabec4c7231155ee32e821ea8af1e548fe83bb28ad55e63a4927eaaef21cc46492d6aaeb1d2428b84b30bc21f9c3ca4def8e3e1c8c6f7555b8be2556aab9c43905d555c637791aeaadf1774962556d8e4a0d1aab5c439251955a620f92d2aacf107c3cd845688ab106c1eb8454aacb01cc11e553faa7e2332ab1c2eb27760e5aab0c79d0155557e20781fd077a0d2aaaec43924e9556e3cd92d2aab3179c3c055578e960ca49c48794aaab1d24aa9d33d24d955463b691fd0f2955263318218a5834b041a252b1aa924ac40e5501f8bda407aaa7c23105d5553634286f4aa97086433386630f1d552636585e70f05551e9279254aa8b179c269554387d20d12aa0c4b3099d230605083d903811efe3df88c0aa7f21ac29a553d84724e7aa9dc42f2983180ca605539885e1e5215ec437057954de3e78572aa6b0f3c228553384120cbc1b05531a49e54be2ff9136aa5b1d2c3b648d58a2e1d2429a88d50f29549e06c9526aa571a0c35155298dd21e5aa93c0d3004954961048286aa47198424355218e9a2202437c7bf10dd547e194951d8e4a52e27b8c5e30eda3dc43bf55198a8e1322a8bc4b30991545634d876eaa2712cc3738502aa1f0ca4a5cc4132971542e3328484aa0b1a2411f5503918e206c28154ff8e961e548fe876aa9e714246d554ed8a4204daa75c1230595535e3f5886ea9831d243ca54bf918e4b12a5dc2c50cc60872a5cc347103223343bf54a78d7a1e02a50c209291e52763c282c6a91f08241b15487883a216aa37c51d0b2d515e391876ca8ab088c1bd543786521d2c111837b1042236c89b4b0d81722c32a1ac6070b4a1872a05c4b30a0550262f386c527ff10643c053dd81320a423d6c6290f593cde08d8f36a79b1c7438f8d48a6230b4c1bd50ed91a22194307506b876a1d2c89b871d242d301613f8c049fb303741654f4d8bc64b12705c685291d36a6304926889731d4c19490ec859f110483542ad8d16126a05cc0b9055a107416784b91b521e6ca4a44b9859e142425c93110f3617a470544b9855a10747ec82cf0a123d3425c9494a507218c27e44b9883a186c3cd8e171c16387c3a58605096610cc3ca88d9102e214c3e884b90a2a15642ad88bb02721c4c1d083591ae210449414f4d855a10747ec82cf0a1210ec22b861b0f36184c70b8e0b1bf21d2c30284b308e210cc3ca88d910a61f4425c8f4d09914e36302936d89664d327ecc2ad083a3f62167c2ad083a0b3c7ecc61929290b3e15680b90a120b3c988861b0c2617ac7ec8d971b1e34d430284b3258a10ec46393a1103603b408085030dde337a7ecc5eb08661d2c7ec86051aba0ca496283a90876074c463815f2525489e37787969fb317ac9b692271fb2) (ReplayFast.packedGroup 6 0xe8c60f5793871a0f7abc8c1df14155e3e0ef8a0eaf1b00f49bf56db80165b6abc5c1ab03a55e2619b8402af0f1a8c14450b9882242e29cdd39b281542e62f290b8af0b1d2c6085783a49e16dabb3c5f50ab152febb394beaf030424288577fa9461fcab95c16f2e554db630286e726d95df60ef8ddcaef74984bbcd1fd0edd5ddeb4e927caeeb0f44055543782f601a40df43a5874a10d4a1b563d8c1658f2b75c4332dd55dce30593d6aee331140fe8cbcaedf1c746b157618d8e5d82bb6c407068d5dae0af8880aed310343c0576788260b72385d41f0e165c6a9a8d3512df51c3e345870eac77172cb1d5765827e4a02bb1c295081e1ecabb0c71f0ef95bee2098782ac5b1be43484e09ac5a382465f86c91c4d58b6b7d86c52c595beeb7d8cbc88b7109422d575184165d42bafc42508055d7611883d32c015d6e33186d6aeb3006c00a8106aeaf11fc0285755874e0df2ba9c7231c395d4606f82c4ae9f109436a971125295d3621996eb0ea605849c3574bab121d62ba4c4410c6a18ec37996f2ae8f180c3028e10ae8b1b8c3c85535886e54d2b75c6032dd50b7619482dcae87104caac57418416027c148573f83e607d4144573d8416037c1645689ad12348cb9dc6e71a215a263749688a51b10ec946573982c25c9216ec74b05b95cde3db9332ae6b10e4a9a57338eb21a42390c5f50f151c6638c87210c455cc60a08723068d5cbe3408640868b1c4c1a256c7887e5b1a5e2c13b02822f12b96c4f707fa4e7ab95c333273d5ca621886e90c0612e2926c23108764932b93c17528255c962198753270e476296fc65f25bd5a46ac781752d225802b91c33308050d160fd8344ae434a4495494c0ae3f1974164556d828255b2b71d6e3252154762f581412a395c7601f8152ae37189439d571982da0cdab8bc8931b915c5613391a4ae27013ca5a4d338cb21cea1dbd7131a660edc6be5713874a0eac69f54b98bd652e2b88c2cb058e5c3e02394d4ae1b007400780e2ae17012c07556a58e965a92b80c42f24a95a06b80968101c95c263258204acc70f64b31570780120552b82c36500960d8ab81c03f050d5c06009800901c95bfe21187350bea1e3a96dc47f02a24b6ab42c5f309e2173c2b04a6994d21b9c5215641adfe5904b4256ffac8235f2b7ec2591efd5bee3658e068ae716d42b956f98cba19641b34215842a0d9ab7bc68d0eb55bd603b82ecade707dc0fa82eaade30d84b69821aaddf1b6427856ed8cc61b62b75c7530f314fde3bb93f6add318bc36c56e7830a05fc01256e5adbe01dc1745663865a598ab71c8c7235718148d556e18a3a0632b14c7752c515b7e17782e92dbb1a2412153098be64c22b6dc009020d5b6638586ad0e715b5e3e7856eadab14942ea56d386c2199c1b25617865a585ab68c289052201b497256cf807e0552b32c14b2cc95b360c496a2ad97236493042dd8862493c40e82dd10515b2630581d68a73179409e8538ad8f182c0c481d6ad8b1a2c3ab56c38d1a1d5ab48d69107315b067b68f5904ca3dd2b5fc5d10b8e156ab5ec6051b915aee2dc88690a695ae62928596ac4358840e956b78f4a2212b5ac7a525a54d36302934cad6701a403682e8aa7b05e4a9e56b187fa0d44163563fac7e307c1e28b9ead5f493c930c43124c15a86210834d2d415ab609e9280ad57108410889ecad5309a4136825322895a9e7dd82611ed55a963a48d9eaa8f10ccaa356a3865a0e52469c8d30f055a8615d8402ad3f074c03881d4ad3b231c92791d8ad3738d41358e3cad331ce41b1569787fa0b12b4ac03d014559ceb398f7ead2716ac91256918d1a01cc120568f8cfe1d5ab46c5270ba95a2e21a94c0ad131bbc70a568780d60632b42c3b5173d5a0e410837e93db00f41624213842627b2b40c00d031959fe0368242acfb10ec922567b85220a240369392acf300fc1b356778c0654a2b3ac44124f159ce7b5824f1f7559c60b0875306fd59be0c381d0acdb10343bf42dd85ba1e4ab35c177037959a60a78366a943108ca505667a50a0572b32c20d06cd598e1189600a44f181491356618092156ab2fc06900e206eab2ec1af03a5596e2e185cf09e159660fc962aacaf1ddc14f8402a8d705cca35565580d20292b29c16d29d959461048288ac9f07040de806b01490b761f582dd06f559364648780ac670414b1956198422052c1b34f718e3a3dc22a3d5450a8e5862b25c21126fd59260ea80b32c4d591e39c8364ac8b057c1bf56438e720d9ab20c3c3075e2e42b1fc3c107862d1ab0cc5e70d965862b1ed59903a558ee25e9626ac730c0c18d8d22ac6f01140aa42a387fa0fcc151563587fa0fcc1b1563382060092b18c14500494a1e0e99287031958be5328a690c8158b63638ca2ac570cbc01242a3a5420a8c201442d885a10ac66e56298662100ab13c1d303aa01c4083562580360632b11c06d047958860af837cac3f0844164561d869a100ab0dc355059158660649540ac2f10fc20155598d8a55622a5c32d0a95585614d82c68163173c05854ff886653fab06c5f72c1950161299404ab9f19c4ae74b3984c22ce2407c255101d232e03188caaa5310d4a9456138bf649faaf6c6532bd9571618195c4a91f1084a47536b84c24daa1c2c1310709521602f9484a3b310cc8ec561180de574a27ac06709e9))) (q (ReplayFast.packedGroup 6 0x18943aa584585063c0413a8eb50eee0b4416c954d1df960e63bb877503e6119c3348640b0630a0cc188f01073a3bbac18c28304ea09fc2348ec50eee1dd41fd83ff03e61d141cb98310c82199c3b18efeb0633ad41b8840107f61a1c1758efd05b2334a763c7770ba617342e381f31d8e11a4af886690e1e60e2af8c7772be23afca2793691d9157c623487770ba61dd42e685c703e657c438786410d0e60c4c20c7651db960c6a2787651e1d5eae782944f1dad57c633186672be219c43b38eb8abe321d43b38f069d8f1ddcc18984130861be41688ec72be24af4c1e55f18ece21d4bd58ee51dd23b84af88eecaf575eac4038847114a15943b388750eca4eec0028ef71e2e57c47894ec7b0861ddc3b98ebf27c21c149598ecf1d8e1e743e086d6b08719bc3388eb0b0831ddc3ba81f308ce19a43208685307160fe756983d8eca3aeac1cd8391d863b349ea87611d9560e63b3983930771d9477b5839a7aa1d94789583188020fec17598311d823b9ca2787671da23ba49ea8ee0b06319bcc188ec910ea1d9c7828f0d1de657c478858318cde1c0ca2786a10c8a191cc189837b0563b5c76995f11dbd60c6381983105b233f2c1ad5ab1d8d60cead58ef0b0633ae49ea8eb2a6b70b649ad582fa846399c730941b1cd9508e99b86fb27c63adca118eb0b05b3b8c76a84a71c7960ae32486471db560a633d8249290a498caf1559b883e566ac13c2b32665609680384a52001601e2f69806b047044c407542ba7c60b5ca1588029fcf0acc7f3481190220c92c10c61508f12c6658c8b350d962c5a58cc6c90d8e2c62c0fc0650ada125ac0ecab915420c2457f581b8c1210ec0e95819805e1934a2c42078caa081ac0bc52902ad5c3e1ab970e8ac701ac01f85628fff1ffc8f7581582121432c09d4852b4e1f5440147ff9f66129c8e6431f80ce0b6433a87ff063d001e0948006b02301a4051544b8052094ca25536780b2094c04648a58cf64d9a366c4c7006a2294366580f8ce61eaac06d183094e3e0abb8d7711ad93e1e09c855e8b8b173c2e285589c0732cc3658e02849760347b28f8704963ddac06d80d04c6095c87b580da20a09348a3580b8be61562103c20708f55c1e00a9706b01303741644be78d922f9ac03c5590b921872b1ec43b2c79566e3cd878aa4a317b42d09250a59717ac30792cb24d9511eacd86d70eee511ac02c3292e71600e1eb9560acdb4cf4b3648bf883a0af243cc879117d6006340849a8e631b44398878eafff1834bfec7a508b54e2614a93892a5154fe7a687252a7d54363a48576847f08fc11e86252a195c9e1e89726a49b0f3c926572b87a65caaba3c5ff2e8d59961ec9664aca7051cb295227886a489ab04c5ed2c1157b601b95ec8b2301e42c8558b8c0a562a46ac60311a912e621984b8aaaf10ccaab5457885e515abfdc43319a1084e32c8212aff310bc21a8beca0c3458482482d920c15fde20b877e84d309ac134825d1ec55936206964cafeb004c00480e8a8e307d4a3854cb828a532abf9d7c70d514b6603c92d8afe31a3c32057dbafb23e3cbed8fa8afdf189496c57ed8b9e17142ae57eb88461e3abf4c3f707de0d8abf3c12f02a95f7e0f997deac971084163964b05955f962d7855aa9131484a44569bad3609a41368ec4afc71d5c2ca57e188da18f431987570b3d5f66bec91c3094e4792befc1f7058d5f76bec8f8f2fb712947cd57d9895212ac8dc54cb8a4a532abebd30309024c743328366afab196432e8362ad63196c24356a987aa1e82b46c4212d613db64a9830f12c11cb6211872d0f1d0cc6b54833104aa09ac7b64331ad523dd41288f84865f0cbc1ff83312d195f4e0f981f505195f1e0f997c6afa312140078640af9f5f3c47582f711d15f3e187830312f55f3606d8024a9130cbca4457cb8c5a18ec36f40f78cc603daa65c32f29955e7e1aa979e8a9352bc2ad835f0ab10d262a48348af93078c0f08a94af8f07d4143533f88424cfabe2c66109015f0e1fb83ef06d158c601f9631014d5f061978368af7f052c02857bd898e3242a4cc1b103565262bddc06f00820292b0ec0412ca90d4e1a9961caf7307845714b3b96760ebc59e56c1834a074a878d7b92f7643c412782672d815eeebdc826f04b25b02878cf5b04b643c2bdcd7b92f76092c13196c0af7745141268f84af73440c87a82571ec55edebdb97b9049e099c7b957b99ec2096c87957b7a23a3ea4126915caf6b18340f1878d03ba29f2bd9c6650e715ec61fe83f306d15ebe1ec948eaf4f18c429356a380e201ccb5157a185f233aab69d7a12da55e7e98183570abd58ae950962b080559461ec9650ada75e9cbcf96d317b15e9e6278bed06162b028b0c2db05ae4582bd0d7a72f415eb631886250e715a660f981f92d31572e10495caad3318fc3169698af57095427a57a988560dea8a1d14305b24662a2ac43128a95b4e17a82f91529591eb699646af435e845528309151d5e9e1878303062a2f52bd2c3af14f55e8e1da8ae2ac4b004cb1257a185ee0bf4546579f85fe0bd4555579d802a00240ad579b8c7a18ac39f45738ae64b12bccc301061a316abcbd52925525562a5cc71f29714e161be938524c15d8e19497628707100c1c182e8aedf199c39d5753aede5d4c6b7576f8e3e5dbabcac4a714490ede1db8c111806) (q (ReplayFast.packedGroup 6 0x15941b693d082cb0594114828e82cb607c0b2822907ea17341fd83ff0ba207cc32e972f309e19fc1cb8eb930a2165474a84531a564d043ba83f50ee60ffc2d181a92c8d614674a98511b0a614e3a48f16b0a31d2c78b5341a6822e241d78b949a5734ac6b983a91a6d3ae60f9865d2e5e3ae49b08e95009e10041fa83ff1df24fc42a695ad0dca0d9416593aeb09f1974351584d8e924f469e888a4b097161c3aa572f8eee1dd4234972eb09304ac0d4818cb08b06843ed58438eee174c2e685c71dba3b44234870eb07f1d9c77a583b8cd21dd43b98ec8b06b1a1472058318d020a3a765c7730ec2612c765854d2f59607e74a8eceabab1dccaf7984aa6b70b649ad94618dce33f29dfc7631dfe3bbc764c54d0e713a063bb93688fb712ac3ed4e63895212ac76843719dde12a471d416587fe0fec1ca8229048e17342e8828f1162398c335867d0d02167c0b28e951e2d05960b2840107f60bac1ff83951d924efc7408eb906e25184744437186e2225c6c493730dd23a4a9dfc40107f60bac7588ee706e24efa740c40107f60bac7408e891d6e0dcc2b695d526e53a060498371100e211c7408e93277f0b649b9c74919b53a061b8856d303e36849df86e71d024fc47794ec988020fec17583ff072a3ab47458ec11d920de42b6983a9d733a547768e979dbe129c7234e6383e60ffc1fd839504520a3c32e88b10eee1dd4c1c86410b9a1744234859f07fe0fec1ca8e631d2e3ae47228eeb094e3b7275cc9e506e20de47454e979c663ac42538eae93cb1d244f24e9587ea0fec3b984510f3d398e2e685d108d2167c1ff83fb072a276c51187531d9a3aec1b78e9691631dd4b474229848e09d413f88b11cc608a4c1887c31d2a0ffc1fd83950b9a17442cb87589d2b01041fa83ff073a60fc334936127aa153c1b2821f073a60fc2a793d530860ffc1fd839508020fd43ac85651d2a60d435e93729d2b1d9c75c8e83277e3a52c1fd84307fe0fec1ca983f094a3a347578ebf0eea1dcc3b387570eb23b6c31285650e724efc2a88e78b07f610c1ff83fb072a1dd43b98ec11d623a3c3ac8565277e39ec3b387571dd21894c1ec5510e7122ce4598804b0770b6466d583184fe398c1fa83fb08a21dcc3cf83239d9e1d9478b42298452127413f822909460c8c731422984ea010413f88b11cc6091c114806b284605dc0514229808208a419192e9284717341fd93df82420752191d83b1d8508a611492bd064660e295ecee1094a3b4a191c6250d0a3b8420083fb05d60fd42528eb31d863bcc76982d92b5622acc1984510596395422582b5189d08a6c21804125d2042495e8ec11d6261243428ee70e060b643ac836d0452200c4098322a57b1dd42528755035a1a142d7804125d2042430d81210a124af49818eaf1d7e3994225880ea6e722ac16552bd8e063c42731c27f05060fd41fd84510ee61e7c78148b1850622c473193731dc5398e4588283048e611437d827f1d8a09d475a92bd1d224cdc033867b09ea4fbc4528675290a0b441b68e630aca4f7c77e5373916260c295ec77700c6536c1b786750cd6089c9b98efc9d8f1a2c1b548b1916239be2e683fb03a522c6123827504fe3b1c44e92d1116219ac33892bd308522c612398450df61dd4458942327c608ac11682d106da398c737868b0b261d7a737d337048e1bec33a822d06da08ac16887590eee159424a98529cc70db412398450df619d499b827f1cde3b347318ec90fde3b04a49c753114939be12398450df619d499b827f07ea17341fd80931cde3c3c3f784511dd6112c45285652bea3a140cf8b95014259240e18e5ca84722c413a827f308a4cdca498eb1092a1594a11984d3079508e756840107ea17341fd82eb28463adc730870308a2048422596491c9a046457f583d84ea09fcc1f549384ea09fc75684a330794af61ff83fb04ea09fc251839708d201043bb87750b8e17440f998390c823abc333820f1d721f5c73a95f5034a04ac2c29492916322c425188b1048e09d413f98450df61ddc95e8067309e614416c9853aa9a3b9ac28ce6d07ea0fec228844b19c5613e200877507f60b4417582290d0a0db43af85871dc14af613a827f116201043bb840107f607ccc2792bd05d5613ec288eb100c23984736806b07ea0fec228844b309e27d405180f92dcd614675880611cc239b41fa83fb08a2112cc288b95309f17341fd80a115e60464b248e4c916309d413f88b11cda613cc1e585180d6063c0cf8e752bea27d405180f92b31613e03394d98eca3baa736cec100ce3ab2458c27504fe39b4a6c88b129b2613cc258eccb09f53641b88ef69cdb0ffc1fd827504fe0e5cc2286fb0eee1004c2782e919a661449f182d90dee39b2c28c7771cc20b6c37b8eb6b09f0ffc1fd827504fe0e5c200984f19a61fbc175584f84ea1ddc168984f1d760b6437b8f0eb09f09fca6c984b8eca3b0ac22c89b04fe09d4141824707f60ffc7638ec51d6a60c47718067308a1d1444b837101260e5c7778e91100e06b442388a50aca57d473f8ec507ea0fec228844b033e2e1ac22c28304ea091c13f889b1d8e3ad4c188ee30cf6019c78098450456201c42388a50aca612cc26c6853091612e75a840107f60bac77e88b51cd601a409081070166395c76283f507f6114408c844b158161263ba8754b08f) (ReplayFast.packedGroup 6 0x1d740b282770056399477182731d821bdc12384eb1dce3974a274e6b82361bda3edc05703361f6a732c16504ee09cc0f98e510cce1a3c73792fb1dde60fc761475d9cca00ac0b2827304ee07cc7688ebf1daa3944333875c9ccb00ac0b2827304ee07cc33498391ca21a3476094d91dc5397645087cb2b9139463bb877508d25fc23aec7671db500ae01586f7845205941398e951c8d11d60b2827307ea0ffc37b93608057122c0b2827304ee08a41fa83ff005611d4c1693611dde1bde2a6854f06ca1bda323c3f507f6186c228875c89d71ddcaee447582ca09dc01587770eea11d433586770ce63c0477e875704621bf223ac16504ee09cc0158ec500b6091c23a86670cd23bfc76a8763005e3c047778d2b0aca161cada93e71d2111d60b2827704e600ac762805b0916091c3ba85cd0ba213ac76a802f08ea3bfc3b18f011a561594ada88490f9a023c944858703363a4223ac02f02ca09dc1398ec5048e1ddc3ba87732ede1ce4104835f0a5239fc0d0808f0f8a4b44c0c84751df6130c36f44eb82ca09dc1398ec50eea1dccc1c868d277e3c02015c165005660e434684eb0ece1d9477b983b1e2513ae0b2802b30721a341398ecb1d9900ae0b28273303e191c0b28273005613ac74a8f1489d7016c0b282470eea1dcc33384eb06be39443ed87c525a21ce429487149ca306840cd8e7d1ce64bfc3b28e8489d71dd43b9976e8057191c76d802b031e06840cd8ed31cf23a342a892f88057191c76d84a90cde016c123802b1cba56d2015c849108e1f34450808f0ad621d40158e511dae39e41af84ea9cbb15940b284a91cba3a34c2087750d1a0e4c3af4e5d8aca1dd444894491db9191e0b282730c8d34ae3ba94488c8f1d9cc0f416582ca3acc3b995ef1d7908b63ba8898844f1dd4b62420f894a1f5a0b2c22d11361bec1148165041e089c12394931c861d847228e3b0c8e0db41c693c11c5d191e3ba95f3255e38e4a618e40845b08a40b2820f0ee608b471b8e3b1c8e186cb5486f6845b08a40b2820f044e08b47218e3b0eea1d847228e470c8e129471c88998d16160c3aa4647848e1dd43b9944f1c821e7c1e792ae845b524c0b2420f82ca524c113820f0df6226c11684a90c8e34ac40387cb00b2512c3bb8773305622643b08e5b1cca3c1a44cc227041e1bec44d8247045a12a402c81650c8e124c69588070f96512c42388a50aca226472e87590d0a0f2cbd584eb1cb139763bb8773000a3974732c2c12dd922663bb86f308a63c3a323c227041e201c3e586fb113608b42548847114a159402c944b1a561bdcc1c848b044e059414083cb04124d4c3ac87610d2256ec002422d841e1bec44d822702ca091c11686471da612aca278d2b1de63b84adc8ef08e2b192425593fa8c8f1dd43b98e6b2bb219a420083f50b8e17449b088ab0aba0b2cc2c422d841e20041138165074207cca49822d08ce013c33498390c8e1bdcad683cb11321c5499586851db11c56382867103da10041fd877305d63ae416c86af1362349c66f88950e961c54aa948998eee174c2e685c71e0e3b9438784b58ec20012116c1652926083c40387cb00b2089c123822d005e12aca21422d8ee63b4476d87611dbe3b7430d95f3079e1e82107c059044e059412384b5095612a4a498e65041e08b47688675113108b6233867100b208b41b6877503e619d475c932b255e3b6677487611dd53ae63bb85d30b9a171c7868ee70e1e1d847874e658cea1bdc7688899a6563b6237bd3af0d63013c20083f51d71191e32286472bb23c1a25ac1650eea1dcc7358227113212d445087cb30be01641238165044e226445087cb2896226c99b867527c619c4116836d294a0b4476c8e651ca202cc35893d31d1a01c437b8ed1114a528c2b28109261602340158e788def1ddc37b46b19db21ddcaa68edc896b60ac12380590cea19c4116836d294a0b4469586a10d621d84ae7802f08be529418382d3048e016433a8671045a07b49b387c50f964b44aed84b527f5573e3ba8edd255e3b62358c6f91e1912d638b887d096a1ac4b6554938eea1dcc735539980ea041a9a9c6690eee1dcc1ab82091e0e396c27786de9cd70d5cbb74899848e089c02c8675113222843e5944b1cd64d4ca524e6b8cd222ac72c4899848e016433a9839009e089c0b282811a56226434295ad1e09226669580590cea60e47358687113139aeaec8f049a571c14ae74899b0725294168962c844f05941408229048e07cc71e8eb530ae61746958467009e60e433586870d0a3b8c78088971d22524c40388991cd64e64113549380b2616a695c165050208a471e8ed5005e6174c2b8eb5048e089c40387cb1a55089e02c8777044e3c0433c822b045a0b4437e86871dc6524c42487cd1a55089e3bb87750d0a4abc37e836d05a2089ac2ed85702ca0a041148e3d1d6a01641238efd0cea201c3e5985d1daa617e0178d2ab0bb3ad402c8efd0cea201cc2dc7cb28962f6c72b585986aa4eba9ccc071005200ac72b93991cfd615e0b2828104523ad420083fb30ae60b4777932b05d63bf416c8eb507f60ffc24e93b51d220e7c780837919ae1b9c66f532b8eee10041fd86870fde4caac2bc1650502615633493611dde153c45598519cfe070c72b53418e02050a75ccbdb2b5a0b2a695c11b26cd114e3ba87550eae))))) (q (q (q (ReplayFast.packedGroup 6 0x204c44e92d1005e576c371825911421f2c190c38b02360c82275c6e30dde4f6c1758bee86432a8c3658a990dde0c821c5c40107f6042408f9367011a0bbc02a94e11cc1096607b86e30c8a06540b28ed10d9a394c12c944f113a226c45092d10f960e2c71c802f303215ac2758109023e023402a8e668ad70594015970f1dd21f5c7708e7b036a0d54c0b44eb80560fd41fd8ec108a2112c08d8a94871703dc32281650056574c034806d305d09660ca826b04aa09b47608eb104b238e207bc19507163b4407b8ee484b3231422c8ed8822f1d8477440f78056045c71c80f7054e575c72980351c563b8c0b282590986576c41d87d52b4e399c090961c822f00acaeb8e53006a38ac77181650eee09b408b84eb289e3b9c12c95dd09863ac4aed934f26cd13ae324802b2bae394c01a8165113a228496887cb28b215ac0468529031e015c747813d2e1639ea1c5c16500561ddc3ba81f308d211d41c58ed51df6575c3318e571ca2190401a8eb50cd61a1c77e82d90dda38f4020806f09d65eea376c253022e0164a78936687171ddc9b4838b27b6191e01585cd07f609541368e3327be5eea1c5c38b032a07cc76b86630e9e610a1c5c46902ca1ddc2e985cd0b8e07cc1c597ab289e198c728870f2be23c3ca4986ec8717226c37d84690eee174c2e685c703e60e2c78286631ca21c3c75b8f0f27a63a4c24e8ef2871705940158703185509663bb87732eb5083e09096df2c45065610781951d7209643b38ec284b33ae40ca820f07160962279c4f310590e2e107864684b31d9c76741959d7206543248645306d0656735820f02ca00ac3ba85cd07f61dcc72e866729ce065417987390a523b7c7678e870072516441f87cd04b23b14723425980b661120cac02b29ce199c337820f1d1a05943ba8773032a3b3475f8e7700721ce42949459106e4cdc12c92ff1a563a2c2b2806509290966337848b02ca00ac1fd83ff1cda3ab424a825b0aca38d43ac8edd0729065601585cd07f609bc12c81951d8a38ca0cac02b29ce199c0b287770eea1dcc0f9838b1c8a38b497f868d0e7234ac71786410b460654497420f9da6524c1078e5d85e63c52107ced31d1a083c1798f16871700ac2e683fb1d8908be3ba868d2b65083e7698e2b02ca1ddc3ba82f31dfe39fc337820f0eaa1d5c2b2858706da0e2c73a8067045e229437a884905a2397273aceaf1cea3a243eb806527c9083e76982f30d1a3af43428ed32926059471582f31dfe39fc117836d0eb2159410788a4845f3b4ca4982f31db608ba107c20f10853b6e1078800845f019c769866f05e6059476d822e841f4b441074edb9bd23c4273fced51cfe1f5c41b86fb266e3c04335868d0d0a3ad477e8067114a4dbc2b28edb0eb13c063ba87550eae15941c588a51d693bfe715816500563b2c1aa81b50c42189433183e107163c0477f8e3d1d6a094c2294f019ce602a277fce471d7a096c2294ed39d1a38ac245816500561dd42e685d11dde3b4c77b866f29263bd477f8e7d1d9618943aa93810ead3bfe24587750ba217349448eb300ce1f5c41b86fb266e4dbc452856527761d647798edb86da1bbc1174e6b9dea199c7354ec59dba074a746ceb91db63a343b082f31d893a367468eb89dbb01049e74edb9c563c0c3a28e8529260c8a107cf151dbe083c7434ecb809653f2762d4931de93ae67158e919dde0bcc7814e8d8e8a57541914e859e061d8478a4e7984ae4dda735c02b0eea1dcca738e6a9bd31bbc3748de89ce710041fa94ea9cd75afc39c4bdb85e63bb20b2ce2b02c90bce30d82f29133016438082530236050a179c7730f390596179889902ca60b4771936106e22f6c2a798509cc7398c71c84a51c6d1ac63c697b51512076c57e42f391320bcc25484a50d610bce0b288991c7212ac1798ed091330fec44c80690b9a39a603581d69c5700ac3554899808200aca1180a482cb059423a88991daa11d4c2a489982ca0bcc3ba8ed30e9e226476e474f8eca1d8475f94931db51bb63b08f0c8d630bcc71b46238ec2390a179c02b04531ac4a57416588d21ddc20085d30eea17341fd85c707fe07cc22f81650c9212ac3118e510e1e190433586870452014c03c807500de1264717839f05e638ac7198e451c820de416f81ed19b6335c11786ed0e9e50fa114c165095607cc3118e511cd238cc3ba877708d2190434385cd0b8e174c3878e451c7600ac1fd83ff093a38bc1cf83791c8238cc20083fb05d609541144e6983e61dd43bb84690c821a1c728802b0802174c1ff85d100825eec10d82a71cca4f3ca188137004a549c09080be9ccb042477981211cd23acc381825500be050a311c165095608b633386630c4a192422f836b29a2014c03c807b00de38bc7198e3b1c7e390c71586712656390435782df0c4608b4722462383da1c241bc86231cbb2024117475d88d200ac20085d307ea07ccb0880a7017e0b2c01294cb042d059623a81650def38f403794d1005611d40b28e3d00de0104bdd846903e613ae10e84010ba60ffc2e88121024602fc0129631026e4f3c777447583e61974b974165805610041fd8eef045a3c0424e8e9102ca4b3c75a837926563bf4175825304530b645f54165845a0fec1ff93db073d00ae0b293db09d600ac0b28277045238e477184ab1dc211d476844eb9cd6) (q (ReplayFast.packedGroup 6 0x117632a8e35024203dc22e92108de318242ea4655803238d4090801f020e017425284670caa567c8e3465585a20394233805d094a47143378011003238d409080a3000e091c37f86af0caa4534033822b100622a4378848d14c21d9622095888cab119c8e2827904ea08c48c1910d13de0acc4c99615083a108450a83a313a1039671a80e502465782072c0e50caa18e431981f10de6482a072c65501ca017400382471c6a119c3718765024214243ea828304fa0bb440890531fa24104824816300ce5702408c6e309f645844d147d5800e38d4050805d20ba13ec49a81dd14851d9623580e509ce11b43b285d50c1214423b2c6390c561dcc1fa840100560b1436c465588d2119c32a98248e1f119c2888e2b2399195602e84a51c6a18e431984670caa1bcc8e3465588ce1c0c32a812120a613ec524465582322442072c0e50a1903de2348467257a3bba072c0f70c7218ac36d865501ca449a32ac0071c6a028402e82470046004423382830412054c32a84a5021919567a8901081ef18e431586db0dae10940fd82c507f238d409093a10a15039631c862b0dae1dcc715850a80bb001c1238e350c7218ac23480230022119c8dc805d22aa09e413a827d2316444c8f2803b01ca1fdc3ea876501420484091870f20ae401c38282b12b4e47bc8f384c303861b5c84e87851c920552072c46908ce46e432a803b0022007ca54888701ee401c15380e48e1f0424091900708960ac440894a880bb11a47708e3500ba0484387405d88d2119c8dc805d222600ec00382471c6a004400f90571366462c14291e527c6200498094a9110e401c15382b301cb048c07284e923cd26ce23490571cae01748898e3505ae26cc72d81131221396e1d084690246401c22582b1142a51dc4c94e5788d21a640f891e48ff3498ca54405d88d2001c71a86390c6609fc141918b23ca1d9402e87030de647a23b2c4691dc21c3e8f7845d9c56144202ec1210eca415a003c6330c561aa402e802b0022006471a80a50c6618ac23394b70ff2001c8e1914d04aa0432003ce350022006405287f90242574c02e802b0c5618cca5b80a7043a0ce40c7810908ba12948ae901120ba07b4033867b0e1e09448ca81ab08b20d5486f920d214a14bc003470f8e1e41723fcc01100ba00ac00c862b0c6611a4a5b8e35014a04248f2915504aa19c4ae98121200e1c3c82b405d8c6618ac23487f900ba1aa48f2405d88d21fe48898011003238d4053818f014a042431995d30242401c82b94a90fe61bec9f191550386090c120909d06da0b440d2805d21b11fe6319862b0d52004400c8e35014e063c05281090c6611a423395d30242395c2529825221a414ca5487f30df64f8c8a687f9048609040d2836d05a201748694e578c66006423391c3223a404482e82b130524574ac782429cab11a42338e55094a609415a91c49cab447415992089ca30ac48094e3588ce11a471a81f12fb127fe24689fe840f00ec1034e4f891a290a725c6390c6618ac31e962f146a1b145364e4988ce11b4bb34e3588ce11a4319862b2fba1a8c7d44e2f8a5e0d044e34e2d88820752715c46b08da184c30c85d497b7008c00881b302a52f1615898289533498ca7b41f18c6618ac35141ef83de07c43d9489f8bd654649ff483b8882074a41cd22714851f6e20d84568faf14bc23d41438e06050a1c3c38710711ade35986b705dd1e0631295b08ecb112cc11475d978a300a3a7c06d285d042e085808a811f015c047410d8cde0424020810d0246048480090530e1e45343ae874f23051d7603694c928fd1d3e036947f25ce1d948e5470f815a230a086c27f230609d48a68109021a0484829844b0d32203a086c66f0212048c090900120a602b4086827511864532086c12320020484829810d238e02b433780410212414c461914d0d1201b4b3f80a702ea5192350c64b0d41023e016819b04c6023a37bc3390e751bb60d596868d9b3ea41308f608cd7182430e4647882e1b1c2ee87808c4336a4ba5456b8faa20ec23d44eb8ab6542c2ae4475a59a183a1c5c0ab08a20c8620f879c84b3096462286991851096634d869f1be908b601d9458845317c4acd40f785660974999402b805608a407b41958f8218720b2c3231e05049e02c8253268103de0ca80f70d7a08b40b281270dee3b8a093c4751c72049c739825882cb05940ca832082cb08b41c584751d023bf40b2802b08020fec9ed8eb505d60b645f7438b88ea094c9ed8eb4845b0654116832197b63b82116c22d1d023c441798ef284b3010401585cd07f6595473480a4845b03dc35e802b04b208b4020806f2f760484739875d2fde086a116c2590cda03dc37f864502ca08b471b826d0d42226c37d832127b63aba190c2d9294908b612c80f70c8a059401586cd07160c84714970f1c8608b4968889d289e191c3b0822f1c8908b60b2802b0fae38b41168eca8643059432286cd0dfe1b8c35e802b0ee600bc136944f113a227c45092d110261f2caed832102ca00ac20083f50596567472d87d71c920d54310438b81ee059432286cd04b21a4cb4d944f11421f2c1c58e291c9e1f6c725849d1ca90e2e0b286932d36513c44d88a704b219b407b86ff0d5e00ac20083fb071615ac27586f08ad70b4416c94e11c650e2e3b9802b02ca03dc37f944f113e) (ReplayFast.packedGroup 6 0x424a1adc241139a17ac15c89ad258a231c927883885730d6c315801104820ae410e8971139a10443ad846b14da17ac38f9291119a234440c87bd2abe072c4c780c1260d11ae4e68971077a18ac008821d0c7218cc31e8773083e58bc352869b08d651dc88181fd131d11ae34d875b004600441e8830d02a6263c83d829b04920e1c843435b8c56004412082b9043a25c431c8633003218f44f582430eae1d2cb1786a50d3645b4124912e85730ae412089cd13d60ca421c86330c7a1d5c1d4874b06b60f6c4a2973903b22974485810110050d6e228841f14850ae621c83cf0715090620d824112e20f549ba89ad048225c437986390c6618ac00c863d0c3e4b9472e80a12b9658bc17d898e848311ac123875b0c66008c00c80110de609040aa82b9079227ac121835b135a088c84285ab0c660064121875b0876182c0e98a251c56422a1adc023003210e408081cf1006063215cc241128a0f14123841b0eb618cc00c82b913d6090c841822326ea26b215cc75b08ce423473b841b0c56004431e832d086e28541ad964706c25bc415c82bb145a3f5c84884c71469090620d82bd048e0064319955d048226b41eb863d13d6088c3ab83b30e964522379c41b121607644a283d7117511ae12386390c6618ac235863d08da399c53687730bea1a9450e85d50c3e182c4f5875714d21bcc52e874d2455399e3bc8e3d883610ec717c79d08ad1d6e3ad8945027627347178a1d1cba25c2717c75b0022006471e80a70eb62514717875b1cb938f63ad89451c7a25c409d8e5d139939861ea80aa9cbb25140ed967d141d38f63ad8945033a091c730875b128a0f147c28e3d0c6618ac00c80110276273472e8a0f079227ac1218f75044626b421c82491ec60d3493c821a9cc318ac12386330d5139763ad8e5b83b6251272bc3c9293538be09d89cc94c3106c50a4a25804600641c6930e943b18e4319862b0c7a1a6cb17475b943a1d6c0db8e2f139a0f644c98971079a1fc451286330c5611a4233869f0d523ee48e984a723e91fc6319863d0ead1d6e3f8813914c2283c3ad83af078227ac4b88175014206e23adc13914c2070c319862b0eb606e40508a2512e21aa434f81231ff11d6e50e863308d218f423381ad02ea05dc4f5875b14ba1d3472ad1911f125e548c34e2f8fe204e4507814114a60eec235846708da38bc4c987730bea17542b085f90e26485ca9c4e4f88ce11b439a8e358bea1582717ca6d067218ac31e846708da1cec38f89932cda175c2f1856114a5264e717860b132538be9348e2b8e9627aa530c90b0fe25e3a524d0fb04a63da2521ca6d0c5618f44e6873b0e3e0ea48d947f18fe25e0448547f18fe228d431e862b0c6618e4b178a4314a605044e6955d135a1bd4374863d0c5618cc31c962f08ce289435184710d324742521c63d0c5618cc31c962f143a11a423385a3144a1a8c52e87550d321d248e991f50386129c81081231f711fc63f88a6d0c7a18ac31986392c5e28742348a43139a050452985a3144a1a8c52e86990eaa1d2472791f4948728b44c7863d0c5618cc31c962f2aba0bec4d64a2d88d6119c36a80dd19251fc609c87790fe228b45298141139a0f5c20d87790c7a591c1fb8450945b18ac31e846708da17cc2b098030e751fc63bc863d0c5618cc31c962f08d2119c36b8e4b0d46289434c91f1239e070c2538f088f931fc43e44a238bea156a510ca210ee611ac233846d0bea14fc2ac4a2188d228740d497e10b5128760038a24943757fca474a15865a0f241b249ef865a0f244e3c4370729056694283ff07ea00ac77c81591366271c0158eab08ce3b7c2368e870ac238ba4e3c3fb0352074a4d9c369036a0d8a0acc1590a52008c00884671dbe14bc0aa8e8682b33be401583f507fe008c00889b302b2271c0aa836893b71d54c2949b388ce00ac1fa83ff08da15844d98363137f18cc31e89db137e16843aa98531445276e2348eed08ce3b7c00c8011094a3a5ca628f02937f24bc0ee8a249367008c008815282b300ac755802300220ce41a081591d0d268e235846d1e2a17524c9c74914b91fae98c860e8b7f1fac2df4911943628a431c862b08d611b451686d70d8a3c2c2ea46f18be207c63b9846b08da1bc2041c1f11326020c488499fa49e5c024c9c083000e27d451482cf060a267a488c00711f6077c4fa4083810602ac041891108a20fec715491187ea38aa454c3292a391b36130824922b9043630385968107001c319862b0032004404183db07ae0f444b2821d0486182421d978b2f6d020e0038633003218f449788a9122223ec086896501061b3430f824313b61d5c3a58f7d1f711b36003892f021a2594041862b00220874366491181721424488811f2c1d24460038a1d0c7218cc31e810d12ca244430f89db0eae1bcc34d874b0dce48aa488c9650c7218ac008821d061a261c164841d058a1b5c1fc9566821b001c497802300220f544df815302760434bcd8a210e4642aa454c0190022028c408c1212c1d200e21d95108fab10e49a4470f883a4a3222ec67b11850436233846d291503de3279826800f07c400340e58566578a02ec2b33051001e07b846701ca017400382471c6a117425291c50e1e048c08687051caa0b244c9445d88ba039402e905d2412567c90584fb0e02292232ac2e7020d))) (q (ReplayFast.packedGroup 6 0x1b4037806b1ce20ba475e8eed1d320e5416b836f12ea3c5c2cf856d19b505967678ef902ca25e43d4802b1d5609741fa85c70ee60ffc2e888751e2a0d8c4bf941104fa50c4603856117fd25fe3ba83fb07fe0e5c1ca867f309521d6015877507ea1dcc1ff887492f300ac75587750ee60ce419f8d331e291ea60b28ef900560fd43ba877307fe1ea443ac659142a34ca3d4c8b11e2e3b3c3b18f1482cb3b3c77c839d02c915469d3855106c10e760158eab0ee60ce419f833d1e2a1ea474341659e063be40b2839d1dda19bc0158eab0c963b3c12e877312f24f5476f803b094a08143fd9301107a2274116933b10ea14a4261859d1e1525e67818ecf0ece3c524bac02b0eea2facb47967a92e300fc03581a5014525461fd83ff0e8a0e5c99a474f80563aac3a7825d1d9d1d3e123802b1d56097c1248e470e9e3af23f8cedf1e1600ac75584010ba60fd42e38e5f059a13c415b97bc8ef737bc9e68d4e8de314742d085588c7b001c16582c701664bba319c419019e4ac2315c3fd07e60d82234c04f295e533ca5a4241800e0354be641f1a0e23cfc0c88f4e82b3001c331935c810710fc0ba83cd29e900463a49456800f001c04181f10c7a169c008862b0c121bc439c879f02b1001e00381e30481001e00889f5000e07c42348951048111a600889f5000e07c431984690c7a18343f885a314121d543a4877b0f4a481a3f8c60d002227d400385a90fe207c24b2c1012b1d257643588548bb31d24279c6030a2e17643078889249e21c43c884f30add25462d28da90de2169c504898f13b2286450292ad25ad252e080844125b924ae2208fc0854b182c4f241f183e20904378862b03e209044a580830c7a0a942d687390c0e24aa4a5c0110f3d24ae04181598c2a0562152c1f1048200443cf8609010617b4315863d02b24a1439d8a5307fe0fd401589bf06c107c6495801180220a940f8923b13261e7249fc7eb2a5124d60d780aa925f17fca94491d88724aea488d23d05b245f2236c7eb2a5d004600881f10482077448e894b126a24fc00881f10482177c0ee8935122211b4497493f848217f40ee894b0bbe2544876927c922307c412085fd002224442fa92850c161b9c49f89598c1e4c642db49558dce16da4a2c43b071520e6b39824d04ce45ba353c7492439099613782651ed518e6990825d04c209248a2401180220a960f88510804710d49c4401f8e3e17ec96540198e3e4b2a008c01900222514814401980220f6c05086330c56006420f956b057a4b94351828e80230a94bba80ab07ae18cc31586a50022086c31e801f12f21cec4f5871f13a225fc186895c803f107c15e89110c72008c31e801f087625c493a8838854b0a94003898712ca0c3451442a58c5618cc35380110c56086c48886390046006431e801f087625c493a82a528e25c9c19b8403089e2974878897512aa0bec4ac4a5d824206b4a3e49718876567c319810105de51f417683f32a0211424a8c1dd12a125160f8879c922307c41fa83fb0ee638ba47dc4b301df10d437780ef269907c6041861b03e1119e200897083e3020c30a81f114ba020c3198019002218440ac92671222028c233892f03b223ea233c46908ce2512488c633010618440ac862b0c7a499c39d8a5d08d2006400884670a12398448880a7128b25149424a69838642ea52ec0830c5618f42d387390c220562529c0830c5618f4c1e4a43a55255124d1c43f03a505660ac89a2946b097c12482611ee928b638e9026944b00ac1624a2182025b1a50ec3d128ed2856c1e836093b310bc21989d88acf159c27e4a0f8836395a495c1dd03c624aa4ffd13104aa43fa4f5c6330032090c2348467245e4784902917f227e12941278964932f3e644cb8fa691f3192401d826111f127960808e2c939b04040ea49ad87e60e241744997894a3eea4bcca71132e0c344bc4993945a142a4c7c74b13c925c601582c6928b398cc16490b805610041fa82c6881b1034aac4839854a5e223bdca0913fe27d23adc48d09f911b62d8800686b7183c3bd888a84830d6c1208a0e88d700aca5b435b88d629b4217846d03b649b44a288c70fe2493c1ad446b88d627340ed8945107210bc236875b0fe229742f288d488db11ac4e684430eb618cc31e871308da29b42118e5b0fe21d543d28a5d0f161d242e090c724d228823f8c4690c1605dcac997e088db1de422186390c5611b45348e4b0dae1e8cacf923488db1c4c23589cd08ce11b40ed89450e3a294c2f9814f0ac111ae2358a6d0e3e076c4a2846b14da49b446687b91326242a235c1db128a0ce43ad863308d218f423383bb0fe217e43058a5d0eaa1d24a9c88d911b621a43dc88bb14a6242c389846b1c922f6c0da8e5492170eec3b648bb8bca1c8c94047f18ee60ce43ad8023002249a494287f10bea294cbcd815b0e46264c861483994a6053c727435ba982297215cd61b2965090631e862b0c6618e4b17835b07420ae44d68241139a10443ad88bb08d620e41e789eb06520d1cb578814907318f431586330c7220e4b1748bb8c7a18ac31986392c5e26b4011801102a60f6c41cc30112e11bce15881ca88d7119c23687130e3e1c8c5368e3514a50d6e31e862b0c6618e4b17835b14da107c15c89ad048227343ad802300221bd4374830112e24a344a28153077e) (q (ReplayFast.packedGroup 6 0x171c2e881b704923af43418391279615842d641ff82c6091c0468f0300563aaca00868304923af20b1c163011a3c0c1138eed011e00ac75585cd0ba20dcc33f822f11620c8c75e836d071a19ec9f78597100207fc98094192802195c74b8f0b2772080c0918e5e86e7023478182271dda023c2e685d11e2e19dc1b983910b2a3af435581ff844e3bb40338163011a3c0c047802b1d560a147238e97005a196c9f888ab1d0e397c15881ff0fe61bec115867505a21be478841ff80563aac3ba87732bda07fc37b8f1486e73c5c0b1808d1e06089c776808f06e63a6477c839d04f60a1475e8e471d2e4ef443f8e86873b02343558f0286e70dcc0b1808d1e061aac0468f03044e3bb4047802b1d5610041fa83ff050a3a5c32d8ef9035e50b443f88ab1e2a3a1c1b48e5f058a0d041588c6a86e70234781856530a60c8e3ba867f0ea9058e0b1856506463af4695985286470234781816306463c4433e85650eea276a191c6e30442089c776840107f60bac9ad4163811a3c0c1138eed011e058c1918f110ce60dcc42488090722530c75e43958dde30921c8c5cd0ba20e421b9c8a5092a3af403293131d310c8e0038163011a3c0c1138eed011e00ac75587770eea17343b985d10cfa0c8c4b18c2d2796190478a86430cb63b7c1b98843114a3af41c8d313045e167a1b9c03b25a24c04116872504090c8e33e877704f63af433d8067114a212440495b682c7023478182271dda023c0158eab184e09ec1428ebd1c8e19ec03388a5005a212440487cd04564d9c1838df2811b3be41138eed00563aac325808f08021dd41fa8773072202341178ebd02c6391c1b984a51dbe4f54ad58f151e160b1c38282b3072a4abc1b693ef10024c0419182011d0e1c7c391854f19690e560158eab1e160acc20083f5058e3af41fd8f1105d60b6462e4373811e02341178ebd072200ac755864b044e3bb4229868528363c420b1c08f011a08bc75e8391044e3bb4337802b1d5617341fd802d0952114c31286851e22058cada85650eb20b7e1c681d282c700ac75587770ee6210c42393011142221c35082a70dfe1b64785408d8722089c776866f00563aac78b81631c8e00b402d84a905be3a6444888431092211c98087cd1142221c04683130d410b7e1138eed02c6391c25482df1e2e0e441b98ebd072a0db4c264395844e3bb4254802b1d5600b4337864b072a61343a6839d2b6a4ce4999439d854e1a4c74284a900563aac016866f0c9611840f587730e9a1d1cada88432602225410286c106724b7c78543958ee61d2c6c543818e9631ca1b9c2271dda023c1c48007095219bc0158eab0d261dd41b986a11d0a1c0c3828f1107023c2a1b9c4a900563aac02d8b391cbe00b4337889d1136228498093370f96221cada808d054e0acc2b281091e165894274968082c73c5c1c8808f08020fec0db839500d6058c13c8389041f083c0544163844e3bb475e806700d6023c0db839100563aac325877708020fd41ce84931e220dcc76f81651cbe0b143f8925902c6130c3f987812bc90dce3498372873b089c7768693094a0dcc76f43959e2e089c776802b1d5610041fa85cd07f60ffc2e88e990b3e15b41ca8ebd073e225c1bc84a51dbe56ac1638f0b056631e21cac2271dda023c13c806d184e029c25280431dbd0e4601582611d550dce9ea8e84864700ac75580370eea1dcc10295ed06724e9478a42df811e17341fd965c844f3be4113849d1d31089e2e683fb02be074a0b2c1232d29024e3fd87cb032e03ca047c08f1d9e024c4588f170ec63c5443a8ef881273b3c015877507ea1dcc1ff8f030ece0c8c77c8f150eae5b643128550811f089c0478eed28b6024c78183230b063be2049c227011e3bb4347809307f60ffc77c839125f60e62047c007044e07d40b28ecf00563aac3bb84010eea0fd41ff808f1e061a0c32086590cb6195cbea8f151d2e3c2c163833f0566318a047c48b044e3b3c0158eab02ca391c131802d0eea17341fd83ff0ba212a432582df1d320e6404787c526024a241ce820485bf089c1c98322844f0db4767802b1d5605947238263005a0fec1ff8ebd072e0e542518eed27de200498094f71e2a3be41ce8587040a51ec3258f0281273b3c0158eab02ca391c131802d07f60ffc049836d044e0b7c75e8395031601e477693ef10024c04a7b8f151df251ec1ce97091e050b7e2e683fb00e60752113c3fb07fe0e5c03b839881273b3c0158eab02ca391c13187770eea17342e8809300f601dc7768e99044e3c5c2cf83730ada303c6c282371d2e12a49b8865b1e05089e3ba96c28127024c78b82df044e3bb216fc0931e2e3af4767802b1d56059472382630eee19ec38a880709ea536c1688e9900e239c416f954d1e211c5675e867b01263c5c767802b1d5605947238263005a1dd441e8ef90e2a3c54a7b87f30df613d4a6d8e9900e2161c738875f05be1a1478847158ee65b649f488b10a523b7c38a8f0281273af40298ecf00563aac0b28e4704c600b43bb809310024c04a7b8f1512ea01c403c8e711dda1ea445a89511e224de414649759d9e00ac75581651c8e098c0168ebd00a6024c400930129ee3c5440387cb1d32023c0cd808b0f523bb403a81111ce11ea674b93e91df10596767802b1d5610042e683fb07fe174412e816500d2) (ReplayFast.packedGroup 6 0x1b6431f873b02320c4c4a89026963307dc0fc841d08052c364e7871f14dd29c64e4871f14d529b648a871f11d9297636a84252fbd295e21d8a53883e4a82514c25f04923dea50cc141124128560ee81db141528260cf8f38940b28147c1819f1e8528160d1819d211d27d64fa8197033a41ca4facf4303223d4a4f5c1db142d276e0ed88f493b3182400b801d2852074c220810693a307640ef8926939b26ec508974313ed271e0af9724937f0c3c18d8990936b28444c9c3071335263e19483a32a39261e05097c692ff07d40fc89c692f31d4c44d49758c76007428484c092c711044da43ad875a0e9c1d18926875b24841d689ba92a325f438f899491f3248438f894c916b25f409d891a9163256c452c71f12ed22864e9872314ad227638e89c491370ca4baa48978e6a533244ac74b15d9224658c8aaf15721b1455d488785de124c174487f85de5bcc2964875851218e44a948498876559a3bac01300121dd2423c7c125ea210e24691ec901311049d047f18c021ea624685048eef110408081ce8eeb18242cf80fd03a11d8e29281810b311d7eb43800d25d11d3ec0d86b32c1d056614d81588e8f0a6c96e815985d24a7c0ac82c48e5b182441a472b8dde4e32392c47109911c5630493a1000e074a15fc2bb057e100a087c055021e50ca37fc2530ce9195603986548d6702cc022800682bb1a1496986b302b91bde03a92f482170154014810a8d83181ca3646a182de05e412046778cca1e3a2b4c6b5016e1302003c0070ad119b6003963c8c93001cbe84645800e1cb2320c0072cb1188e003962a8ba7001cb1845c7800e5b9a2cfc00728d514b600396328547001c1514493800e4d72233c0072b31114e00392e287ff001ca9343c7800e4bda1cac00726f90e46003872a82bb001c0ae4381800e1902012c00700490dc6230980e85e74bcc31784c085bf0484b2a422fa4e62e540ec8af2845b178ca9f41638086120a047c6352fe50236046808f1d29050e341827d2cfd045e0d2873c811f023c0b18e90811f058c046802b0ee6045c047807f0516050c116879d0f8214342e683fb139a1be2116c20f08020fec1758bef045a0e5475b422d8056016423382d91d4e2ce408d8e59023e2a5a0a1c2f30952083c20083fb1d663b8474082eb045a3bca047c08f02c6045c740822f08020fec1758e6f0356050a117c40107f60bac107802b1c660a2c720822d8e060b645fa41438b9a0fec0ea806f28cd023e046822d078e045c107802b08020fec11783ff08a60bac0478e451d763aa477b8f0f0722019c16c861b0e06050c62d81e7063d023e046822f045a045c1ff845302c60b7c3ac808f0b0e0dc495e83811cca01ac0d580430145023e2e685d1011d114e3ba85cd0ba20bcc77b92af270214b21ffceeb05be1d642e683fb1dc2161c0e942df8b9a0fec16f422f845e08b21c0c02b1d420acc1c043c7873a0bcc95e439185660bcc1c0d833257908be046876105e6174c2e685c70ba24af477a866529d222ac73e81c32c0508b608b820f005610041fa85cd07f608b411783c707023a6c0e981d500d606ac0908165058a0e4472643c7805610041fa85cd07f63a7c0e981d500d606ac0908165058a394c1c8c2b129790e063a58117041e6132117ce331c721d243a593d0845b083c015822d1c6638c47228e390c96114ca0d9834845b083c015822d070208bc32586490c8a3a74ad58ea4870300ac3ba85cd07f63a6c0e9806b03560e340b292af1c9a4dac75b422f8056174c2e685c70ba208bc98d845328361a14753422f8eea17341fd822f03a601ac0d5838d02ca4abc729936b1dcd08be2e683fb08a6506c31a868503a6075403581ab02420e440518e5900165dfca6f422d80561ddc20085d307ea17341fd85c70ee63aec7548eeb00ce192c0e981d5092601ac0d581211e1e059405192b3058a010cb77850c841f00ac13082551d35045e117820f27b6045c7228623045e39140158e310b9a0fec0e981d507120f1c720870326d638a41c0822d27fa38da1c0c02b08020fd416383ff0701045e9ed820f045e045c1fd85cd03a60e240ea83c7023602343b9879d0ee6186c7798703161a1e7a08bc4a91cc63b84775859f022d188e7318e3b0b3e188a107c5cd07f6083c0e9464f8c3616ba107c06d04f210041fd83890356083a2cfc7750ee61994764455184c2092475a44678ba617342e385d105ae4c121ffc02b1c620acc71f439d805610041fa82c527fa119a1c8c007007a0ffc2e8811d01665264051422d9c8200ac7188261007619243bb87730cda513c47c889d09864b44980822d2bc6081415386df0cbe1c8c72143738e4608120b1d5090b9a0fec0b194f903a9089e0cb940482c70234179816283ff092412f8e3282c71ddc9bc808d02c607fc35587730b9a100477983fb05d617442ca83a10f3e080c191847707aa0f6c113432386461bbc3738d1e8647343c3748e12844f123411382d91d65089e5b58cd7300a3322101cde928c233d20ffc1631d623bac33c86ab00563a7c3bb840107ea1dcc12382851c7200b402c81ff1dca193c15993330fe61bec115867505a24fe477341ff8cae1b6436b84e90589058e2e685d111620c8c1c6808f85e6165a046cef902c600ac755808d04be391a046c08d1e06023c0ff81630e9e091c113802b1d56)))) (q (q (ReplayFast.packedGroup 6 0xb5c4e9897707b2413a4a8c80908861e0a4a0c79f203d24de2f1871d2cd924860ed891a91df078c4e448ed83be23ba469ca1503c6250245ac74d0ed92296464956e914307d40fb844112cd21d62ff87969023204450c8936902304f409d89c487730ee44df88e9062224321dcc8f514220c4c4c143ad875a26e44ea83b912451e0e3c1897b13360c444d747838dbe260c18289908dbf0bdc17d8a108d530b6c16c904c823b10ec08e40238652008a2a8c40f052a555a125c74b13e1083e0fa81f3041e1544751411d811a294c316863f023a092c3c192a108361aa439d800f03e6007445288f90dbe1b1c58646df8dbe076440889148d53092c35492a1083621d43c1811d0c5a18fc0db873b116a0e5c450855e916b18b431f873b001e07cc00e88a58c92048c07048a18d520f6c12581ab002e52ac44ec12128f91e0e0fb81f90f06106c20147838d52092c08e81f703f21e0c2014875801e00840d881528f07113c4c8862d03ea18fc0f9873b12a245fc89f8705049248bc14289528d5318d431686a90d4607d40f988748d531aa431cc1f303ea18ce31c82470c651b7e0ee8a6a8d53047436f86c70d5225ca36fc9770d532fbcb9f4649856a0acc7f5424b823a092c36f80ab08361aa43c1862d03ea18fc0f9873b0c92254c159913e8f0707d40f9895111620acc7b5825321fd1aa6316800f004218fc0f98bdb26f61cec354895111f21e0c15990808f070acc0ce8f6a8d5307cc89f86a921891b7e12584568d530acc45a424b823a07dc0fc8403089e092c0f981f50c725f1c319c6350c5a1a921cbc8a105531c7c44e424b889e5f1c4bb89530d8e25ca08ed2a108362ce408e82a9089e5f1c60397c7049618cc31a81f50c7e07e41cb424b8c7618b40fa81f3049518ce31d862d03ea07cc4ad824b8db2092a154c41b080a0aa45ed863312fa256c18689ce8c672f6c31988a512a20c3458646338c5a18fc39d8bdb03ea07cc31989530c9328a452446338c5a18fc39d80ab07a22f6c324897712be17ac3c188c7249e45d44b442a988361aa4010800f02a602ac1d08405002e18cc1e789210dbe34cc154894d11f2248c2f587830652233440c956d126e407c0c6981a855318ec31686d9027618b431f873b001e007485b8a6d05520ac446946df8c5a18fc39d8021001e054c31d8017003a23b44e9897d303614240c686df01d2270492880cf145a2712490c021001e054c31d862d03e600744b5892111da25f428486df01d227040678fe892d707cc316863f0e7623e489f49218c5a18fc39d81f3027641fc83e8a6d05525f2a319c41b0c5a02ac31a86330d4a07d451a89208c67256c4bb895311ce18cc48c4921883618b431f873b0042003c0a981f31242256c4bb891902761c7c83f4921883618b431f873b0042003c0a981f503e637bc5248a6d11f204ec490496782020ba2354c0ab0742106c202862d0c7e1cec35483cf12d6259c31d862d0db248e24b5c9c9128229c453589e7027617ac19493508d5302ac31f862d08361cec4b5841b0d5225fc4c2892111d926164b3864892ff077448c464983ea07cc324496783ba23e2354c1f503e62724538896f0c9307f4524411da5422ce420d84050c6a18b44bf811d050a1aa208ed2a108362ce4202897f089e2ffc08e89990c92259a4b5c98d03ba246a4b3c9950c5a18fc39d871f12a6261434f922e8c930e8431d86350c5a18fc39d8967036206ac0db9775138625dc4af85eb06521c7c3c188cd103255b44b5855f0c9250ec2e481d293ff43cc12a911c92cf18b431f873b03ea003c01081f302a627fc4b3891911f207f469549679c5225dc4b78633827617ac38f86330a12259a714c1fd027637be0fa81f320f2095483d49ff83ba24644e1c1fd137b07d40f989fe9333106c4ad863b0c5a26f434f86d903ea07cc894824922d1248620d844f0c7618d4316892103ba272416785091386266437e86df0dde48d208ed2a108362ce4202897f089e2ffc1d0800f004202841e7937b023a24840ee881113910476316863f0e764a84202863b03e634cc08e8def11f20aa409d86df20f937be0f9913e9a67265445a89810bd60ca438f9350823b18ec316800f003a047447c834105620aa436f88d381d23f6a154c1dd0a1229c208ed2a1080a18b431f873b03ea07dc15482b12066047417490c5067604ec4a68923123e0714218883111a52ffe316800f004218fc0f9801d01c223b44748bff1a660f6c9bd88e30e7629b409d8fdd056241fa699c8ed0c5a07d431f81f311ce07f439d8a6d1a5744b412a90fa97ff23b4316863f03e60a1439d88e703fa29b489f497f801e00744bf80e111da2ffc47383bd180d2ffe48a93ff11a21ef42f588e911da18ec316863f03e65cfc36c8d3318e629b45ff4c73a20a0ac47fd497f8c7618b400780210c7e07cc4bf8c072e7e028436c8d3302a646a48829091116a0d0415889211ff6077408e960f1391301e603863b0c5a07d40f986d9220a09248a34c078c7618b431f895b12ee1cec38f86d9235125fe31a81f50c7e07e40f98bef2e7e18e44ad8397877e0ea448c895f12fe505c1cb4bffa26a0cf43794bef8c6a18b43514bdb83ea07ccaf44b39a542106c007801d02120384316863f0e762ce45ed8119161a409a5edc63b0c5a1b6259cc00f003a0424070863b0c5a) (q (ReplayFast.packedGroup 6 0xbc60fb81f3283a0472127c2f1049e45a41268fb4849f099c1278f7692ff108c39f497d815a246a41cc8392ce643fc12d913092f717748768f4c92ef57f4463924f2a7525d628e85a10b3125a6220863e92cf52bc4b1c04b0abd25462fb878e929b1d24bbc94c08c8308443204947851e01041444941808e4dfa2cec7850b391d7e0d6875e924319a4765491f81ee0accae64915825205aa29ac5e5028214d2486c00925e9241e2ee871f267a4b12202c3bf0e3e0dd420249018cb2195c3c448f987a21d62475c485090e138627084d50a761752474c35729a922ee006800903191d1e02094e2866b04e40e54239887a0a6c17482390ee6109419a972307fd0cd62128773087a0a6c19a87469163180ca86489783b2276a15fc02b057d20c62d188969053050445d47d780721f5a3b1c3a7300902c62e480b08dff016437f46c18b421b02398c60b0ec51bc62f686f08ad317dc39842a387f20a8a26fc4df0ad11f960158e9a8dfb00ac718463bad3e4a1a25cc7732ccd0e0e21e83828893180c25c4405881e5d82200c3b50fc90ee601596a08427195c109435380560d4a151c40105450cee21286d51fb1005e1dc81f9002d0b561d4893a85a723d401081e3120d005e00b83b905a6248c16a8449135e23ac18c81d912ae4a3448f42d5ae92023a169c1f503ee0fbc20e88b1011f266c0f180211351005e1dc81f503e623a441880170dfa28440fc8923142e101421085eb011e18ec16480c101ba27dc4e686c5118e23448bb91390f7a0b4c16a81cb067620a231dc1f9142e284431d862d0d7a1b5c9ff88c7249e14244978a0a8dfb0c14480801d83f2008200bc83105a218ec31a81f5002e007408386fd0d5120c6474890d05a220c450888f911e92436474890d03f2248a486c4250f3d07e60fb81f90c7218fa47ec96111db078c4b748e9883a5f7c35e88ed124623a49ff88c7249e23f418382ff03b225cc946894691fb489c47e46a98d5241bc16b917a91d324541838a6e90630c0c182890c8c7f1dccbaf444983ea568448e43b9823a260c224895307720bf447488a112f5112608e8983124204744c18447089225044bd97cf130e0f4c1ec897d03ea2604194863b0c6a18fc4c487570dfa1d2c91386ef22f223841698830928304744c188a103be23a249dc3292e49248e31d862d03ee07cc16295e72fbd246e0199325266524060f18a648c7318e4476800f12360fbc476800f0c6a18b40fa81f703e622843c182c50246240248cc96103b6246248dc96112e60c144508956922318d431681f503e60284480c6a305151a9635281f5137a0924130916e91a70484a1446f591a6285449346398c72091c476800f0c6a18b435288a1087e1bd41f1891103ea28d40db86cc8deb18ec31a86f503e6092412a912b12020b6418b89ae922318ec31a86f503ea07cc87c90f512021c0c17e89ae90232c6408e400f91da003a0f3c3a306525db2070c81101c25e4408481e72b0923e618d899287733db418a830b1305038e29381cc801f003c00e88f901c60ee2480ca110dd2266a477c5a52cd5038607088ee91f307dc0f988ef0772109416248ef83ee07cc20f82c50239204640888ed8ee6295a408c8110c3604244ec80e103b2077cad08a1113f6249c37381a911c740c40e190c0902317c4304861d0f365d240ef89b481c30424007801d01c2038e52e80e2875b06bc1f142a9835606dc2cc408f811e26ea107d7df105e083a047c8ef0043240404788e3055223b4316800f004218fc0f981552c850e5e21f96cc85530aa44718901011e110c316800f004218fc39d8153084e23e492883ad072e2044741843f25410aa6480808f08860aa4488959307592446471808f08425a64476c44312810aa647688e31202023c15488f98c5a003c010863f0e76054c928839711f123b6480844313d62532471c901011e110c316800f004218fc0ed81df2b26238c152891f12820f7c0aa873911da0bdc4904901811e169430384430c6a18fc6d481770eae16642e1879f0c3923e6408909491db07e40f994269163568417542a98bd6102c0fb81f903e610841b183610e2604e43bf88d10f7a4ca4162424b8c12074a047c08f0496076c6d4894c8497092c0ed8da91275092e21781f703e6076ca6088d911924ffc93686bd03be36a447c88e30fd20b3c48d82f7123d023e04783a103b60ebc1e0892311da261c4af408f885e023ca6089e122ea28f2047c8d91192076c221808f04960aa42f688b10b4e259a458c74b12450aa60ef8901059e110c93682a903e607dc9ff86bd0fd21e0a047c60911b223240ef81db0c7e18d43aa84430c7618b40fa81f903e6254404781d307de11044b488b10bda1ce437e897712c625d448889b3072d25de9ff86bd2fbe1e0a4bac96314961bbc90e48b18c12074c1fd88b112d71e7cb044969929a247c9ff82f70d7a5f7c48d48b18c12236446480210c7e149c48089750ba9023e31f86350eaa18b40fa8017004207cc0c689692292441c124896b12ce169c0d681a90e72023cbe98367116246ca4b5d1b70c2e46724b4c021002e063446c88c90c7618b40f981af12ce17b42f78901059e1b5c3c1811f0591240648a92d71201259e3cf866a92a3236c41088d91192005c010942927464e840af818d12a25f7c35e93ff13e2258c1bf888105fa) (ReplayFast.packedGroup 6 0x245a277c2cf2d1626da0e2c5eb0876606c22f8621039207142d381a914b228c47ef909b09de556a3a3d60f01da18242328463126628acac58a4c899313243a38da913c628fc4c08a5e8e8f132444b8a07127a212453185eb03b21d1c482474f899217a444f88ed0c1221b44998a630e9e297a476c89f109623960af981a913f132444b8a070d4b119423084630c061a92436c5e90992606c0af884b149e1d1c2d3890503b224f2425c60312291d1e16784c90baf269c4918a3e8993117c23085d70b421d1c44f84c310da606cac9884b0b0a161c91d84c913be262c3a580cf237e13e480644c98bae227c2f485a508be119426488e5027a14cc433846508c620b4302891114992396488894e8993132444fc89f10db175c2d0886d12061694472813d0e8e117c230981b2b2616142c3818111e21d2c8df935f2141227e2eb85a50b42117c23284630a1228c449885e5027a14cc4338991145d212e2eb85a10e8e227c52a8a1f2c1e0b3c07689a514761bbc425489f8bae16843a3879b123211942318911113e219c4168605149913262f0874708be1194231955b04521af438984c890db175c2d0886d0b4a23f2436c911113e21b442785d70b4a076422f8461125a25844a4489f8bca1d1c2eb85a508be11942998531027a1c4c114894e8e8f225c3a389fc90f718e4ade87888e8f225c2eb85a512521684501959313ae181444b845f08ca1184231887b274203b427f885f10d21d1a43dc46108c610a4220899d0e961bbc95545d7913e181c44b845f08ca118c2eb88ed10f627e406384cb10a220b430289fc90f723b4303889f0bae076447f80c708be1194231887b0c0a24e247fd60b126123b644b88ed142623b405c890e91db181c44f889711fe27f444f860711da24ce2f8879b0c3923fe49985d78bae23fc30e49338dce181423084630d66217c27e48ff912e23fc3cd85e913f123fe2f585e91471227e30385ef0c3a142444f889712a61e6cac9960b126623fc48b88f1086617ac4af4933932626040ec893293270764492495393fa23dc0ec89292b1210a44a949818866254a44fc509112e284c48781d92c16252244bc897113e26024c8c6051059245623284611229225e44b889f03be23fa425c46108c62644280881b109506562f781949323117c230896092eb181c4ba498d83ea009423f855a93131cd494a4987ac9a236244fc89f0a1228dc44b8a2e930b02342ea48978c0a118423188969307126c97a8625001212124b7c4850de1227e44f896f113e26060ef890e92e73b1c2cb496f88c2118c16789b1148e489c37786052505248e2328463124525b6241848100125342257c45f08c20214257495d89025f143328788899313244ae853092c31a64256489f83be110c44f85e9059e0c144b0495f88ca118c4af496188ca118c4d0842f12bf18143ba490d921a120a44fc8ff0c0a227a4abc42f08ca11844ab495b8e925b5ca6049578e92530430196d692a7495443188f48f071f443c14939ac1624ca493c4352699248e91386050fcd24662f585e514b1245635988730ae124462f5845f08ca4b5c38e934691fb076449c48f58c0a118423186e709f91d3e22f84630e9d23b622f8463149a28bc3a78a4691cf119423087490af12286373934c913f118423188ff11ee243c44bd7010dce4a0a43dc87b0995204623284610ea615e23c1c8d929811dd63f392548e9f1b1444f46a58fa21a923a3c5e5027a14ca352c8730d491c56305946e8deb106c9b146cd8d9a27fa12bd1a51f76095c8b746df8dbe475425391f68dbf12ac25491c08d67118c23287d08b6b16d42d986a58e9215ba350c6ef269919b61d783b507522dda322c5f10f1d18f6304835b03a518e627197c48c6b1774618952e8c6710dc9cf958104620ff43a2974505d518b60ba958f037203e407e81f48ba7040417645c78b8e04ec0a08ba68b8f2de409e8d488b3f048cbc6423984ea1d1a007c00f047114b600786b28973003c3ba4467801e1a820aec00f02b9114e00787148813003c3a743ff801e18f2120c00f0481001e0078006878f003c3364391801e19121c0c00f0ba50d6e00785c685e3003c2cf420f801e14b20fcc00f097107de007846683eb003c22941f3801e0ffa08ec00f078d0386007839080c7003c1c04025801e009200ec06327e9005e02788e8801f003c0fa801d03e618ca007c01d01c2003c00b830d1421038600e82470c6a047420e820f01c2113440840e1803a091c31a862d0d49023e01b8914804317742fe835a803b00740078021011e07e408e80e1122223d2047c0e103f2047447a86f5059e1e0a010c01d001e023c010811d083a07cc0fb82c705e213a4b8640218c6a18b40fa81f300425e1a169d7e92d820d9a010d585141600844ea8897124e0f644dd8329142e0f644dd83a12a3a25ac500408f811e23f408e408f801e22844cd86df002d003e221800f05a6228404782f7002d0b4e00788a1088607e43c1400f83be110c00782d28043561447a8a0b1b52274200ec92312c223b400e8953081200843b980e111ce22844ab829512e618e49508919084636a4ac4895b12be5ca44b6402191da248c0108960803b248c4b0801d11d9248e08e82a7002d23f620e892291db23f4476896f130207844734981823e0bc2476c8ed12c210ec40885cd03a9))) (q (ReplayFast.packedGroup 6 0x27cb0784653035151e3ac8883062636844af85471ad5220e3ac8c79120a31ac2a3c3a91f1113be27781df1912220c2a38dc692471d2c6bd4919927a24e2277c4ef1285245e4a988f70696245c20e82bd129255ac4c08119023610e420e956b28ee557414d82bd0eb21824b07981b2cba5e2c08181a71e4a0bc406f80491246157c48c8fca9303257c18c894e929323dc48b834b0e1e25224afc74b1b41245e48b85eb12be254c14d88f7069636a440488831af6371c08c8dbd22ea236442988c92a824a4435e964b1a79239e4738c1d063237624afc9310695254e47b834b1222254c4af85b5196e0c2c61f84392ad649d470883f11ad21814bae9291202e367a4b0c96117c20c4c620496186320c2c65c495f83c232dc17c8d1c92af255c68f831318b1255e18382f91971254e48888f7069616d44a98d1d2aba35a45d4841d057a367c8ba8e1092a7107417f928d187d253e3a58c0e929325245f883191a3d252618382ff188111b62ff846c928731641818c88927b0c3c1898dd89273322418d8cb8926324c4675831b1a3d24c618183071bb124b6b4188da92530d2c0ef8dda924b17bc309898492471f1cb8848838c1211046d481d503a635ec08182f11b8e45d446c88c924da4a4496b87131a7a373c2d388828a8f151c6de44cb88e2132a48cc71f0e3a3582488c911122f077c1a54915a44e3842488c34b03c2375a487c7b510f9242631a8cda920b1d2c63c49038d360ef43b8426f84de5bf247fc74b26e523f636286c7194123de1a588f583be1aca473c31b062a310238cd2271c250fb61f68486838b071438c47b1838a1ec243ec1c510f91eae0e287aa8f6b07143da486d8e96364a359c6b306961bcc5ce886d1796239c1898b5891cf0a6c20e84392c1e606c0829477070a0234201486d8de60d2c5b683071795219e34c876e905b10e420e829b281a51da408c13b027a3582379c1d906951ace2da834b03b22f22352c5fd1779175e2d7943a8b6b07841a544ef861e5e82231c71d06ea4b5a22fc32d2d210fa6ab2823d00ee51f21a5c46306962bec22f8adb07d22cb43048da915d610bc3a584ef11b62084440830502be20ec564445f88be1dcc1a58afb08c60fa43048da915d610bc1d7874b165a13bc46d882106220c1455a8ac92cea1104193962088bf2cbc1f484630bd636a4575845f15b63fdc58e4537888220240e9846582da083a22fc34b15f60fa42318da915d61d641d7874b06962bec1f48b2d0f3e46dc1ec831715390fa61a58afb03b62a1a1a5c46310922cbc1a583e9202a2b6a1f4c4632522231c40e981b1b52057c575843308bd0d2e59784190bd62a1c1f48ab508ca2b6c09d83bf25221c7c46688d110321ef4379834a88cb2ad421d92450a6d0fa6543843b083a2cb422883a108ca2b6c09d92912972231c1f4924f09df495458e446588c610ec20e86092d3e606c2288385165a4914232808d2ce9119654e83011591118e595846508c62b2459584390bfe0774543927515b610442778ab50b6a2cbc31a92910e3e2bac46388cd057a05d41e8924f10320fc49cf8399153a1d140fe83bd2a861e522dac4ef156a0774543841f251a14de596830d153913be58e843903ba2a1c93a8adb0bfe0a6c20e8a1d28ee4a3457583a108660ca4a97874b0c6a236c46e8b2f10421eecba7837b165a2c4c11086e7281603b43ea44639656118c232c1e315f5118e59585ff03ba2a1c21d927515b62cb417d8ab5083a0af49468aeb074a2a721f6c00d0a4d085e10b83ed12cd11863328480838b07142ef846508c6078c0f0853711ee565c23084ef11b2267421f952f1246277229bc43b09df07140f085df08ca118cacb84ef0a6e2364ac4952f120a278c4b285d68a6f13bc0e2846508c6565c46c952f03ba2494ac9893c89df07142ef86a488c3119423181c52b2e21cc2ff81dd03c624a43bb82a512ca057c503881113ad0726150835a838b07140e48a0d08c2076c4a14461838a21b40e2846113d207140e48a0d087e56244ab8a5a88c307140e48a0d0e9654e446d925d03be242423089ab054a1ddc52d815f11cd11860e281c9141a0c14533445f8e9649c20e4c537038a072451985e908be1acc52d445f838a072451985e90d4907260e28a4108c2072452d8a670e924a9435287cf0b6907260e28a410a6e13bc528845f08760a94359860b1006074cb4f89ab039203e40c080250dde090423f86f9200914de0e289090a6e07644a14537838a23f40e28a670e92290447a8863254913be0e284ef128604f42f2845f08ca14dc43385328d670714230846310060a940768a411356181437786b28a6f07142328463105913be21d81c509de49d44e544ef8bca0714391853710ce13bc47ed60b14b523c63a781d48a0f03b428348ed8d6a4b4a29bc45f08ca050429b484f8876182c4278802913f027cb9580990049225e30581f703ad21de05981bb2cbe00f4012482d905a21b63028a40909f14b40e946b38d66217c283474f81fa1d3a425d58f0e8e1d3e07c80248e8f03f4ac344af8e9212ba264c22306fd07160e284c90bca23b2277c46508c6180c41644af877e1db20e2c89708ca118426486030e9207142b7925d11b6284c95289fc838b13243a486030e9e606c0af884b11ce17ac43b925d109e236c3a381c5109228ac4a784ef095e) (q (ReplayFast.packedGroup 6 0x1d4ca9b47d58e92241a2b3c4b30dce159c9524493820210ec20e829b28ee4e3c3ea8a57256a4acc24982732c29298e0e895f50249295e08096e50eed28360ee8a57141a0a940f08a8094bb4b740f98425256a056252bc1dd14ae182c506844103aa03b4ac98a5d0966078453d8a5f151529760ee8a5714b9297e21988a094bb07845414a5b8d92378252ccc7111263212319c3cf0c65295e30589e51419294e65886c5195d294607d80ff00490d0e193834286eb0dd49624a0d941a29440ee8b6894a317fc50681dd1772177c49f44c9a5221d2c5bd841b248a11445a083a1099128365288a0d14a6564c40180ed03ba2d8c5b58a5588664db2529c1dd16e129460ee8a0d100603b42ed8a030bfe24fc5e04a4f8f3a48ea526c1dd03c229da525c1e114e529260f08a78948f072c2378f86948317f450947918bfe1fac3c84a3f813a0a2a51ec3b1099128ee21a976290fb20f443e4a398c3e332251bc9d916e11aee35d84c0842b1cdc0a88214946b5fd40924a338d8a1b2463f49c19382165235dc6bb0805272602689c891cf14744734a03886a1caa112c433044927fe501810913fd25e621095328deb10dc37a463d887e18f245ac43311691f5e14d84f68ca319443eb40b18ba202c21a9d477053610e420e8352916b05844bc487f876a22d20b5c44110fd00de01b816a946302fc0124a2f8d8a5da2516c29d053e13024b1c0d905924c0c4b14a2b85ee2d72514c6bd0e0d288e0fb81d2943f00fc0924a0d83c6283250cd559142f4baca054a1583e60b2a506d5931419284e21a86ef14231fac3cb4a0d83ba2e5c5c38a0b8bb611b2503cb210dd22b12501ca0319de0c4c6274a03860e0be46464a018dd2372a4ffc31b2b8a0c3c62e49fdaea2274a4fdc6810b2927e68cd920c93ef1b9c56249f1883a54d24f5d3032c0e0b1a4f4c26d04be44c24f3c2651f75278e1ca82c493c3197c1b449df883a4e2c16249dd8356069c028817093b70f6c14748978536107444b47878f0e1b3c0e6435386a60b124ecc6e716d5275e28e8a2293ab195cb8f49d38876582cac983e108a11ab631486ac93a3006c0a949cf8a3a27144e180a2939b1a2ca0f49cb853a02fa4e4d3c729d21e3a4c0c78513012716021803f0ab5270e035806f28dd27069c88596937f082431149bda7b626f24d7c2cb135e1b5a4ded83112830a3cc278286912f2b0c4a082c684df006c0069759112d095e12b826f1f16096c8a549bb8b82172c27849b98c4a525a4dbc29b2d66029402089ec936b3d1416449b3a5aa4e4c2cd49b19e42095478c49af8596198c16249aba5825bea418c5f51061244639b8910935314742ca807927ad269e18d8303062a2fd24d2c6810b350e462fb839091db12cc27f41f991da07e24d0d59314f526769b082c891cf10942e185230f16239c969497382ee182c4b993b692d30a6c4b4499b80864f1a4ccc2830591265e021804d03752656aef8a8502762b624c9d3030cb643c24c8d7a514f9262e1e197a293030b2c164804b0729255e333828a92a70c0c18d8b708cdb02ec260418b831619b24a1d657098119b63368942929333441d48cc2831719b44a441838316060c012494987860eec5ba4943970e0efc694493da762350c38e8d3a927358d41624931876a3022494c5c329a509be1378256923310bc21a97fa922f0e5405f46df8dbe265a488c47d301523de9ed87ef257523ce00d8525039905c60bd817091cf1b4c39f4883866618fa406d46327c11fa626086370c5e1d5a399c3f92d3e0e52329c60b088207540e98181041d0dee1d9945482e305c40124347925e489c5e042e180ea009214cc7c30b310716ac9860b038a110441a958903aa074c081818103ee078430686b128ee107414d81dd14f62a0c17083e106a60a643f442e1883a0a6c1ff820b05331af416280c101be2a04399953110a10716ac9860b05c20714b05841d0876074c922845102be0e840f081dd14f229ec53b8329086208963a593872a5d07160f097b505c20a9c0f181c50b46220a0e2d7b503c6564c571952f11b6208446c88170fc617fc3a588f31582177cac4842902ee091c40681bb037e04e41d083d915a6104419495570686072c1a3837b0532194c01982252e6e0712406d7b5101a220e5608aff15f217fc4979319263d20360bb860b28de0fae3e193d685c3078444197b52f92078cac680ed2b1210a4ac98ae315821d2ca9783b30446236c46e8821101a51541f582e10dde2bda441d5930c16582c21d81d302be10740f084510742077453d8a7314ee1d2ca97822312591ed63a2924c8de7107c15e45b588ca03bc3cd841f06961ed42da8e210de62f24ab58319187d1ed623280ef0f360d2c0f08e21060e3472311c62b293a0d9a096c01b025a5092077c34b12322444232834b0f6a077c6d484250ee637646bd8dc701de4a5436a87131b621a6430294ff1262239c1d4844105364a7c396973d1a7a035c31140ef9bb236a46bd8dbd096610cc45080ef01da202467547b583be07645ce47718e461dc22a3c7b5100d13be36986cf00c511961a5846509de32ec1898e2489df13bc23288f7069610742a38e25063255ac62145479a420c1c71244ef925211961a588f712a6245c2778957087225841ed956b07e20fcc23282312ac511964ab843912c20f6c93a811b0a8e) (ReplayFast.packedGroup 6 0x261e37784488bcf03e405081450371141e05083d30c5903260648dbf1c0e003c28389e1060a341a283ce070622328a064c00f0192141c6ee8ddf08325564463924f2d7a5e5c676876512ca375c8ec8d7c8a0f032400785071452389c2f3876512ca27847108da51c12261c8ec4a299452278614d89e0945328a42f38a2f118e493cb808311195928a61888cbe8a0f003c2838d2314860bf462247ed889646c2283c0c90a0e179c51788c7249e5c041828d108a0f0c1469240c9801e28a406485070fda20ca540c0d303e605c404a81be9067307c67683011bb9141e60f8ddd061a322a064ca29001e141c3f68a29001e377467684350dd21be46e480c91afa1e943a5938d247e03b4ac68758819302846e4860509660f4cac9862d1bae03246e845079bba322c3648a8119da141c2f4876512ca375c6e48d7d0dce550441996ea9503377452ec2fb191528a60078a2915022a743f68a5c953b311417e8d228fcf145c3f396ea950329743f6850e94bb297462283091979297618b831117c528a60078a290fda003c5148a5d0f4a1d943bb89651c421d64b52815f1b4a0ebc8db972507b20ca46b64a5d801e28a43d287650eee25943ac974702be5a94a9c88db0622112c4108c7b236e22041ec8c6c945328a4521cd230df238543778605085e1e9491388db089620848d883d307b2369459c8d6c945703b49b64a29885e1e9418286f91a221b9c9c680ed2b1e563466e875924a5288e2089730942b42e4a6b882893c31ddc4b28441020205b40b98a5703e61f72493c44b235920ae04a80248fdb1ddc220810102da05cc52e4345884a0d120f3c14103cd1d6e18b812501422f8a0a2c145029600920f3c72303cd143e18b830517e5141e0678c8a801f003c2864503875252fa267c15f0993180c3a4927f259248da15cc6030e9255dc93f40c98bc21d24415400f8192003c05c84c90192003c167884913b2133c5b48bb1177610d4302879705f623645aa87e311920ae2267c2cf2c1e03b44248565099e140c20c86052ab22dac463924f15910ae69ff86bd24da1c4c20c85eb0e3a4b145d98b7b24a2143c15c44c98192003c21d960f30360b3c42480ed02be13245dc8bcb17822dc4377922710c628aa264c50713b2140c5da8b69177616dc2f588d911b6232441092c509922dec30f8b8a8a07133c20c85028a0f180c3028bbc8a075564bcb88c710362782267c9d91786249c5b9449594865302078c48d0dde22c42b7815f0b7a141ca1440c9801e03245cb84cf17720b3c1828b688193003c28180c914fa2e845cc88fb0dce18145b2880901da4e34a0584330f762e1c46e95930b6e03ba064c503001e032408481e90fda4cdc1678b6517421ba421a8b990966489c9c6860511ba03b407887bb115e13f43ad85650c7e1254514475b973a10345ca463fa7424e8ca1483f9030e060450a4503801e140c31f83050eb61104575475b885e288c373875a94474e84076938d0eb5140e00782cf14462dc45e084b30dde489c30288db11ba20843dd8a2b1796564c5c9874b075e140c07682d72c8a50a2515c40d1759288e064800f059e28ac540830516d62d8c54e8a232e021d2c07688db062e4e84a148821166e0fe40af8187030222040f9928b16c12a06217830516d6495437388dd0f7610345864a2b859e10fc9d080ed060a288e5b5842f26d9206643488288b7f1c4ca7f40c9801e03245d085bf0c7f077c54545bf859e16fc5b840c98c7e03245cb84cf83be2a02064c63f165a2d4453e86c90192133c17c8b64899f20245cc80ed0966181437385e92736133a3adc1df150518fe31f82cf0b7e2d9231fc2cf062216fc5a544cb8bc212cc26545bf8b7e28ac5d045bf860a0bec5a8450f82724ca2206c60109661d6a1a1c60b14450afe86585170b7d003e287840d0c7e10745e78bb7174e10e414d9477074217a45df84b3001e2f44362841928122334467881910ae550406081c315860d4c1628b8103f60d0c15f400f979e18143738b2f11ba1eec28180ed001e124a5d3c40d176e2efc2598bcf16de2efc30284350dd61e5c9a688dd01da1eec27e8803179212345d54b398e960ea459c8329262118fe5e78b5b0c7e0c4c544463f8c7e2f3c5db8b5b0d9217a40678bbf2a8221449278b2f8dce16dc1528bc88c7f2d6c5e782fb16dd10365978ba717de0a6c5cf8bcf176e1104080877705d22efc03b842f24aa2364464840d14ba04c431f4bef973e2f3c1828b6e97b704c41ff4ba7973e2f3c1888b5a971b1d245b64b758e922f325a0c5ed0ab92cf6160828a95f72bec24d47838a2e1e0a59cc4112aad2cbebc08a88965b0c4418d8a74965710943c796ff2e212c76b4697109633109436986590f1d2bee37b8afa96270c6c59e4883853610f44414b0d972a0c145b34afb8d0e4f6c1764adb95b62bae5b2895314ed2b6e182830714f9276637489d895932ef4c0d818924c22e324f0d60f16d603b43029512924f12cc4934695936a0ff44f044958d2a1a6424a4ab58d2657ea54ecbc9059e2db2206cbcf17a210345cf4a878dce29e63a48790920f47640b0890694e30a840124a6f9aee12346b94a6d82c21d4c93f4823904649fa29cc86b0a7127fe4ff95c2868b0b1c1a2878e94d7380c70f4a678e465d92512c42105362894b3a41c98392585a532d1d9120f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183a5d9c3b52a59207e94a86d5103e60225a1cb0d16852ec646f8ba790ca2e5e2fe860e9687078c0ee8b9908762f04922830116852cae8ec8b86961b17f4564c5df142528a61d78a28953b31ac632874914db176c3c84a5da9120524099943a8bcf10fc196958f079a05d4b4887470bcd29163a4895e8d4b17ec35246978d2e052c34b8177013606ea514c74d126d288e3a991d90f9e584a50fd1d915d126c63238bc2808b1cf40228a1e931b2e443a98bc88ae71c7c3b688b7117221c44648572930f17cc4c6446788ce0ccc12047439362094c1368fee8bef1d0c59744279f423edc2528f9486770fc4a41429f87e204da139c4270805096e026848482bb3eac904825b22bd005eba991b4800f0574212850b0daa4a544c3980906760fe4003835708a1001e0ae850b130e0cec14e829f07f2109406e86d5253e17dcb4486f930124a5400b818f2966116409280fd000e288c07082732e26274cb2d97e484e70f3cb9e828104e60f1c97a97329447063c2d88557a15206747d6400782ae012c2ab80071926172c0e9498782ba5ff428541a1a15206847d6440f881e23863e796ea91670364b0f48339066143e2878a9c916322ec39e48258012054a411c5d50f0e2912407ca2d0ba903260bc816f03e5005e0ae80c90a16037436a929506760b241fc8017101e207e1ab838a802f057419d83f90daa03741649295084a0af4a5992a3002e324c35585cb04b2582cb2e96a50eb2483a407c15d0192142c19d8293084a037436a929f177e2f3c5b78b8108221814aab8b912a6a0c045a347bf850e54ac148477180ee06fa3adc5f5165503260ae97fd01911b4651187bf0ee11a5eac694cb0e9d103e3018a6c87631bbc564438387b246da1bfc40f052a261a074d7f501d207d4b3043338666051ca76437b8c0622d43a9816110450cae18482f717e505763ad815d1bba0cac1bf83d72aba348c1c18da506f631141d9874b2c16385437c87592ae10dfe0ae8cbd179e0dec62283831b4a0ec4219874b0d2e348c4f282a50eee17e4710815f0f2a253446d882104aa0dfa34bc2f518890e0e3ad815d1bba187c195437b865605743ad967d1bb90cae0ae8d6d197a1d6c6ee832b070631141de86971b4a0ca41bd8d232c161ddc4e38e2086f70ca43a586d106f51a5e0ae875b1bba1bcc19543838eb605746ee83830657057465e8d6d0eb6377420f8bcf077e0cac62286971b4a0f843a5832926ea348ca2a86d19476207a34bc15d06565dc43ad8ddd083e042434b93752b2604043bb8e2111620e241c6875d0e9243f4897880f20851a5e0ae832b188a32f417a8d22865705746b68bcf197a103c3ad8ddd083e54d46d2832b1a460a5470a86052aad0cae3b182a51c4105760ae841f06561a5caae9375057a0e843688c6d18f60ca43a58433195a224c46d882110491b4618686d091631d0ca5681248da3057434b841f26ea0e8419582bd2ad6557460888b111b6208436848b1a3b2582c61f46d1982210cc3a586d1104b0df4394c15f0eed1a5e34b8a5d18b60c045f146d198060ca46084697865605741c1c41f25190cae0ae841f0ef20e0c19c843b248a1b44168937513ca0a943bb861f074217e40af832b0d360c3463d8cb708662532195cb47182230dc61f96a50866224cb9c8907129a236c19585170d2e208492e87b92ce222c43b684f511661ca23aecb092626174a368c15d070610ec92297990da22f8a1c1c15d161a107c9ba83a113ca0a943bb85f902be0e0c3ac85af15f65a9451484330f2a2384412837d0652356c6b488431a950e0e58689e50b921ddc152810102ba107c9ba850b0bee1dcca9a8747070605fc1c4954b0542090401285d3024a4acc9a1803f008609642d7855b0d9a1d748524b0d82ba29745ad8c6d18b610ec5758435174e31ec19483a72e9a32dc30581d302be1d2c9c24a5d82ba107c52e843b08a20e8417d8d1119ba33ec449874b0d325de252ec15d083e54d418686d185f62fca1dbca3b11b105763ad8c8b02ba063c06485f7076e29740808b550da20c3460f43b782ba063c064875b1a7e0edc52e415d8eb605746be8433161a34fc52e89e5054a1ddc2fc8dd702be37243a986e70f32236c92e927f2d6e3742586c75b02ba35f45cf83a706522c343ad815d1afa322c6768a3b11b25c5a0aec75b2b26375c6e486e71762108c5d989e50b821e945cb8749110a0574b494bb397621d6c6e486e72b261be45cb4bb18eb6372437395931bae2e7c69f83bf0e9216dc46d87b910ce36ca52ec75b14ba33b25d3c41f2b2654d465b8b8b17c52e5e3d288850b56487a1dbc101054a27943bb89651bae17e40af817302da35f46e4875304820ca421986e70f321f7446d83b7257d2e2e1e28b738d362532586c2a51b92375c373974c95d71ba4b9d43e787ce4a4a3adcb0d0eb6381c65e8aeb0202076c3bb8bcf02e605b412087dd06123112575c75b15d6348a3adcb0d0622328c5c58b7302021ddc0b9816d04821d6a5c5c31115d6316a5b9c1db16b52d5621196b4965f4ebcaa484f090df05141b24829905221bc51146d189d21f721c8c6d107212c3622184c303b6032235bc65f0d6e1b6a575c30505ee32f2564d6eb10c7218c2064a4392e656321a2c817068a1eca40ac81503cd0d161498344945f1d2490b968a945336546c388431b3d) (q (ReplayFast.packedGroup 6 0xa84683437f95a62c042ff897a80470614011841f057a0614011821583c2582c695834a8047078c0f0813715562b4c57f85ff082a085407795930eca2b8c0118ac0842b176457b4185842a1adc0c242ab9b46154465d41858556061436c843b0c1a0dfc3aec3d107150dfeb0585ff06fe176a36cc2ab030a176cb0584350bfe1d7428b86d88ebb050411687eb244e54a470b46b7ac1617fc15581850bb61bcc35b837f927e32cc7078d9d06fe386235bc5ff086a1adc36cc32314211ade35b87eb2a5247646cb46b7a44e206446c44d38c1e206444542ab830a0aac2698d1b1a1a3464b058d1718ae191e373927d2f06231a269c2ab030a176c0a0960b0bfe176c26985db0a2e08b42ec8d1489a725ec69042ab830a582c37982ab08da3362155c2ab06ba34cc3a98a9d1a250d7666f937315390aae47f8a9d1a3d08560c281e3042908ee19483a9105108562ff82152b2608ec21a8a01142108ee6748ce70bb233aa10ac5ff0bb6085411d9589085228043cb88d911be0aac432931e847708542ff87eb04750aae6438a3b1af108ee2ff8bb72a521c6210ac41119a2313c6748ce719de2464194889311b21f8c3d982ab217104de2ef8136830b0d443bb810102e605b41208124826f1d740c281372f69061619c81370bb618343ae8101054a08540c285af0f4a1aac90881dd03c62e8434c8b94842b0ce409b85db0c1a1d7415285ff0f4a08ecb5b81e3042a183a11dc7590db2078c49142159112222c92788c9042a08ec0ee8b2a8477376c3238dd8842b29646464137826e0ce42ed877702da05cc4f285c106a21104ac4875d0c1a08ec07d824105e205143d284d3042a18342d4901b038642b210ac173028a0bc40b685cb0b8217244c3847f035e158427897bf06ba0852269c7a508465adc5aa878b0b52138c0e083572f7d08ee19c85db026e259422089e50b8217fc080875d0c1a1adc60e8d5909a6078c11d4d5983c611b46384c1d83c611b46c0423b88da35d20b5c60d0a1504de19c85db088256240b59269065a563c04183cd2a7a05d42e481032c02051411d82e305ce04da0b5c75d0672176c220958901de1d742fd8abd03c65ee209bc13703724fcc0b5804106cd24b649691d88ebb0ce460e85db1ab2187ca6382a50eee106c9ba860d0eba16bc0ee87591b2a1d246e8846d1725374690787030f2136565ac8bcb1ac30c345a24d5b88da29ea4d8c6e71361356660e861f03ba11b40f08a7a9a871d2c3b74d3b83c22aca699c74b09e534ae0f0874908da13cc5734d1183c22aea683c1e115622aa44498ab8983b0ce4aae85da93cf03b452a42a191920a840f0927d15dd23f665c88fd197509969678c1d0485098e13189e71f15098e13197152211098e13182652261337603896f486a31ddc0b9816d12ca0404220809b01420d42649c101024a310e120850a8d6f108c3d28b550d6e1e2a4b3c35712cd30c6188830d15290a860f08af081f70a8407d84bd01aa02fa60ec68d0b350e4631286270721302618b830d155508ce04b823300f92ff6978945096f748c48fb856d21d12d2e1878be493d327a4b534a71841a59e236cc60d2d2506160c28b4a86a329c4b6f42158b8217242208151042a158402886d906a24fda5a5c3cb2e59061611884f7030a0f2c0bf82a116960092315d5f50c552d865b08b698e021c0c9044b61a4261c149054b4b841a5c0c3154b43a39615b486941598202110414d842112960374b148158966f0a6c21095ae961b147496d482b813620aa296c52d037d270696a89c094db026c0124a0d8142549240fc4b1065d176e0f185db103e28345368ccf03c6176c40f8a0d14da330cb058ccb0e92332437385df0f212af63f591d894db40545364a9d88da57ac3c84a6d8bce3344a9788df10ca177c5cb8ce6941b176c0f1881f141a078455e4a4d8e9a2ed2506d0151539207e2ed81e3149a2d0c40f8a0d03ba2dc45b489d9171a29b240fcb0d083610ec3068e2f08764914306881f03ba2dc459b830d16952d0e0ee8b60949b176c5264b0d83ba2d9254ec1e1158121669b096348d4318c4b8d45db986221645a185ff0d42176c38785df142635741808bfc8bb7582c62186ef0bb60bec54e45db8bfe176c6aa471198de3554aa28d708d432d0c6188859086a582c388843b0c1a2c3491d841d0e1e037422883a10f3a4e5c94a98090e261164b898125192603b425886a1145e3562586cb43161a310a42ccb430bfe21640ee8b7b16fa176e2ed8a1290b317fc6188b430e22307420e843b08a248ec30680dd1812489c37788df0f3a4e5c94a980908b204940768858995b12c4651c60b2611307660e85ff100603b462192270dde216446f4c439aba0bec6334c319686078c6a085df125e237c4328b971a71307660e85fb0bbe07745098b7c983b07745bf4c0983ba2df2388c1e118122d0c0f18ad32c160d2c2fd85df0fd65a2a19bc711066d303e31292e498132d0c5244947851e251c9744c07860e0be46374bb9adb66042524c1dd149126fe442814f08420f644df4bb5876654525a1c1e316862ed480a8bb897ff36841808c0e97df248c91f8a018dde28025dcc5e71771248e3a489229777177c2364bb98bbe17fc509846d1aed2ede49791d91afd2ed65a181e3202a177c0f08aff125e237c43285ff0c1d21664328859248e) (ReplayFast.packedGroup 6 0x86515958c8033007c4f085ff003e008400c43a58e92253a00cc6d9003e278400c435d8bea15744e48558803300642ff801f004322fc20e85df09b6582c9468021148224fc6cb83a518710086236835c803317fc2ef801f03c6136c00c84f30042339c49f8dca8033007c26d85ff003217fc2ef852d03c6282c1db8d7f127e33421dbc5ff0bbe183c444881b249e564cac783b70d6e03b424688ec8db3078c2ef85ff19c6284c6d646b799ce5a2c6e3463388964622316c3d9028a25e2311c6930e0d17f63a9892c8bef08444b345e38bc21c921fec3fd16391526301890688bf178ca8f4233887e117a10bc549042d03fe07f82328be70f6450645e78bca5ab22ecc6032af1168e06c8b368ad325942f345678bb6333219bc3390bb504d609a83368aa3159442345358ee61e1a299c4250c45117e1e6845e8a5b177c0f184f3003e278467285ff1b8254a446f8865172e36e2279c1e30bbe13cc6e685fd003e27845098cf089e75ffc00f44db93c2176a269d2b90b3512de37183f32a9d119e954892e87d30fa415a8fe687d3394488f437f8a5a0702199c6cb14b505f60be926e82df05bc19942aba756056a116c4e300a1008e0ba9718803f008c00f843b045a582c2da885d08c9008e011801f045a0afc07740e18b46147430581770b2e4f643458773261212ec070980b12e6136cb6483ef12a10a7e19483a32e4908b6116843b0c1a1d740f085df1776007c5738a8715dd08b62ef801f03c6078457b8a8715fd07e61d4874d10cd03060d7838a803f007c01182bf0c1a2eec06081e303f208b414f83b6845b31e466d82fb1b4103065dd80230bf6177c11680c12b1e1d1c0ba8507053e03e41998025013618b41d0860f1112223492787b90e9253043b792c70d3e5fe2060c5df0bf61d241558a1301820bec6cb42ab99ae032c66f429fab1e1d1c0ba83d101f20ccc536862c845b18340fc422582be07f61d48329044907e63bb816d02e60d44649401f804604dc15085db03fa07e415f801f121218d414f8d92803f008c09b81fd03f20a8400f85da843308b4b4541fd8be649a4ac7874702ea141c2e580f908ce0ccc2fb802503ea026cbab41f9826e008c15085db03f207f410c82bf0bfe0aaa15fc5a3057d086601181370542176c0fc81fd0aca1d642fd860d0f3a078c37c84d320520fa425b8ac91b3107f66708d150bbe2ec4a9741f986fe04dc01182a10bb6183437c81e303fa17fc21a81f92c16107c191928d10ea23645ff8a3b074a2f820fcc7a503f2134a0fec1e3026e008c15086f90bb618342b2875909a6107c2b4928d07d2086425b85df09e6365c63e8c130e921bbc0fe44f38bf624fa0fec1fd227512de2fd91d911b2177c51d84b7074a2f9225bd1d911b228ec3a986e922f2088c25b8bde89a71d643d28bee896f17ec375895883f31dcc2f981f887330fc4b29437f826e008c150860d03c60dfc1cc960b083e347c62c928d061a2fc21ccc7730be633ac3d281f886ff008c09b82a10aca177c1ae85df0bf62af20fcc60b2b1205dc2d1851d0b2e4edc98483ef0d1607e2150c5f313ca1ddc080835101f60a842e5817302da0bc40d4824108fe01443ee8b2e857f147452142a193ca1ddc07d85c902e605b44c3429fa44e08b645288d8842b281c37786e7159906162e4829e8183284c63a40238046030409b81851a7607840f18b1115b22be4b05834b042a2b1c116958f01da280c58d4215830a030469d81e1042a078c57c960b0696287c2ff81750c662a6c1868b26842b17fc2ef87ea830b03040f080230bbe0a8409b82150de6061210ac0230bbe030410a82a183c6078409b8aab15a62bd42ff837e8183008c2ef80c103c60a8415f960b1c1a17fc509860f1a2e22244b2924f1c32224c6cd42bf9b76373cac6876501da33a45018dc48543030401185df05420afc1cc8ca91a1a0bec70743998bf6284c30788891116493c40d85671a310afe2fd89650c1e2224445924f103647646c885671b390a866fd85fb0542284c68142a18bf6259455e8d8c8183008c2ef81e3054217fc15f80c1073111d6aa388c68183582c06084750c1e222c3f190cb1956284c62c44759a0a284c6fe4399ac1604dc2ed896508da34c215fc5ff09a60afa060c35102020494060860f259a42e215fc5170bfe04dc2ed877712ca057c307888b1446565c69784b31a590a8615085ff08ea04dc1cc82be876f563cac980ed1b7a33ac5018dc6873317fc30783b7111633941cc8c4e88eb04dc15f87651b7a32241bfc47521950afe2ed87651a790a861bf8137054217ec15f83b78c1e284c4458db9190a0e663f190ca857f339462782bf19cd0dfe09b82a10bf61ddc4b2815f144635d46bb82bf18e10a862ed89651a7234cc69440238bbe008a116cae9076e287a0c2d60b0696145c21d818507a205d415e83f107321d141508141045a13cc59142a189e62b5a0c2c517030a05041168b231a662bc20c2cad11a662b5a011c1e303c206140118af9164e582c1a58a871635032e37387908047130c0c28023026e07840f1837f03c2582c1a5813703c217ec307888b1192154428b88690a6a1c9c38d897b1a221f8c85c80cb12262cd40a085331112206c927959723b20a84ac780ed164613cc37387a9096e4cec3a8887c8aa32b8456f927d154d0a86444924f1116))) (q (ReplayFast.packedGroup 6 0x1d6416784b9080e4bd429644078432101c6d48759059e12e42d392f50ab1101e16782f7199d0ec63ac884284330ec422e82190032101c2d58e23059e0c1469045ab8032101c1dd879f2522231c92783052e0238446d482cf2c1216aa203c0190776101c217874929820c1446c88db11921ee42ed860f197e2784692460f8c0600443cf82cf2c12346a2edc71f0efa1c143b542198032117410c8c6d13c20c142b342198762117410c82cf0bb508663cf842f0c06183c28496090431183e21794c111b223244bb94090a1258246a8445d8762117430680190c1e388c65b9291118e493c4f089151a39183e00c842f0c06530400888db10425c8470e8cbf13c2349417e8b39188e141c6d3460d803235b222ec3b108ba1e7c6b88d6b12ee58246b2445d876211742178cc12e4232e22d5cd171a4222a466d445d8f3e36a44f096090eb205ac37087490c064904008871f1c3d0ec61d8801908ba001c30685a70c1e12e46d489e125ea1d642ed8559885e1d24a6088db0f72156442185aa8c1f0064003860d0b4e35ac3a48d5d1ad612e46d492f50eb2210c6a6460d8032001c25c8da913c24bd43ac852d0bbf35ac2edc305199514b637c842f0e92530446d925d0f7214b42ac86e7240212342d5c305198915666a38d2f0a6f0ebc433452d9aba35946a684dd1a69117600c80071b52278429b855902d611740b585f1064614b20b5c4071b42347c70c816b102915661dd842f0e92180ca60801111b620843dc85591a322ce46ce455990ce0c1467b45378032278400385f10b4e1be425c92f50a1236a43ac8109015e0c8c206845d0a5b14b41828d0e8a5b1a641dd842f080e495446c88dd115e0c143838cdb0d7a0ca41a2445d860a33e2206c75912be4872057c3bb0df210bc20387490c06530446d88dd10421ee43dd840d060a0c5c4338cd319e6080c67a83292aae5ea4a059201015e1172206d4c111b620843018749081a210c6cb8b391a25103667e8b391b110ec61d88c6f18d6006421794c111ba1eec0038c670dce10342848c64881b319c2068c6287630ec400c8509000d0ec600c8007059e36a421783bb0a5a1d24a6088db0f720ec4182886718a10ec66578ca5193231f41d88c5c8a5b32e41828c5889e727e425bc713111e466c907446d875234e2233c4e509f1005e00c86e1002d0ef600c9784868f0064b1c43379b5a338c47d8daa85bb2b7c1888aa68433357c6ab95751acd07f6304853683c7378464786c91b850786b4e877e83bb476466841c59c061b1c3628c9e82d70ea416e415980325a9209bc6c70d8a320a065c0192f022bf200fcdc90033078c09b80cb02b200640ee8559054a2ef400f85df09262f2c5ac927d174e23420acc137019600640ee8559054a14b209bc137019600640ee8159068e05acac986ea82b300640ee85db003e2d94233860e826f07742ac80cb8032007c0ee81e101961acc0e29593026e29ec31a8a48819700640ee81e10bbe356c06580192f6a07742b2843b003e187c52492910f22231c1d083bd249e4dd452584b70b6d032e00c81dd03c229dc2ed801f043218d44d086b2803f006400f81dd019605643bb82a50ab2057c2968bcd17961d440fe8493083e13cc5ac97351ac1032e00c801f03ba156406583472b260cdc20f8bcc868f05ac0ee834708da2e4a1a3c1dd068e11b60ee85590bb654bc0fe88d902be18b45b68a3b16b10d1e5b182fb169d0cde2ac95932a6a2db45e5822586022d120b5c1dd0ab20cdc0b585df0c1a037420e923b272e0b2c14e822516da1a945098bbc844b10744e9973d078d032e0ee8019003e156419b816b0c1a2e8c5b287a50a5a10d41a3845b2b2623642d58b86803f07740f08a8b15061b9cbda843b03ba07842ef8a7906960714ac9860b026e089453d4019803e1c6c3938a1d03c200642ef80cb08da2bba065c1e10032007c0e2834b0bbe1d24065846d15cd1c9e00c81e115ee2bfc37387a88e37078400c801f038a0d2c2ef87270e3629e23d4c1e10032007c0e2834b0bbe29e23c8c7790faa1192112c1d3044a29223c3c07500f251f2392ca010e4905660ac83368c830a6c2108a250c820b12249c77713ca17342494751803215645bf4493905a124a279c01909e60a945c7473b81ba2b0a393c5df14f227dc566472599de1b9c673471b8dde281a375cbcb16b20bec5b646e38daa5cf2187cb2d15160c3c5ae46d987c202aa35bc30706260c645ea462d8876235a307c1dd261917ee80381c3213917d697a81c700ea073a2eec2f103a1175e9f692f50b7b01d409245ab96ca2ddcbb18b508abb16f427e4559803213cc2ed81591706177c5438b7c82b305ac0ac813689e700642b284f30ef218343ce85ab067205ac0f185f50ab204044f2877710b6172402283f312564acc95a873b0bad156627985dd003215642ff85650ab915662ff8b7089e715642ef85f50bf6006430788891116223492788c90f720d1c279841d083e2d7c5e989b10b6d13ce8ec87490b6e1b8c51b877726ea174c1c483a11726219c27945f58bbe0064986874901962e622acc16b0032110c2fa8443261a18343d2845b062215622d5c3390c1a1b842d5871f244517fe21a97208beb078c5d1455d96d62e34065455983c62d42296c1e3173913ce8ec8b8889b7006c316446788ce4a421dbc1770375) (q (ReplayFast.packedGroup 6 0x3452010c43301860084515960e818712cc30286e7086607bc2f0936d01da56343f381ef059e030c67c40218dce10cc0f782cf0996008467544cb896618142f087e683df0b3c0f784cb1a1a0b3c0f784cb1b52336421984891a2e563428480ed26da340a265c4b91b520b3c2d382bf25ea1d642658cd719b64dcc42144cb8d321be42488d0f0e96483c35580a11512219c0fc83a124d63322248c74b0dce48720f7cda9059e334c67b874b0b4e0afc3ac86f904064872066cce31452334a061c40b08e212cc2f4899f10a2132ca8b80cd01861afc36192550dce181446c88dd0fa207bc3dd85190a3613f42478491121d205e2d2869683cf03b41678609085e101cb8086e711b2237440b87bb131e342c3b985f119e61fc49a68d050962564c2ea8cd50a3a076c681800f0b4a1a5c0f38cc6931f101cb8088dd0f761b9c07682cf131e34143f88cf2931f564c1678cd503b6003c2d282bf0d2e340c4c78cc68ae7180c3a48572951347f48ec43e78e9610cc38e8bb31ee20f9c45b4a878f9e1762244c74909111dc638f871d18d1090eb3f8771048507160e28cb4866b17ac8ec81e111b21c4c3f1833506cd26ae2f589aa94f31894b744a6d94b631743658d0894b71b1c3628c52941307c48388a0894b3456c867856d23012246448955b1342234436489f894970c1c17c888e931b1d647c4494f8fd628443b18912888b287c4c6894f088a564c47f872711da1d2424488d6846b112c0654083865a020cac996012cc608d450682f727e6523c4684a1d8e92210a4c6c18f078626343c689b0931b063c50f8a1d07420f0c1df8907065a001c0789593003e257c4c688c724da4ffc389948f112e1b1c495498d8e92493c952892a90ab001c3d3462d90ba21d418888468c1b077c42e45df8bd6140a2edd7ad2795088e3d4822312f516ae0f98025059218e4028453987e25a5a267c53910a910c630684311ae2133c4248d40899f18340ed8b831b5234d421584cf1ad61d94ac68ccf01da077c5258ade899f076c5c184430aca005c2ef443188622e0c30684cf15be076c4c644cf886207645c1443188622b7c316860d083216ac6b2960b3036133c6b545ab8c1a176cb0444318b5635043068da91a6a0b3c6678431002e56340768a4b9aba1424377938d1aa9263605c8d40803300644c64a4980325a22520c01915d5143e00c850e90670064419432b80320caa003c019000d003e00c800e912b006444a42598032096251bc0192ee1289600c9752944700647044a1f8032590250ec0192c7d284e00c8b5a942300645764a0d80322b2a505c01918b5281e00c8b6e9407006469249f980322cc24fbc0191c4d26c600c8afc9343006458a49878032361a4bdc0191af925e600c8dea92e700645924967803237c24afc0191bad256600c8e2083d300640f4494f80322e7a49fc0191bbd24be00c8dbe925b00646d9492b8032377248ac01918d9244e00c8adc921300645c04907803234fa47fc019179123ee00c8b9091db00645e748df80322f4246bc0191755234600c8ab69153006463d48a5803232fa44bc0191915223e00c8cbc911b00645a3488b803230fa444c019180521f600c8bf290eb00645f148658032304242ec019183d215e00c8c46908f0064622482d80322a7a414c0191851207600c8e149033006461b481580322c7a3f5c01915111f5600c8b328f7b006469147a9803233b23c8c0191c0d1df600c8e1a8ea300646d2472780322efa38dc0191bed1c4600c8df48dd700646f346b380322c2a352c0191a9518d600c8cfa8c1f006464b45db8bb62b7c307960b0c5b077c6a0460f803235b46d48d350b4e18242da85df1a8210ecb0787590e925a7c8ec88d9119200646b6879b1ae24ffc35e8adf1aba15446aa871111f6225c66745df83be2b7a2edc0191ada0afc05c80171a8116ae00c80b91ad9159e35692b88ab35eb493344898dce123429641e38032076c00740f18032377c0f180f11bb616945d195931b020ed41678cf11b6e37843a586992ef503c600c8ddf059e33c46db86030e925a2c46d88dd1b9a49743dd80f083c7078c244452d8c021e6446d88dd24ba1eec2ae856e891337846e686e71bb61e7c3a4921f277648920f1c0191bbe181c3cf861d03c600646ef879f0c0e18742968db683c700646ef85ef0bda122427c97c5059200646ef85ef1b86323c0f180cf202514b600c8ddf0c3217b46ea85ef1b8611c48e6450786020bf457f44d187de52c222ec0192ef910b663982b3056a3f82206c019002e375c00c842d1afa001c69f8433081910b600c80071a7e25946768435081b0064b908dde880f0b3c68043bb838e4bd49f6979d03750866b3b925523b2335a0b5c5eb019e551436584b3119e234442b87bd09a24adc0e540178032086400b816b000e35a47119291118e207417b8d1d12ca1ddc6cf81592ed505ae00b8da9059e08642ef83bb0b4e0c440b543bb9b520b3c37c83230622103200bc019015e001c10c87a1080e0eec00b89650eee05643ac91b7035e489200bc0190776001c216845d002e0f4c195442d803210b417b97211a49117600c85070655101e00c8007054e35bc2178977092a358c6a982a105ee159a057cda904321d642038311015e0bdc167860300223462057c2cf1b5212e408485a70a124bd405744079b52) (ReplayFast.packedGroup 6 0x2364464813083d30c1401041319b6e50246d54001804e008434c869b00020c1460a40018d320b3c101869b031e1be40108109014204c47e4830500021f240f44131826212e40508da90d260b3c30481ef27261d642f9828b0b4a05dc15f83b704161ebc0ad41ef8262009c3cf8425059e1a6410186f90042186c0f795892b1a1cc41fc811f25c21d3a0f7c30503431a9c6d84131804e1a64010830501870bec6404027804210ec4248027248a068434c80c32c161c3c11e40c3859e068434c80c30876009c9228849303607bc45881310dc21be4101877b044904c6c0d960f01fa030c0f7818d0262068434c843b004e491407c8849004218242f6808d047a18ec20e8509128507be16786f903421a6421d8027248a212401081ef0ef61b840ab86e9044b171c85e41a18876009c922960f01f203f4c0d82252c1606041e3809d03de055c0d0820b0b550686112960b0876009c92281ef02ae583c07c83c7013a0b3c37c8021086a1ba406180ed1092606c12687450b0e1e4c28488db001e10143dc81a10ed60bec3b88cb083df02340f7424d8dd2055c126874b05f62d3c63b8c6118fe0efc231424d8dc23f1c85f923d05f606743b88b5e844b008421a86e9018610ec01392452c1e03b44248407049a08f43c988db11ba0bec41087bb044a1fc43028c79167231aa203c43b248a583c07c80fd303648ec20e870f08a20e14b2b83a11162023416786f90c12142400784c1129a18ec2f68617102242a2126c74905f62412061c0272a6a1074ac9843b248a212401080c3047b10d417d8c9519365c8463140c38042212421d8027248a54d420e83cf01561ba4ac985f5059e1be4b0780ed086a030c17d8225995632c4b908c66818710d4061936d05f614246504027ac1e03e4424843b303600841678609080e17d401392690c7a089412686e90479093634c869b185a10d4b90861f17f508f616780213036583c203843b0bea009c304926901f218f411286f90d5604847db83a30346468c1c6823c844b1be43558323099e47cc112824d1f6e158c30f8301216204ec600424d833a068c85891a3009a012c1c491d1225645ac253824d184d009e20382cf0df21aacb0780f901fa606c21d80210eb2009c45d8453014e1ba424484cf21623edc0ce8224899f1a6434d8c2689131aac3a4823d1f8e42fc34c869b033a2cfa11ec7492455009e203960f01fa0b3c11e843b0bea1be407c80ed30360084084816d05e220ac01385090eb21aac3748435099e0c049b68c2f09121372267c4cf22f248049158fc70cf61a6434d934a899f1d2443644cb8fb61b62203c2cf0876564cb0780f9078e582c3558849303600843048509023e048420386190c3602340f784cb099e1144279841b0dc1133e04686f90d5603b422783e1099e13042ea858b06021374bed97c516c113766118c0b14aa3092267c6f90c4e133c10889b4899f1b745b044cb8b1a1fa42ea4407ab26582ca4a94730155101621a936d244e236446482fb193e4b5c653437baf8a2672061c48d06f5008609f80c3011a00840f7c5ed2c1e03e407e86092b26147428485d509820bcc31b862f0eae1b02010c509027e10ec2fa80211092583c07682cf03de10142038d0f19ea1d24a048699118e233492787b923b21da466b871f147110162028d050646502425986052a05101637c8601080a33cc10186c5083249242db4405891a1b9c1bdc61b23d10086061813f109210ec01082cf0a12407c91d800f0bea1b743ed837b03df345467f8d210e9207bc685437b8df2296c91a91ff0646080c381848d18aa101466440c389ba0b3c09f960f01da0dec2848021001e132c26780c30dce181428d95930a32335228dcd050a33285c96b44dd859e04fcb0780ed06f61424010800f0996133c66c80c32b26345a267c4cf14aa340a267c60520d5132e0108509001e0dec1678d0d01864b5c38e8d0f119a564c3dc8bb319ad0dee09f88492c1e03b41678d1501863484ac98ce114aa142468540c3899604fc424981b02be0b3c06184cb027e0decc0d44cb827e2124301960f01da0b3c6868d1b08321b9c2848a191a0504fe01084cb027e0b3c21781db16da2dac2448b6689970b3c671813f19d61d242848ce519ce07be3738863254904fe09f9593059e132c67485a103dd132e01083e783b60e8a09fc021027e0e8e284800e827f076c09f8609087e074cac982cf19d6339c1bdc15f03cf1d242ec87cf254904fe167860919a204fc0e880ed19ce29542848ce4827f0b3c09f891903cd08661da83e683cf0b3c2848ce501e25024463924f24aa339a09fc13f0846079c30d81ef859e33443a586f90e4a487467185670d32482a0f3c2cf0be200845b2850925a61e2c6728ce70d7a1c4c2598ce308e2133c2f1413f80420b3c294815716ca3344661837b19d604fc1d383df0e96423c2c390968043142401082cf080e07bc682960b2b1a079c67241ef8dce0b3c6d48cd503de5bac46d925d09ba33ca010c1ef1b520b3c2f0802119ae1814259821919b6145c1d189190ee90e8e6d48cdb303621240af82b919c10866b05958d123203b44504021859e07bc01084cb19ce086468785a50d2e33241d1832919ea1a643684219859e00840f784cb19ce10cc6d487530432236c3dc853719e9132ec0d960b1092057c68780c38572)))) (q (q (ReplayFast.packedGroup 6 0x4c45938101151627e4c0d815f0c3e0864577413193f2187c577813102b2407c1a5415993f210642f581310696056492887130efe231c92781a1a2ea2c820acc9f902620d2c28e84330bda1064b0780ed08761824427815108a6194c05d8b21042a1be42ea89250c0a45d49a68e59162e1314924413182022a2c4fc83b508660db420d84190bd6606cb0780710aca0784b9c894d031a1c4c193812b06ca0f5499341018876040493a8430820327e46d48aef2c160d2c06dc4190bd61c7c0f040d5877e15ca014c1f313a9006600c843b000e00040148101054a1ddc06088bb01aa01ac053879d0716115c13c941481ab006421d8029054a17d408080070002030c092850b09ca1e7406a40c18eee040421d80070f3a0e2c4d68456808b001c3ce4029800e1e7437c8a410032030400380c3247602ac0149203008a48b423b80db246a04c4140913d0566245450588a524b6140c454413183d2090206dca792791011625287050952477c91a95ab1f9100a63c392f325fa29e491687052469006600380c30f46006452086f90342142c41980290d7a138c27384d7008a09649ff9203119e22bc31191df011a48b490f84ab08f24fb47e44045927e0c145014029800e1e8c000923530121c149168281088a46c200cc0070f460b44220810104ae4acc95a801905360ba444393db0a160a9c00080c30212130c06e980904724c54098906723ee408c7dd8061015a00a40ac80d08033030412b80010a1603ec00381c925664b0c08087a313ca1ddc152804500321d1c1ad80db024a26ec04e95f68033382c15186c7000a42ec18880190276241a12bc0010186174c28593db1296001c3d18257240607243d182a30d8e0962151c89703b6284a12cd3ff246a233c27188af23be129438340c180020304520825904af1b9c12b42598882001c10140c1800e38f406042038f3a1f6a060c0010182080c0d041c9927e076c46f41a183420722101c8330412080a12bc01f03b61c9a101c00703420724101893f003e1ea42f58419244e1814bcb88d9125e2324a53980884070c140ed8a068393282c182889683430bec18887a88183001c3d180010186030408082ed27b6480c220959505de1ddc1528cdd034204947e4850b09ca129c8ef41a18472068411882790c5506860538381007a238a0acd4910fa504c638291ff0e0a12a47e140c1a56a4acc0808441011a030414d927924f6221caff8a5681831ddc4f285cb0b824acc0038001258604c403580c1014e010c01e84f10a1503063bb82a5256a4acc0808441000e02343d1809d0182068417484f704f25bdc50f8159236d06861f982a303921a140c2c159244904c63bb89e50b220a9408080070f46000406181250a16139406ac5af0ffd030615285ae800300040038131018215a406a86f913c20d443bb955d02e605b40d787a3049a2c24b6e82570c5903560608001202a080c06a40c18262000406083510142026c0d681b3036e20cc21d947d08a2074c0c2874e8183000406080d50df21d9420640d580020354520844102021ddcaca812505e2036c28540d58002001c3d180c31f9203548ef84ab094e48b490194f90d02563424d40d58002001c3d180d5245a1c1491a84e30a15035600080070f4604c432d93f1218222ac0e190308183000428580010262001c06080db01aa0bc40d0947c818300040988007024a03040d0c74f2c1610ec3ce85a90732115a060c0c30002049408086f91482582c21d85f50262030423f85a8818310ec00380c103a626ec0d093c914f24e5c91d41a1884e068425484a723a106868f984ab237904c600080070262582c3b287a314821be490f413180020684003879d026109360808c430fb90906505830d10f907a618082fb10e904c68149775015623e412c8130834300042068001000e1e8c0618569034207a410181c124d606fc095814b02e6071c178874f04821ffc9f594e910b1080e1a880a1106507a6000850a83430f6412c8759026305643559230800307a401381810a1212e46d4802700420b3c0618a010df2000497a81310b4e1d64491922b24021aac98b80a123ba129c7e341818b4a08f2098c2cf0df2009c0108a011b5212e497a80c30eb204c43538dc682631d6450e8759092235ea061c20300420c141018027004210d4061843f274236b407684070499030e1018021004e1ba42028d7303422e546d68605018636c4b12840f2dd636bc46c88db104222d469b85090406009c6d680210c1236ac25985e905f61f44640851502625bfc29a88848187061c0c08203004e36b46b9815f0042101c6d5847508c607cc0614475a4c235ca231c605040600843748435004e236c46e88210f76502c07693a107f20bec3a583011902226c60a928b1a6d06861018027080a05dc6d880210dd2057c16786f91b5a1d640f38daf0b4e0682203c50904051016101860903a203b40e98429004e00841828dad26da53ca126d36d1b5508f6ac982cf097256340bb8697148603e44d98525004a20ac1db81bf00960f7451f94f90ace166a101c2030c6a08f430789e111ae124c0ed892c847b080c31a80070e3608f44c38a2112ce191c375423d800e1c6c375822588ea49f2101c0070e36080c375922711b2232493e8a4f0c1d080e182892c83df1aac8ca41318a12008401381e9244e) (q (ReplayFast.packedGroup 6 0x4e408080071c7904e69ca806580ca5e04080406587161d44032843106520a543de8065047e10c2032c06502e604e41ec83d70ba620ca032c6f90eca1be40b9800702720e2c4ac824d07b20f5c423892b0f4e01944f2877713c20d4458485c90b820eb410b8838849b256437c8139054224ac1ed89e107161d44218823b0efa056438f841306521be40038139074228dc12689aa8543110c00b429582720e841c587510eca2564394972482e7088409c83a107161d4414a895902e61ca42fe4173852a04e43de817312560bf442383d908190a56003876502e61e8c3de813907161d443a5823f08620f64a2f9505149248fa11fc1590716177c3a84173800e04e41c583d707b61e744239623047e3e444f44139827204044a2845c827305cc0ac80070ace25641c5875123b2236446481390f7a5574a3b84311e9a4ffc3be824d8542288a09cc1730272223c21d92a682730e2c3a8856712b2476446c88c90fc605cc0ac8433052a105c2f593ff24da1ecc51d8713064e10c420d836502720ad40e5417382e6001c3d1892b0df229243f64173800e159c4ac838b0ea224ac3d18777103a05cc0b681c70732093424688470756464a2b3c5670eca1ef22b3c2d11492159c16886f9000e15bc49587a30fd915be00395608acf0404181960b12550e2e2c8856f086e159c1c545918ace164421b838a8b2324ac0ed88ed0ad224ac2c3d593002d15be22e81008acf159c2b788ed0ae7076c495456f8ace24ac1e99781108e04044b282fd0f79159e1e888ed079210c41d081d9020203040ac95930f7a1c7c517895886430f3c05583212a690e3e171838e8197032c4954537887e585c0e9817f0e6514d6934878c8a3314640074531832e3d1a28dc629308d14660ab8a0489ef1c7c3918e1e84a71f9412986fc89cf17c400340c189ce142406044e7859e142a26ec4dd09ce2f9c61944e78d8e1b145ee44dd815e2f943658c48899f133c12e826b2251133e8d0826122091316244896e897f06740cb907689273d2c0c88f56892337943648c9a89131bc4026925088ff401c8f384c7237111de24097c50ced11d6c12901088c70c1c18d8ce888af2c3c5728219160d109e84e90a5094a4262203c6150b01066e86c918b03363e6a202c74b130d032e00c80ca87cf108445982110d2a0b121d8c6730cde48b21ccc0c30e210e068cc819921c50d6e1e1893085df0da419683e285bb153ca2242a781862eb2151c5f116310a761f1836084b31994322425780ca37ca120c74f285107a6a91848324ca25420f1c017127902fe14e80d3017e12fc4d741c9812a026c0918121122e20aa057c1451b821e440f480af03b2003a0a2c1e3015f072421882571b82090405782590d2e38140a2806484b3095c1208dc10f2216942d380651c09095e0e490150861090608081df1b8107260e482410392095c3c885a5088608f212bc1c908860ce400b81c90483077c08041c99b82582c3c88dc1039236a46c741c99c0a0ca41d481c883d302e408041c98f22271cc0d41459b8205140ef810103430afc00b41459b1e37043c885a703be040425c86971bc64bd46ff81a11c0902be6d4879080cb07240f48da900ca36743a683af059e346421784430aca02bca6082fd11b630f417b87b901420f646598ab50edd01960e481e91b520b3c2218565015e019437c85650eb233f46f48d890e920bf41d78c2b07b246ba032c1c903d210bc2218565015e01940af8a87298101962178609059e12e412581d107ee0fbc07c814500ca1804246851712b501962f28d1305fa019461c871307b20d92032c42f2982236c92e85d90c06145c3a4856f00ca1ee446c886911aa55442988769075e0f04a4f866f094a20320f4c3e70393001c3be897713ed06863a683b082b3001c4fb41018342180c4fc8101166a15944248aff085e056459385f10c12179400882570e9253040ed87830862554446d8a8b09621c4c92e832f24fe057c0e98441159a27fc17e97af154106864fc8101166a06844248afe83430d2c0e487652b262bbc215958d01da1d2c0808b35159a095c59082150c0a0bdc9a68ab909662c5c94a87132aa105664fc8101166a17c43b98609034207a457f81db151609041a5851d02b205dcac685d50b2e02ec9cc424193f2040459a81a103d22bfc0ed8a8b048210bca6088d910a6096421887352dfe053c4c486bd0abe2c5c23785e92a2e2c8212cc9f902022cd40d081e915fe10bca6088db1042180c0ed8a8b1b522bbc3a5860911022ce40af883b1599095e4fc83af07862bbc6d48a8a848327e40808b35034207a457f82411b520722120c9f902022cd40d081e915fe07241208aef13f2040459a81a103d2582415f8b210e960d2c3ac85510e5a27fa120cab913f2040459a81a103d22bfc120815905ee2b32120caef13f2040459a8ab9162e06840f48aff0e960ebc0ed8a8b019e039c304834b0eb247647fe89ff303a236c22083d91042074c16e815f2a4107a63048932834327e42d38a8b02022cd4424932e82b31d940e4410182b2040457f89f903d22c9cafe88c7249e09045458da903422bba120c101265d07a64fc96090393076c545415982021de43cf4131ab260d2a080c13108621c7c0808a8b077e04ec2f581592a1e2bba0acc13108621c7c0808a8b077e564caaa834a8263) (ReplayFast.packedGroup 6 0x24b4304814115e608fc09c87530eb208ec64080c520320654073423b818603341268ce312d224b411f8139086617c40e78db10c0618246d785e5047634dc40f8782849b030c0668db502820c1c579423f818603340a0892d1b5208ba11ac0c3019a36d406180cd039e36c449686091b5e050457982351b5204e48ec88db24ba17640af925f03a508d60e785ac846710cc12641cf81860334496860902822bcc11785a50eca065419b41458e3a07820a0c109019a08cc061c235047e21240e781d9161e030c232981b02be050412b8145118e493c8ec861f027105160e781d90186212423281010e92051445b924f254a2c120a2c849039e076458793ff0d7a49b4389981b02be030c232814104ae1d24304843b281249f45818aad032a05149228a61152e2ed409c41cf818621242328609087605040078baf032a2eb40e788b7118e4a4493693ff24fa2de438986bd16a605149228a61167e293409c41cf82822e94927814110922eb4061895508c9030e061814111ae076435980070e3617ac15286352b261bac21d860b03a6057c09c84050a0645d435288db248a208451e8828818710ec30581d302be200c07695930272050442482b90bde06540e7808d0b0212c406182a7175a297c5d242a783b2115a061c43b0c16074c0af95930272050406182a71bda08646fc42b9847e143214ad7ad035108fe06180b88283582c0a09775047e04e419483a9046a2124c0d89c7061108fe11a814108762124c0d960908aa0c240af8d490572353a11ad781073203aa0a0c1410f36001c11f816d80ca0c4c008414182821c6c6fc80c32afd0506b058309046a04e420c85eb052a10cca60972103c20b7446c88c927fe05040b68d4d28121f046a2414199321f040a0416d87ae106c389981b02da10ec310960f0c12582c046870f2c321aac1788733096e02ec20186170b4e0cba184c465018637ca16ed4c1092a2364464927d0f82378a14ad60b046a04e4032823f2eee259a11fc1050c1d08d66d486f30f39073e30381ce8283124436286c7192103360a0823f1b5204e40ef8235019a10bc080929724ee495c54b829b084a20240fe8b0501da5d449b68b02846b050411f8609088627940618181046a33f400b85a7029e0bf44608c2a84df0654286414184de05042218295027215a42c34295800e033212bca7f01aa2b52066c0cd04ae09be0ef86b284af0334221822f0816077c587825712d62c1a12bd237118e493c12b40cd84de03340a0c1db11ad033638d83af019a1a940d089790282117a0d0c4430341033622187a10e960ebc1b68295057e03343ac838310510a5638d893712f109be0ed8443074625ac11a4257a2ea2c12126c3b50e962eccaa888b90b665aea0d4d22324221d8491241458bde606c21d840903520b74561963b09e1031e18d80c7028903360668967088603bc16782fd19f1033618480cd0c1e0bf431a8317062a1acc4f08256819b033411fd2730186095a066c443047e25ac066423f847e0c5418b89770886093412bc1db175909364b580cd160d08fe0ef8b0e819b110c30489e51b520bf467f8cf7019a33e211ac0c30886060412b42339b6a030c57940e3a5ea004c00a80e2842f27d400741f183e2066450441418d4a05044bc41f982be086209cc1390186362209cc98715ca04e46b986093036057c0ec8b892c1636144248d8b083214340ca85a70992360a0e7c5a1032904e60ef8ae4820b0414098d781002104160038a4e810752ec268401181d626c40988139039e23443589269088e1734008891324f6020c11940119362564c1a592690bf25c8400887d512e610940828a0d060a0402082c1752b1e10fc081810503ea06e444f89b6839f03ac4d8831100c904e609880eb136208d444a86b100ca0c143d28a0d236e1d943ac413181d604e4098882c827307e450880eb1362225409c95390d62236446d83d911922084489929111021f5403283050622057c50688d10f4a110422d81cf102a279c4d041f981d607e41e986b083f320b40758131936204b618b810081d710ec0fc8a1101d61d743f540eb83f2284403280eb12e6187c489812d102a1b9c09885b711b2236c46487b9252212bc3ea8713083e1c82096c12d141a07e4508861f12260efc032879d042e205495288db0f721dbc34d83211059085e20f87450e9249344e9834a825b07e4508861f12260efc09c80652a52236c3dc959306961d2410b40eb83f2284409c806501d6236445c9529141a04b430f8912825b0efc39189030eda1ed441640eb827a17940c7886911924b5c3ea80eb1226299c09840eb8ee61794294843b0dea0f24075871325020d2cb6383972d460b8c29540eb87920cb420f877308762984b8283632e0e03ac0aa89ef0a961a3411f851b0eaa11ac31b8231291e04b211fd6c7071e09ba0fcc13900ca1d2c219879511b61ee40fc834b2c161fac1da821790ce1aca0fcc13908661d2c3ca88db0f7220841b680650aca1d6410b9015122607e435942178aca10cc3a5836d0fd6253c1da84012ce221fc0b0841b16e6253419382210e2620b434983d5051e4344afa836482e713dc21841598e6a5ec209cc605102902f605e840281fb182c07e966e80cb019409c9395020104e61c5875100ca23b409c83a70652056409d94b88273019447685730862))) (q (ReplayFast.packedGroup 6 0xe9c00794dd1dba4a2c0c591a502ce463c252918482a701440908123000e054c0dc8609274210fc53141b980a2054c01f81210246001c28484e70ee6181c0dc81f12e0e0d9405341f1807e02540d282a90b2d06e6003805109ce181c30e84250a12038c09189c30de20d8c4c0419b815e0c046724153800e0144212850901c6048c09080c327420fe416282dd084e030c0e1847481c7010c12c40b1a7065a1a028c00701c6014437b81c7285101462738425000e142402881b9016a272405880e30752030cbed8b1925721aac351835b0f7e1a0c33e820b02a607c4007873d03360e6c0c5980c83e3051c00b872514a20bb2058c0070c12139c00384250a1211dc0dc80e30ee602c43c786cf0da60a742ea8175046d02c60dc8051000e142405880b58382281400740b183e21e1400384e7084a142423b81b901c601443b980b5037e02c4407839f058e0d5c1af9590816b07c43c280070372014428484e7084a1dcc28c80b506be04bc40782c683e3139c003861d0373038c02880070a12139c21287730c361844969878b0d9e0a742ea834926464d5c293812f037207c400740e380a2001c28484e7084a1dcc30380e30c3616942d092d30f16003c36788f3053a101c0f8829702aa036416283f90495038e003860700a2142427384250ee6038c28e835d101e0e7c39a89eb02fa26f41d9971082fb030c2ca92b92fb5038e2738007084a142423b860701861dcc071801b002a23ccb6a86270c5e0bcc35197da81c7001c30384e70c3a0ea411e80b580a2001c2848425001e1464502815501b2012c4598785127101461d480070a12139c212877301c61e3c3c586cf0da6184c30d829d0baa02d423b8175046e08f430d850902ea08dc30980c3001e01440ab8155057603642d182c50df20fe40e9858b02f9014606189f50b165f6c3558281078a0494162805100e20e521e2c0d301b207da11bd7a706ad05d60978133042d02d6003842509ce038c3c586130f1e1dcc28486cf053a175430d86d30752131429080b513d6157c0ba82bb058a051411b42bb86aa209a11bc6f90a12003c4f580c301b209040e3817c82eb05340d38240816b139c21280e30f1e001c3c586130ee61424367829d0baa148436984c50c360ea406183f9053602d415d85d7046e4f1c4e4815904960f140078001002e05d43108a451bb2210c6e543c58df2059c2ab42378536142430d86130186157c39986f9029a003c0bec15302cf076c3924153a3d23eb425391c681c7001c30480e302ce1cd411b80070a12139c2128773101e27ac2ad81530d9e1e1481685d50982002c4e8415381c6139c11b8167000e14242128773101e27ac2ad873501861d6c16582c70502034c06c97db02a6126c31781cc82a7054c317849911e600920a9d2f3002a26a40a9817d283d0e7e003850909ce10943b986d30cce4b4c1638613101d059e003860902cd0d5e06186a309365f6a0b3c4e7000e142407182370ee6203c2ea861d000e1424212878505960b1c069835702ce1302071c0070a121dcc2e485cf01c6154c23040e381c610142738425078a1c342e4823701865f6c3558b1905021cfc16382c90a42036439940e3880a001c2738425078a1c3411b83a90a121dcc9ed83fd0e7e059c1cf80e287fb14742a281c7042f06ec10b439f89ce2c644ab40e3a7b61c342e483dd07ca0ff4b8883f9073e038c0e3854503750e7e2e7858f0b160e7a202c007084a0f141ab82c705920fe4200c11f27410f162e48237000e139c1d9c7850c390eb60ed8cee870f1be4392892324390a7626f84c10176049211bc4e7000e14243088773046e0fe4516880f06924c8c9ab81d2846f139c21280070c364b4c36785092b7a18441d48773075a169447983b301b2047c26f82c103e6228c2ea9323080e608403e88e709de0e1c11b834f05390ece2738425000e186c96986cf0c2214243b982c5024a0d5c473866d0ba90eb606183ad058a175cae386de875b047c26f81d10baa0eae1a4932326ad0ea64248006874f048c22c82c48733003400a80a6872f0c14392438f8d32030a1c5c1f313c50e0eac892f286cb055cbf3880f25150d8e27384250ee6006c290882286b708243df4351800e1e6c055415982a2056219bc1db1ba509669e3825909090cbe003813085c3139c2f881308553173c29289cb0049045e020806f0f864fb4a1c86070c36045c2108209014a029c28494cb004a07241ca80bf0b9e0b2c154878509e5045e24f86250082087413f863127da181c03794390f860c2408b82e10c4a18c43a084f2822f17b428e8975022e156a184c02b26064d8426a930885c31094020821d05c21e1439f82cb12ea275c095839485c309fc27942dd85061aaa167c09d012e04840918a308573123406142a786260c6443a42a58e920d2a137c2571fca0acc804425785620ad488a424d83be248a11fc8bb265908ee23482c8846b08d41e283c107662e1a11ac35b167508be0ed8aaa839f262c4c841958d821c2c24440898112030a0a2c2cf003201920a0d7db018504e623880c2819b15dc2dc8574818b02ec17040c3819a030c49680c5028208bc30485a704dd039e0c496c70e2a3b1cbb940c5818603340628db70832073c6d88daf0bca24b438e814524da04e44668da910d6179c5ca40c5846a030c06681cf1b62) (q (ReplayFast.packedGroup 6 0x17c4a2940c78046032c08283d9021227fc10989f30212008c06589ff020a0f6410980c7045b116c28640c78046032c08283d9021227fc10480472c1236a439c80c72cca10241b397e901ae114a063c0c704170464082810913fe082410883071afe082c6f0421199a233c4105c4190669031e082810913fe082418d83031a4e337c20580c70669041608489a7014d036e06580471b521d643cf9609041a1b8412692408197011c6d480230212582c80a8849303611940af80cb01b60be41838c070bfe330206dc1050626317c62680db1895041621882d519bd037e35b80df18ba0c2c5fa40df85f20bfc5f240cb808e606c0af81091092582c232843b202a36a4011870f083a11441d080cb01be0c642188d2701b6337a06fcbe917ee036c5f540cb85fe0c1c218893b1825011e0118047020a0d1c03283070f51011e011806514960c4c505402380460194189831b01960414b059015054e0b1c48a956b07e2107cbae88a501b622a2011c4410212011c01181fd0416027c30481d31012046c08c80df2cba5d043df86572e7a143206fc20b013e0dfc28681a701be08b4b9e420d82e60c6c49e4135826a0c5418c830b191904d609a831306362f6209acb4b1841011e108844103fa1824084811b0232008ca3b801f2cba143406f8f1e80471cb43b28609302a4bd42f7844103a607f44048da90232046c16381350422027c17281af3092011c30d8022808f08340238f1d1e360ae4225846d14dd008e0468441050e1efc14882e30c522404b7c802304e50b960fe81350422027c3b282c70e5a605497a811902363c7c7cd804709d20ae47b08fab0566077c64241358eca0b1c39686090882074c6d48119023610842348759026a574c80c8a4506260c643a98bd6826b1d94c0a85ef1b52182422081d30236046421084690cd649d4404837f089e3c7c04687590d5613642748925026a100c1728b61148a3ec2234c1af0c3602aa210c1fd1012027c1ed90290c360dfe1bf8f1e858f042407785b520522582108c1df0212029c08c811301961cb44048765020607f4077846908e630846e5830b0c02323414d86410842084406f82c708e202ba239c1090eca03bc0fe880902061cb408c811306260c6460c8bd90c020a6c32084210422037c1638c1708e31af42f495410966214440d82b909fd11a60658da908e20c645fc83dd0212029c3b280ef01962024081872d0232285423485a703ea0704ae986ab071e4042238c109014e1d9407780cb1b522024081872d023210c461083dd142a11a42d381f50382574c20686ab202111ae09c8db888d311a418d8315187911a66e983191835117e26c84c0878b02cc329810680e3041c038981a877b0f3c3d2438b808a14421a6c009090d0bf615c80cc827f04fc0ef8aae827f02bc2218305027d0bd60ed8c8c806f43bc92090c7228204a40c88036855f10cc5c5427180a21e7a132c4d125b9088e373852c83f70e3c0804185a86a05be2e189290f8604320b6c5ed09d5050e1c78c2081072d0c8dc401f8356007c46994290106595207dcabf158a2b1c1578ace814f03ec0538a95078a2b02053c0a7060e2fb207dcc21014e0402041c1ab003e234c30481d308825b6ca14407f87f20fbc041401f80fe564c03f83d101f603bc00881ab036e06c40a185350b92563ca2e801f27da21dc15c85fa82870c5430640fb80fe0f441e680fb10ba564c15040fb80fe0f3400381b7081a03ec3708a250d56483207dc07f013605bc425407faf02004403f81ab113901fe1ee81b72f020044003807f29961e843ac818480ff5e04008809b000e0994210882b01f6143c03f40fb94a203ec05f407faf02004404a8265013605b40d581b703620f74046840d02860bd41a6967503f6103400f897b074201fc11182712356202a17ac421000e0e2ca4497c10bb61b32132d7810022051417a4143918a050c13292cf052e257a17ac16d05fa225c17a87a882db06dc0b683dd10ba117c04a832f0d2e1e841de888b0eb2206497a82b9240d05b6082887502da001c42b85eb07ae222438f810510ea2194bfb88c7249e582c8ec888a88bf110c3068010818712b406140818102030a22ec69d0185116625580c2810f021c061445788e6030a223c4a90185109e25380c2882f12940614413891e030a206c69f01850a5e14b91e48813108449c4405897e124a1fec6bd11210dee27c837a878b0bfc28343b3841a17da09fc13f00310ea600a84da874f03c45804027804e0062010c02100310e7e17097ea873710cc59c439581b22a021b2c6030f050d8e32d825a86bb0054412435b87325c72195c5050b76140217ec32b14160bf443a435798421b1460b42c58862286c64642bba5a625fc3c442a98b6a03bcab48464852f437c2b6920e84b30a6c20e8439080508f6034816483e33e6c0d1918a83731aec2ea4085810a030a0a9d3032fae59a42a08737090a2714935411782124dfa071c30f1741029e18a831905fe33ba028c425000e139c02881230242038c9f68607014e187408b82c507f24e82053c00700a2038c24f86250c624fb403781230a12139c21287730c3611e42d285a10f1628b439f96ab2516029a04bc09d012e0092071c4e7084a001c0a9861b0f161844284805101c6048c09083a9018605149d081d10df20fe421f81ad058a) (ReplayFast.packedGroup 6 0x1ca46861b25661c0490e40298cb2195c003948d0cba1c0401483750c364acc89043758cf2001c32181eb2bc61fcc3d587090c364acc90d40298c4a126c959802885eb005c32d865705ea1e7c1ba81090d8a0e9c3cf8701060a0ffc3a483c687ff1a4c9e183a286eb0a14c008364866f0bdc187c61b06c90bde1878faa85eb009c00b40299ef2109c8ac401780ca02e41ff81390052005a09dc71f06e900a61e980cd079610c403286250c52051419b8755075a1d1c21f824b02fe17a4208813b00520bd406781cb0fc2493c38c82f70e920bfa19bc0650cb61964378833684a70f641504017828a0ffc09c845700ca130c129861b00ca196c32b86590f3e01441cf83df08161bc400b835e8817374c68c82f71965094e032939d021209ec142865d0cb6195c32c8693048e52341b286ad08161bc468c8a6b04a61aa2205ca45074645048c082d9123d102688c84271ed103f607e849a87ff019497e94fb002a002412043fb9eba0fec7c042c585660b121fdc44b05660cfc16283f1086104fe09f8c8287e35fa492243c7828a3482197c32f1c021b2465843c58c4a0b1c00992f285df0bbc1f243a9adfe1cd445e43a3a45a48fc28d92b8873705049e3836c87270e4cbdb8bd887275edc61086c9182d0e1e0e38140870b18e43c288bc86ff4d64085436da412479c2238faa86cf3e9422c91be86cb3f0c8ff842723b50d7e3ac8386868f3eac1a2d1c508b2482219ad31d06410cbe36386c519390ca60578e170d9632ba05ec0bd0ba90c867d58315a38a0c3e21391e6861747d48e984271f710c1e1af84f282fb1ab42c6859302f90c0e6bf87251ba6103c6ec42ff8df21c946e582b924010b2e1ef818b23310b1e313847d098104de0788137058e32320cec2cb033a06447aa42cb8a6241d2163c6c7066602ba14ad0a7033e465a149d2fd052a4bca12cc38f0edd094e08f89d4844b0ae423f4203872613ca06ec0dd01d6606a06ec20311f60cbc46f80dd14261c9c11280cc8407187c48480dd065e237c50987271752489c50380c100220c2c190888c81bb037419788de81bb1c9c47f813101ba23ec0608a07086a187cb90890881bb003c20c80dd0ef210748ec88d911924ffc35e873b0596134450382930dde1124101890881d7094c47f80eb0e4d094e0668253004e2124232425384a603ac0668a8308761824b4f82ff16ae0b1c463924f060651dc1c2808d04b10c0eb458b6a858f21245e1841d0bd610ec304969f2c1e4b149ff8b7d0d7a0b1c04682f92db614da17fc3130199094e01380cc83ff07fc12942f9ac4a10ec01386092c4d079e0f38a8485cb17bc33540eb8572071c075864f019a009c28888492c1e03b437391e906564eec9e1885f23da47944648b750e0a4ffa075c15f038e0ae4066802705ca5e0407542e58c020334b0780ed0dce0cac430925d0ae21454901800f0bde182442480cd0df24acc95a86b9290e4b0c031867d23fe1c148fb40cd85f20404998800f00ca17bc30488492c1e606c21d969f17a6057c1728b932b262f2c3a482ff0c3a2f0437b82b90aa203341c6851b257221cc8c591e511921d9c93642ff80ca0b945c99593179621245e987493036057c5e082b9019a21cc46492910862186c50742e580ca21245e9800f06da0b940468195178e4b5c463924f22ea2f020cad60f109218242d09309097a13541e385c5161a1a841b5819485cb10cc1b6806510922f4c2f5841908761824b4f981b001e17bc5e588bb2c4a063417281e12e42114c0998bc70e2610c42b08a5d08fa023447542f987460192172c06505c7106447284c885ab13542aa42d395b604044a98ba0858f51dc485838504b10a9e3eb829b0daa109444183fe84e70fbca0a40e381c60c3c53e831316a108b621e829b2d65084e01181d904260c5418c8ba084272c4c5a4421189a24aea105d05308b2109c82e92fd20ad082600f803d2c9d077693a841b07ee5fa41b0814f0ab105be8089001082e401a0a5c0b708bd045e189831b112d036e2358dc481975b4cb2a961d13d9031e90784172395011e1ec801e8047011c0118109019627fc08280c5018e03ba062c6090b4a56240bb958d2db65d641f783f907f6036c1ec80c502b606ec43b9354818b17b428e946f018a175206dd58907f60fe4ac681770b4a1824a1b88ef037e00941e280bb251605bc15f82aa818f077c01180cb020a04244ff80db07520f6410480c70aca011c6d489190c120774183820b1bc214cc2f889bf0296045c6e9420b8ef2082a0eec023008e032c08280db07b204244ff8209018e36a448c81dd023208420eec023008e032c082810913fe0ea41ec82090aca182429985f1137e052c67481178e6617941b2881f2941036e06380471b52032c0118919021227fc0ef811707421e7c08c85f101b60c1c6618cd103ba104450a832911b2118c3f18853068a169c35e87850daa33942f48a470999045e0638565008e36a406580231232041408489ff0eb21e7c08d8113023217c40ef874901b60c1c6618cd103ba2524208832911b23e247fe904f068a027c274811681b733bc6bf843123b2180c46d88210735031e2b28023019604244ff80c7045a036a063c1090046011c06589ff020a1594b048da90c1208241ec83a9018e57ecba096d127ba0b4c39980250c620234bd6928b0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0xe400b94fb0c4a4bcc294852f024e43841139074824f00e42978529048e190c32c86570cba0a14014801729f60e8c061862525e604440178093024e447c83e8227836a5c1a093c02f0c860dca088cf651eaa3efc7d5803b276a001400e880125a24c041b9847a802f005c01494f929f650a200bc1270222030c0898039005209ec32e865b0cb2190c1238011000e005c3d3844307aa089c891837525f9089e00880070076039415987f70ff6204c41e831d08f60b5c2948a2522c5049e014940f29f250a4061811305d5044608882851f65044632e9127018609ec08891670052189c159812726d2487a08bc509015d030e01c8117005e030c01494f904f6195c12382272096417ca07903b061f289c9da8004844f00e408b802f018600a4a7c827b0cba091c113903d20920394a0787fb206a1f2c02b943c844f045c02c80c3005253e432e8247300253ec113857f03a1089e8209039032e08aa08bc039005253e413d82850cba195c32c8625048e3cb47958f331e6a03943f987fb0df620f497983a300a6194433a8f29065e0d02061c02929f20a14084811b1e6e144430d8f308073045c08d8117005253e413d865d0cb6195c1238039207e415482380590456065ca7d90368073045c01c802904f6197432d8657061e443c8a7802d09161a4c06191c5109a186ca0788ad00ca43541138706861f045c02a8039005209ec32e865b0c4a091c187802d045603dc0c781970fe61bec1c584a325b216148e5914d0cf252121c5d0c921a6521432786790b06435a187d10d0c360bae0328019002108ae01695a901ed045e01494f904f60a1432e865b0cae189c1238f5d1ede3e4c79782b300be044c9a093691f2900e6142865b1f32046c01c802904f6197432d915322220acc09391df065e4e7201cc65b0cae476a014c1170cb600a41428f8d0cae197401c91bb048e442c01680f70fe61bec37f93c32379045e32d80670456186c08b8029050a3e3a115c6570cb60a1401481171f26019438093c31f29045e03380290cb6195c08b91c50c36144403380458c36011208bc0670cae196c32e80290072091c08b861b221a046c01682b3024e03dc11591c6822f195c32c8065061e0bac003841f084a045c008430f8f3a019e01482850cb63e648e086570cb600a403391da84571fcc37d838a80cf00a432e865b2222195c32d80290072091c01680f70fe61bec27a86ff05a24e748ef403984f6453c8a9827b229a186c032870127864542014c27b0cae00e421380670052455c11593c322b108ae38080650c36456a014c0670072109c32e822b2786100430d911b0052480a115c03900b2019c01784270cae18a4123830f080214448ff939d077a001c16880050f4e19e41ed822b253a0ffa187c65700ce0a1432d830e880300e402c8067005e109c32e8657048e019420487c510021bfc8fc84010ff620f41ff818f0117008c045440980ca019c01c802f084e197432b8659048e4b44980840123f644541ff95ed036a427a200c0e50e02445a1dec3bd255d019e01c842704f60a1432e8657048e0bdc8aa911301ca1fcc37d86ff278647a201cc28500ce3e6c142865d00ce3d7c12386571f3e03943fd883d007600e40da83ff0c363e9a1ffc6430801019e01c827b050a197432b8643048e0ffc0338f731eb23ddc0da803b01ca1fec41e8401050a09ec30d8f7e880316c42948511002e11ea1ffc8370fe600e4142865d0cae190c12383a307fe00ec072820508f63eac19c85292a350ffe1428f651ec20ffc9e18f6687ff1c04032861b1ed5019e123865d050a019c01c86fb09ea19d4168939d1ece0d0601d82850cae190c123939d1f5a3ef40da80e50ff620f41d1847b0a5216c430d8fc8807309ec142865d0cae196412383ff00720d042048fa31ef63efc07b93650fe61bec27a867505a24e747e243ff9e823cf479d8f4700ce00ec07b87f30df613d433a82d1273a3d221a0c3ff0a5e0a1432e86571ebe3e7c1a082b30746081a1ffc52f007209ec142865d0c86091c1d1847b106e20fc37d87b72bda3d6403384f50cea0b449ce8f668747130c00b850c871713d40c9c2d12739023e2978193011d0dd628880070f4e0f6c1ea8a2506ba157a1a1d48d05ea144219bc61b07150cbea7c827b27860bb2175c00712a2144a014c2b31131005ea72802907aa196432b839f002e04e4175879f0cae197432c839f0796196c34992b3065e00c420089d4865f1b2436284c3196a28cc19786f10dce1d2c1d142eba9ca130c01483d5011a196432b839f050a1e7c32b865b0c4e18941b2980125e6004c90c84c1304100a601484c3050a189417594f906860dd419b43c78c3226121bac657050a242c4ea850b0cae196c32c86270c4a1bc497994fb02965e74c10819d0376003a1a1c28509860bac1a194f90052005c09c865b0cae196436286c90a161bc431f8cb4868753e43128051066f28d497942eb8052005c09c84c304f6196c32b8659066e1b241a1800700a2556c32286f1190e0fbc1f992b3060a0bac62b4343802e130c01483370d921b1409c865d0cb6195c32c850b0de232d401889d501b2034c1a14337850a196c32b83370a150bd6003861b291900a600b827b050a195c32c8625048e0bd4003948d0052186c24d82f68053189431487550d921afc01486590cae) (q (ReplayFast.packedGroup 6 0x41648049157015a19c401d405d8366042480e906523e245a4056867b118609441238249234244a41aa835a80b7016c20b806120c9016e82c805f22ad0156084805300aa4074832916921ce42bc01a80ad05ae07b409487d90f61015620b90592012427c8ab90db27c600d405681ed0252151a029c10920aa400c8dd914f239e02b433d803b84aa230a003c0070f3a48a2014d1c52412105c8f34017a3be480c2138fc88007197432b8073000600ec008850d002e5cf401880290c224ba40e9402d8e02480c8bd913d23be01748374029805201cc01d8101005a1c04959921e802f01cc01d8029005a005c32e93c3020202ac38091b1227a112c1598aaa805301cc01d850d000609f400b865b0cae196402a80530cb2195c32d801700e6000c13e803b0a1a00440148055861e0042029c011012627fa01dc03b0006048400b86570cb2014c1a880f30f39014e01d80030242195c32c80f310a900ee00180a1024200b4312849f04fa005c32e865b015600ec222918900b6464a01dc003002e02ac09189d5024200b4312849f04fa01cc32e865b0cae196432182470a12523401d805300aa016c05990ff1fda411433d84c7056a00d4c0940b3867e0acc100813f14a61fcc26384130df63fd4a428fd480b7452c884805d20a10156137813f098e403a029c509291a02ac09191c100a60acc15a8fe280a704fc52982b911fa1bc40e280530d8a18cc1d3403b8c9204fc8f084c71fe23f4c805805d1fd500b60018073002e195c32c802d0076485430d92388077195c00b8073000609f4312849f005a00ec02a80ab0c3600e49e182152425015613e80170cba196c32b812102460154055403b8cb2195c00b8073000609f4016803b291a0a8c04989ff024203ca01dc657002e01cc001802d0076465c30d91ac8077195c001827d0f3e00ec8bb82d105b24e7491a403b8cae196c32e800304fa189424f824722ee476c8ff9139007613d202ac61b07d2471488f91e720be60a48af402d8022001c050856f0f4e11148d6400380e60bac18f93db00e6005c32e865b0cb2091c001861b005a015402d93db021e1c0405980c3084e480c173939c81673e2c7b58fc908960acc072939d2b7e1fda02dd18922223e640d1822b00b6470202ac61b0cae4f6c32d8364805b000c30d831f0cae4f6c32d836500e6040428480af0006186c18f80170156196432b834327b6197432d8247021e00b426380551f163dac225833f058901560618427023e403a016c509015e186c05583fb231201540d185a7001d000e32b86590006523432d831f27b6083400b865d0156601c01684c30a1a02d419a80550d8a03c4225919e80ab130c0b98a1b14d604e402982b30666112c88040538e3a3302016c31f27b601cc00b865d0cb6195c32c8247278600b408b810080070c7c9ed8073002e197432d86570cb2091c30c80530006040428680b30caa00b60938315005a1c0402d91e88007196c32c820d002e197432b8643048e142408f89d5044e0fa40018f8f1ec23eac78f833f098e31941f8813e80070fa418a81a300aa109c889900708fe08ac001891a80ab46e4886805b0455014e32d831f27b601cc00b865d0cae091c029850927b6089c02a8f9b1e623e3c7b08fab08960acc07287f30fee229c4099221063a064c7d64055a7b6089c18a81a3001e06fc03b820b00aa08ac08940538cb2195c32d865d03d600b40298055041507ae08092b3024f3eac3808fac805b083411381a3005a044e8868427222500b601695a929ed043e13d8fcc818700bc213905b2326446ca7b87f5021d01ce03980c3024e044c79b4127818601cc093827d02264132061c0730212144432b865901e501ce09381090a2214342f784c3002e197432d86570cb21894321824706d602cc19780730c36030c106822705ee044432a811b1ec23e6c7d681eb067e0acc07286af040e1fcc38b8370822345542138f728187030c039c0170cb6195c32c807301560442039c32f0c4a0dac093807322b6109c7bf40738212144432b865b0a1a17bc05986250c4e01cc0838609048a08c404680230c3a57e408c811b1e4e052c203863a865f049c32d832f22a609f408d8f98865f0424288865b0c36030c08d8f8e818709f406142e58a1a0b94288431f802e18944a0430f807201c4079428593b20332038c5ef00e202ce05d80b309e109ee8f08427240900ee01d8a98844f3e0c8c184272315088621391ee841b47248f584271f5d049e11080170cba196c32b86590c4a044c0618221050e127c12393c30156044482d906d208a41bc82882b30e02112c18f411182121444a46850d0bde01a430480230c3a60440b2942114e25a142d6820d2b26062c8da40c38212144432b8659018603ceb0793a30c8a1e7a061c0170cba0a1c08480231772042400b86570a22196401c8093a7861e7c32283ef253100e621c845127864a62014c2a30f3d005e061811301e600a4a7d862525e6195c00b80c3007209ec142865d0cb2190c1238f7722be43348b990f7005e023c84481b506ba0ce4049820481e7091c32c86570cba0a140148039002e53ec1d18643022200bc0799215061e43aa079c039048e190c32c86570cba0a14014801729f60e8c0618111005e049c23d8837107e1bec3e6948501e619e400293b5032e4382093c6570052) (ReplayFast.packedGroup 6 0x5bc2258001015e033c646407f8142007c106816303d6050c05c86ab018201fc5b041eba316460c20b81ee828708340b180a1036a112c0f591c304d6050a0f5c20d089600041398dd283d3482c20b91e8833707a422581eb027202bc60b819b061a0bb46419315059109ce09c80ae80ff01fc36e40c18136028416f801f012a1be49ba80c12dba09ca12ec7150a3a06940b6407f80a2048c04d80a105be007c04a80ab254e10742ce807f07ee02fc43741c98a420722086c25d04d6447200cc10d003100be017801880e301c400c430f878e0062022c04500310c0ea468018807700ec00c4093812600620c2c18500310bfe40b801882db05b400c42f9a916006217bc2f9003103160628018816302c400c42eb96820062174c84900310906120801883fb07f400c42e7924a0062171c93300310b5e322801885a325d400c42c5a05a006215fc8ef00310ade335801885631b0400c42af8aa20062151c80900310a7e3788018853b188400c428fa4a20062143d81b003108a6114801884f7583c00c4279ac12006213bd5d1003109beaad801884cb4e8400c4257a03e006212acda9003102e605c801884a350a400c424ba7460062124c6070031091630880188473168400c42338b4e0062117c5a5003108ae2f68018844f182400c42218f360062106c5090031082e30e8018840f186400c42018c2a00620fcc613003107b62f7801883d7306c6e9830d0602321c1328ce883d3062c41741cb837a06ec050801e83171e0402889b882d71ad414e4161828a1be209ec625090d045e00c814519de182408b85ed027a0afcac9816b0b4214740668d7f1bc214241d489c1076a1be41ef9142827b006408b8dd9027a03343a48603028a33bc21a8dcb0e4a05843cc8d7f11b610fc92e824b0303057c17e413d8032051430492690b4e0d7a08bc0190c12045c06692691afe12e40a2813d1bb24bd43a9875905fd04f600c81170302033208bc01903d23764ac98d7f1b9618140a28725031e374c6778435031637840288c8d082a1d2c2f2813d0f3223643f181cb019e045a0f4cdcb028a1c9437c818f0aca0c0c3a382b925ea16b48f441618ea605846e5872511c20bf20c5c0cd02d6374cac98d7f027a1c74119416b8032051467784350ef218242f685a1203e147428483c71b961c940579447096210649a6816b01da18fc64640f3831603ca0f1c68703c34bcc0e2c06f0b7906e63418028836b02843554195886e492c15e41938c1603e43a781f72d7105ce0b981c31fe609548104173a16609548454159850e0a3c025957a821b1494086413f87a21e7a096c135016630c4080408fa63a1214163855481171aac00192b880e7010c0f44067a5e6049402cc79f00a25fd202bc3bf027500be2d38fa700ae00bc8e08467025a0454807402f831e1164017806723ee464c355824700064ae435192070d06456c02c8e79100e1f2c04540579f4e063c084805700e6470422c802f23ee1aac00193c30f7e480c13b940522b501ce05585090c2a169c2d295bd12ba01cc0f1920480af142408485a71f4e063c0d790dd00ae019c8e0863926c24c5c8ff911b13d208aa033c1b5214606bc86e85a708b247dcae386ab2236091c03383d9011e1a8cac89204825b119c31c93612236403c8ff82b7059202ca089c6e7240502ce0088aab025a29d4059834b0eca044a096c011045d044e080830515490046008813f15750046059834b02262acc00895932c16606c55481f914e9044e00880b30696564c04681950a1902ce0898aab01662acc28b8159087604b20acc0110f360b8c55d412d825a2a9c50784551552152453a413180061aaa059c7490202044c555801108761824424969f026218842d3960901661544558413194ea10ec0968aa7248a187c54682af1551044e0898abb088600444bb8ab303b625ac53a41138262044c554413182622a9c2118773002210ac1d7874d0c1254ec46d882124ba05cc0ed844114ea07f40e9815f06fa17641938ab3080658142d383b302b105ce22189fe826304b4555801102262aa43048101060a0a7c552815f107504b6008812d026229d4208813f157617ac0f08da9155104fe4248010826300440988849157504c609683bf2aa904b600887130e3e08a455d41138226076c53a41139b52004201dc06b0075043e33393a681e746948c484172325019614d88f705d1006603280190261039615c91e4818747341108fb281670ff436e800480e7169cbeb405f817a06e202ec14500422fd202dc4d5009a1554b584053825a029a022c09f03f900ee2f680a3117616844e7402980761aaa003c007005219f401dc0030d4500a63558007807651a40908029000e014c0229065082e4162022d46900b606b40358123008a301402e901d23e22f14894405d882e4f8c80487f922290116a34805b02460424022901d23e24684056867b04a2230a022d469082e01148ff405ba2d2105c8ab4055801e142400c80cc80a7048c0908052800f00eca348029035a048c09081090d1208e402a84cf000e016c82a9003221e192c158897d0986568c8ed405b84721a2402a84cf28d2048c08484172012445412b918d2952112c3fb8813071e0c92003c0070c3648a202ac2792a0100eea348121007601b4919403b8246048402981090052016c02a805d082e))) (q (ReplayFast.packedGroup 6 0x58e29e928e8093083445584f90c4e08ac0a580490103091429d89848093083427c86e502c604e402a812300920e6c040870501ef02e404740818246012410686e502c60e6c27c88ab02720154981811f1f520224040905d223a479407b87f3114e4884959920a82c722ac313814b09f2260c0a3c24904ae14741874139841a08cc00040bf824608343808703017e1b9427c804904660e6a05fc20d017e0cdc00d8320817f08341b2818b018600bc9e4809d9f76109c8ea4097828a0e5c0104083835a17542c081330105023e0ed811681071d3c058405d887e05fc478405983b62a5200dc3370a1a020c00d8221137200a436e849f00ba0162041c01b044226e401486dd083a1eb4047814100b227c43ab850d0172051409093a9017e025c0a3859b01060c8c1c7920a81070a5c041870303d1006e00d850c80cf04e48a682d9238d006e047818b00ce033c0fc82710242127c0b1830f00b21ad404e84c10db6006c314824104ca02c421f97e280cf03ec0c5808f02820dac033408fa6065f143fe93c71336059c10b800d0012143402c80fb031628fc9798389011e0004b70416b9f62483c22391ec82cf1ff44cd80b482c7058c07d850c82c7173c02c833702821434090825104ca051c1fc82ce80ff01fc8c5408f840e0cdc0fc8639070a511a02ec36b27b62cf40924059866e07e4355816700ba14340c5800102d64bcc24d830f00f2071428e808f037e0f5c02c405d82ce0cdc0bd800f02ce1aac19b95d90ffa02d410b850d03160514a8097b7275201740b1855682f71aac0a0850d02e7062c1b5849b25e6061c1284167866e1434067839902ce00fc2b1824082cf0cdc286899b031604840678399001e07e40e884a101620104064859d028a09ec12595932752059c1778235233105c686c90d3082e437a0b6c305151d058e3748376828f07e400d81332b060c3a07dc18b00510316124822b139d02ee2138fac813f0934152401f87b6007a03fd195082e460a039c2570a3a143426a82e680330064117960b02ee5624521818507de1474039879e803302ec0a38019049208bc03f80fb02c6027c0624163813e0924117807f07b606f40b8858b011a054e074850c81f7027c12481530ba2173c07d85c3045e0aac2c481b127b60c1c1444153834a0924117829881f708bc124851d05f206941f54019845e006428e82f9034a1c5200cc02302ee051c0a9827504fe02ec1179593013e092403f81bd0b3600640b182e30d5a05b410f94c701f505b6b28815a81f7040405982fb01f5058e1178147013e092403f80c482a708bc0a3809f049201fc0a983db018b194c06289fe82a708bc0a981770b35054e0a380bb2b260114b3d40bb845e05dc05d414d845e134a0a3c147003e08bca1b958c828f007c0a3803f057d051e124822f00fe0292087c04300de029207fd09d2132105c85240f1882e4842074c1ed253503961248029011627ea064c51d05f102ee014808b1349023e117817b2f3a072a03eca6d1a4d01ee117959302ee004c06781bf050e0f72018c031019e00040e581bf055a01ec1eb8359073e1e7c0d4407baf3a4bd2018c0cf0002004c0e581bf0062053c03d947907ba2d8405c407b85a2273414f4031a63a096c4c186ad05a1004e0188013039500c60008177038d004e00080cf037e0f64009868b0d1e0a2c0258031028e0902018c3bb02b609240ba85988027000497980cf037e0f640008013002a00240e2807b05164c0c24d815b049208ac28e80e9053e4f64028810e8003033c0a0930300620a4414583d907a60f6c047836d00024c740d3807d028e1c541508137059207cc07f835e8003033c0a0930300620a2c14883d307b60f640e58077028a000497281170c4a0684240408fa78e062c004814525c900c601882e90062033c0a080512606023c1cd836d132e0124026818b0c7219840e086db0c6e02ec12a83dc81770e84a80815f079a108c39a88310eae0da40008327148a05cc62097251825023e06781410062014435e807d0396070404796ff08c20e7a047c14126060f74ac9838905420e4a03ec2e10ee64c74a74804d0a860c0c0fc808f0baa02ec05b81248063033c0a0930300fa02d40df931d04b653a43fe926b0c4a0db401884dd1326080c1214031819e06fc05a812b059200c41ca80c9254e0a8412180f106620d5a03ec0cf0282058c1bd822b00fa07e40a980e507360db40a68049288e0f9c28e82a10002045a072c37b073a4c0c35e82c91156034c33282c701ca15540e540e58d7a0b240d380c9267e0f7203ec16300fa033c0a0837b058a1724115839b06da053402488bd07ce1f1a03ec0cf0282058c1bd82c50b924c0c35e82c90062047c455804901a61994959816d01ca4b740d3807d28be06a20b1c0cf02824c0c36e836d09ba27a4067814102c656340c98177132d058e0b183d70f3d058e06786dd06da0a8409b8153800202e20a1c2b9081a4792072c1f502d9033e113807e8183112cabe8ffe80ff028404d809500fe0b7cac692f480ff0834050807f04560b1406780b904421aac0608b610dba511c2e781c8819f000404d820d00fe097411580a101ca06d406740e58246028400f81eb2b564c0c0a9842d05920a8464640cf8896372c6108dd904d6039203fc123041a028400f816303d601fc02883510d56) (q (ReplayFast.packedGroup 6 0x4ae40b0822b0002089c0138021130a082c2a0801b12c61ba418282fb0d4e322202ac20d02c20144115800102720154113820b00362da42ab407d84560202030d1f1084e3ed2028c05127860184106818b00520142030c05100c2025419b8051041a01f424080010136033c02a95a5013602e48cc8701232d02e60cf80b90e020e0442090a88173066414a884121c1026e1908701017502560008095041a01f424080510026026c38080172062477c09095a5056a131c05591b10896066c4cc8c8281370254106807d0902014404d836523fe476c09095a520da02ac49384fb01b5026e04a820d00fa1204028801323f2475c81284271f7a0484ad290690156469c0cd827d050645c45e29132812b0144030c013287253e4092405180a20004030809182c22d82030c051012a000419b8161017d0146106818b00ee083403e84810122062c00d809500260424916902323aa01748fb812101e20ec48338201048a02b427d82db00c203d49e28845092e159402886db0c6e1ad44c293570eaa2dea028c013012a083400d9023048a080403e80510dae070c35a90b5130a06cc01f97e6812b083403e8481000200c400d818b012201dc381809481230834a038051012100c604d80b9000e0d1c19b803100b902e63828000813700043828001012e0cdc5b040978e0648d203ec00100260834959807d0262025c05c809b017f023c91440b98cc6197c11489df0db9025e00092b300fa04c404d80972459026e000870300024acc03e8131011e189491a863900ee02568ef84172405023e3828701245901f695986250002083419b801b00522d82033c04325661212000c1450df20002024c18b25d900c600981e2800301f40338031017201dc047820d000204e41178481090618a4313800d0a4e012203ec06700620834009807700fa0cdc02e812101ee003c0d9809b035a025408e408f811e015203bc01303c1019e10680130c5e019c1008245011a01dc24e85d70af623cc024824080ef019c100820d066e091403b803100ba048407b800f035a0742057c0130472175c050c33700b9019e03393db00fb00c4106800101ee0152033c07d00ce01ee090906080cf08343178013024a19b4018807b0c4a019c34881410902096c2428147042e02d41c688ba80cf08343178013024a19b4076807d0c4a02e405785d7028e12040338117085e1cac707407b841a004c03d407d841a00c4009807d00f700042eb82ff00f501f602a814501720eb2018c20d0052062c34180b9002600c409080a1019e015417682dd2b4a418403e40a180521a0c018812105da08340c580b90026569419b82dd0d56028402a86a900fb0b246778c5d078610b2018c20d005218bc00981250cda02e40188201048a01dc19b818b0d061a040578985017e005c1b280d30182571c0a282c906521bbc03e40d3802608343928211026d02fe19b8201041a062c3128631057614f417a4049848a080402440778c5e189424084850a760126005808d039900c6014820d0d02189401880c3090208ac15b4031840e07e405c802900260494106867f0d0218bc312811701f213044c280310902096c15880b50d56094c0ed80548063004c092820d02ea1d3c05c811700521a04312863103b6003c0188177029900c610681750026149c150926b2f3e5efa009c013048a01240918249006260040fc80c28063004c0fc82450061004e0098201040e01240918077018602de340802880ef080410380318092048c7d9921108b24732009c20d0026052c05b862f00620cdc03b849d276a0bcc24d8277002a00241688055024605542024077802600c419b814b0c5e048c024802900bb02748fb91c108b23e9a018c14b0c5e048c024803100520502018c14b0c5e083405b80fd05e5004e009805d0092048c08f80290d0219f434182ed0062015403b833701e60d9435480170e020eb203bc11f00521a0c33e86ab048e1a040248123041a042419080bb0e0202fc0578457024e41840f8891f0502444a018c98501a6047c00980290d0619f4340863100ba0124091818f00620cdc03b8111017f02ec8dc82ed20a6418405f41118092048c05d820d015e047c0848457024e3e6ca028110824f0bb421390611e6202fe27d8d12817747a405d91c680ef048c02480bf23d2471c21381268063082c1629356802700c44c285d100261604069401380620cdc0098055130a047c069813301e6051413286f9087e063403b808f01f71aa401040f3823e09ea06cc5d102c5034e08f82508063004c4c280490246047c0a08031038e0942018c0490246050410681750a3a162cb1b8216802701744c2804902460834069820b02ea05049ed80d901e6004c29381c7055a085c01881bf0a8a0cec16b813e802701240918141041a162cac981bf00261a5c1ee40f38092048c0a0820d02ea03cc28e858b042e1a5ca8340f38092048c0a0820d25ea071c01888bf2fe90366314851f0a4608da069c04902460cdc06c863104ee034a06cc22f04660cdc02481230a4e005497a80d3805e027604e8417088e3e6202ec11f01a609ec02e40d3841a03ea02ec20d0036082c4c285d10092047c0b3805105860b0406c80d30f5a0744132817300ba17749ab83f7069214fc1b483df01e5059e106801b130a047c36e820b0ba2092c0e883ab0f15) (ReplayFast.packedGroup 6 0x136113960b050e0004056804d0162071c042404d87a202ac0fc80bf07a2070430f804d037e04ac0ad854302f2009415e83f50002054a05fc0b10282582ca2d80bf07a2504c2518194817f02c40a0960b15f6582c3ac80b10282516c4ed80010df202fc0118215243902fe1d28a4506320a92058c6ab07b607040148683202a1c3c0ac4047808e09e480a879e808f011c00584e32dfd011e0a7823304560be42af85c90e6a082c0588047017e1aac14181dd0f3d02fe0a7823304560be42e4820b0abe1cd43cf80b1029e08cc06493ed05f2172400080ad046610ec14e809281731e7c10540b18466053c06481c103760f643558386815f076c0ec8af6815b03bc1718464813b089cc0880a303a200540584097813e004a04ac7490025024e3a48030812308e4062408f820a08ec09a404b8a3a039402540858eb21d240b5408380020704021964e810308bc1db407d8192000438a897102810086010830a80f704040f28dca80ef077c5cc406d8572044a033c2271345018e0e881d308825b6a02dc4d51309012e11c80c900b614741158249130a135c26c835d0472032414f814127b60004979868b0d420b44137873d0096039c1ef828d00c30b24096405b853e1cbc28e8239045605240a78911161a092400089cf01ca05044c28059897612f4031849900490156be183e080a316b400bc017046608e402a8213002d00e6301876f116e493c43887952a7210a411381d303022e6200bc059000208cc11c834b002e03745398a7d078254ec2069778802f08e4000834b002e068c0cb808900720ba455180d5152207ec4a684330c3e2a4a00bc2390002016402882330152005c02d86ab093a3e7419b809c80b7089c1438060802f089c02c80510466000405482390d26016c0e981d1087e1bdc3ac801680c3074c21f83e3046a263202dc69300b6128c050405b893a008202cc00100b208e41524059800208cc11c874911e901560ec80dc80a3091404684e10015012612284e0807302240428058805b1d245ce401d803a0004024803906da00b4286803300a20004272805523e2402408a81fa80ab111c0e1901c806702341008245289a01342a784d511d626143148033025e08bc2934051a15e111c84f4039803a00e4057832080730124028811500024ecc02a92130dca143410a84d5243207e4187803900521a0c049854126c226741f480b2807300a434186ab158600e4059828107d101569f8833714d201463729013066e40aa024c049003a0c841b686e51c7e015402881f91f85015679181c31e8d014602d836280930cdc7e14035819a008c0804033809a5f9a00ec00508de02dc1a383371f86116419b9228800b002c002801d016e0124904401d800a02dc8e7400b80021432002c00b1f263eac01a8585000a51340ce8050800b00d411c93611eca192c2c28f550b0600142bd82491c7e1a4c2768f2327b600cc7bb824f003a2004980820506721d847df93e9070500d602a854d00c23efa005c0350016000404281fa80171a4c033800b28b60574a2d915f038e0ab44c186f721c20014272905f003a0dfc809400b80ce3bc41248309223e099c036822b0a3a175426a83c5090a002c00482f280db25b49ed915f08ce404c12485651de207b426a85d50b1e162c00290e106f2007440288070fbe1f2c0b4810b214e417c026813d06d5019e024805080c34ed425a4055a5ea126c312834c80a3003c119822f12190126100824509aa01f44c2857b006f4bd424d80152f4d00d63498345066e476a016c02d239e3e4c22391ba805b018422c84171f3d004e016803100260cdc8f18417240d00c606391ec805b005c009818f008600b400080a901466044123806b00da418c87291652b560014018827f224a1c14159942a806306648ce402d802e4f54021818f00020cdc05492e9048e00b40c780430002028c00a96cf218e0644877402d866e0914294854f011a00dc33488ea802f004c00b816a80430d9c20b84471f2d005e19b9207066e111c7e74013a41e0cdc9184007a3c6481c2138fce800301440008013041a005c003943900ee175ca34818b04722d82003c017000208340039481008656ac242802125660202010c017041a001ca4095ab00020cdc5b08007041a019c00b4007800208340038337003602440dc93c300a2005c0038021066e083400d812100260bb401682dd05920fa462a8c59044a314a010c337004100b60038017066e01ea010c51d01c9001e00b81210002001c010808100521a0c07d4021841a062c014805104ae005c090822b041a04e41138265087e0744105808d11765894ac18082800f008400b820d0092001a010c017024200b49e18020805b1af4028852900260424018902320ce475405682b5098e00d4326856b01a1008600b81210002023c01482dd0d0600b200bc0010026083409281610042025404b833700aa1c0400b4055841a00040b080210026049404a809700aa00a40c580af866e0d9204bc0c30036026a02ac013024a02540108055028102560288013041a01dc2eb862f0cda051a02ac021015e0142010c1610002008432d866116c20cdc040402182c2004c09280510002083412d84850016008433695830c5e015419b8029010302fc047809680ab5fb49338b608043083412d8051090a01f40a3898300aa)))) (q (q (ReplayFast.packedGroup 6 0xc15b401b8006006c0df4017811a005c00e802b0002147411582490baa04ac01789a9004900be12486ad02fa0b54242402b8492095c28e80c9051e023420d822b0baa135405a844d069e017a00ec00102a201cc0644017811a1474124841b04560f2421b832d017a060c5868151016900461248103041e07dc3d7400d820a0004080805302da029a004c01f01b9001e00b800d0012001c19b824500060054000843f03a6007402e809d0082004200ec245087e074c0018001006a0b4c118894707420e3c3a48038802f003400382450006000400e82d3002e20ea00ec00d00021d6404b4017800e0cdc000875f00b900360038015066e02ac1e78759000e000c06e80950013001c10080030b5a000400482a90a7a00c2003c001000e03bc1748464800f00340038141000203fc00b825500420374071800f05a607b4116822704160a9c3cf4017828200040068017003601ac00f81c302de574c01e804505e200744ff401781ba08fc02682d2801b001c0a08001031e005c010807f01fe06440b8806b0146003437680ff031e06440b8801700fe0f2c1e797930125001e0a08007000200fc04e401d81ae143200bc19f01fd00469d68094801303bc1148464800b091c3558017000200240158011000a050427184e5003a00bc043803308ba033402180ef04920c24164404380023e6c15c807a806700bc043802b002e3ea2017c005002200ac00b80090282138c272801d005e1354000808d00662a0c6518001028603ba019c0170002040422e802b01123ea200ec1410002091c00e402f933a0502004d4ef0056005c002814109c61394000801100662b0c0178009019900ce00b8011005e0334142845d0df2482a017c02b002e02242068fa8802f00ac00294ef014253bc1238017005600440f684e3066e4d840178043010a0f941c882ba805f091c00b9361066e004401984e304de00bcbd980ab00aa132a017c2472b260052015c011048e008600080a880230044123802f000a00440008003048e1aac0a080410042001cb274011a9de000c0028011005613940a0402b802200040018247000e0822008c0050022001c0108003048e020c086807e803b023c60481008023000c0a084e30002007c123806080130c6418680b2800b091c9ed80b7003a0144198804f003a00ac05b8005000209ec004944125ea4f6cb6d891d002100160278247003a0014000805904f64f6c1b587ef0c4a247410e807108760ee202cc247003a086c312836b04f6013e000804e80a301bc0208098809f02dc00e804f27b6091cbdd8330809f013c57d8050809f091c00e97bb009e564c1ee83550101013e123959307c5007605b804f27b6091c000805b00b207fc03c843900ca0046123800100b609249ed81ed050e09ec174858b06d629e42ea801d09b21d0c15a8119002101e612481ed050e10ecb1d858b1309016e00c80a880b3001405b804f04924f6c0f6824721e2023402880590b1603a42ea84d913ba06241f14059849220ea028c00100a5013e9ed824727da5edc00ac00300a1001612394030002138c00a8059048e016c9ed8331115600149b0804f043623a4490801709a20bac14785c90dee071c0eb400580b222ac26a824700b611bc00293db03fe07b41648743056a01e457d82490baa162c41d4079848e037c0808301154901669ed862525e60dac03c82ed050e014a00ac0150c4e4da200ad44100120054a3c824927b6091c02d81ff090e01649844053848e0414029409980020292042c79f13d1016e000810e808709a40218f5b04da440a021c25f04c23e12013c431003e2e140ec802715c100beb89804726c100860d5801a800f069400d400380020cdc0038085046608bc0178003048a0b8431c960d09aa03641814003845e021412a8759093a000c00f822f01de010c3a48020805f000c042800705c2007c0218233045e21ec12a849d013e1d640104003800e00a431882e10d56000c1198337057602149ab8030800f007c3cf80010a1a02140d780430466001c02d9361052208cc02d9361000e007c117800101de026404281af008600bc13182b904aa303461d8c351452306202dc0070132010c02e4007803e08bc00080ef0132010c11986ab0052022c001863100b61d24003405b848a080402d4099893a021600f822f000203bc3a48085005218c405b86ab0006022c021823304020cdc122850d000e016e1f6805a810b007c117800101de0914021825504a220ec0e987490eb21bdc1f783f900420004119801f26c218e423382cd13fd010e0d683370085006e00082271076007c4ff801b044e094403481d31076007c021810701ae134436a879e8037089c41d825103a6010c00d859f003e13444ff404380860136113883a8087000400f8043044e074c12883ef07f2032a021c04327da0b940db81b30466010c04c801f01de089c12a81d30eb21d241fb83ef218e46dc8779207025201345bd84171196478c52c8c0f268901368db90c7050609f41b091412302112c19e836f1a51010e1178184804b009425e850c8063143412284d71309007e143801f066e24d200fc255009a582c3ac80cf00460a9400f82150df2089c143843b2c92069481781c3217d007e011804d003e033cb05843908a20fcc13d829d03fa0a945fe8043006200a49e186832ae5) (q (ReplayFast.packedGroup 5 0x110c00c801b004a03b415181d50df210fc18880b3131200c2012c001085e110c01388a1195a03ba00dc22700020404b8088dd115e1b9c221838f060a1c1c53b831701c61af44b4829b10760a8c41a8a73084a2f6a00cc001001a0404002970111ba1eec46d925d0c0a1b9c221825501c2027c1a58035004e057c0768250802f00040808005001a110c0ed8a8304aa0384023809f069651d4a9d91fd04b1003600681db000900360008227002e005400284432b2600943b2801902ee006c04080630f5e056c1ec800c803705dc00d401780020d2c0028101002e10bc10a86f90c061e5c46e87bb006e0c145624037844e00041a58603011a00540f682b909fa12c42ea803723d1005e113800106960014080860310760a8c0af80ed004e2c6c00b851704aa2994573402785725c0437388dd0f760caa00bc001000a076c5414015800a005400084430006005c077959303b600960008443039e04045418a7b007e5c0200bc2270002110c001810103b62a0c0f3815f10762b6a00ac001000a110c0808239002a0d2c05787490dce0ae4217852c802b000411c834b0006001454182b9000204043a4842f044500160008005002a005c1a587490c06040457b86e7254a236c46e925d0f76019c0af8034802f564c0024015844e000421b81012b260d2c0048749002a0b8c30f80672d3e17d40af80251646009c1df8016804b00041138101071e07b4105874901aa2b5c15c82af0116479200ad593002a0f3c19b80aa802f0bf443c8258800b001401c4013844e160431d4005800210ec174801f0202004c5788a7b15ce17ac373838f00ae2b4492286ab01522a4c0028089256a3eda009c227000210cc13d80ed08760ba4143801f03da04040468017007a0bdc1a58025038e1d64152863b0ec6004c25886ab1142531c56b403d80020234219815f01da007c0f68101007600f445084b10b02010a01ec0010079010e00f9243008500f6591803d1505010e0008157132a1b8459490aa8077089c000803b047201cc0254017844e0004219828702be0ba400f81010742010c5918a83043217ac1c78b1b0276253401d8ad7069608e400b404380020e840808893007f236c3dc8001007e040201cc227000207b40808ae30086007457b88930c0a236c46e925d0f7600e441d801b15820e8417d879f15560e3c2df92948073000408086e70c0a057c0bb80390695010e0008ae302022bdc44988db0f720004571804302010116048804a8087073c01fc38f1a8500f610c8b1a80731d4c01ac2b90aba15e2019c337028100c60c782ca805b0024016402f847201f2015c01f0509009600f80ea803b) (ReplayFast.packedGroup 4 0x1c74008926d118e233492787b90ed200b430291372b262e1a008c03500460332007c009006a009c5cd4009806a007c007800900220234143843b2b2607b400980cd071e0cdc26c8015005e408a00ac035003e003c0048011011a0a1c2be804d087600f401493c310b61a0c94c401184f600d4004801f001e564c143803b011a033400886f9008600ac023804f0176138cb588b608023040c00880350876007c066838f002a49140288021006200bc7904011806a0054004801f0022012c17480cd2b26009401a8b5f169e2d5cb718b4c809700d400f800f001210741a9829b13f9005601a827b003e003c066823d09ca13a400a81412786026a00ac03504f6007c00784e904de0024272801509b201d47638293050e162c025405188761aaca63803c802b08e400a404f8b1607dc026c22701d1012e113830e800b084c00240018002038a023c001177101160008ada80870004b6d403f800203ba01ec001044e589a01cc001014500de08a8004806b0764002403182360012017c1190009009e0ef8004804b0c4c00240238636001200dc07700090066113806900d6074200bc02300090036113800c800f00bc0034005800a002a00ac0010089003637b81c703a100161138015000a110c0f680b9044e000408080170dce1dcc0068015000a))) (q (ReplayFast.packedGroup 2 0x1c002804500021b8c3294011801200d400380190022005c0b2803900820114000853912d1004601a80170199001e00481ed000e1e7c00e400fa02200dc7d44007806a0024066808d03da003c3cf82b704ae012401f800d000e4f0c036801a801f002401a801b001e00440138ba28023002401a80cd071e) (q (ReplayFast.packedGroup 1 0xcdc22d8000800b005c01a8009000a00fc3a4800d001e47b415c801a801f00d400280cd071e00340f682b70022022c01984e5001d00160048035019a) (ReplayFast.packedGroup 0 0xb001200d400380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40112 : (runProg 6 (evenMask 217) (s40112,get4 s40112 0) p40112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h44 h60 h63 h64 h78 h79 h80 h88 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R Z6994 u44 44),(R u1 Z3 1)⟩,⟨Z905,Z4526,Z7792,Z905⟩,⟨(R u93 Z1497 93),Z5346,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),(R Z5794 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z156,Z3738,(R Z7214 u64 64),Z156⟩,⟨Z1030,Z4742,Z1030,Z1030⟩,⟨(R Z1759 u100 100),(R Z5454 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2604 113),Z6220,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4022,Z7512,(R u79 Z334 79)⟩,⟨(R u24 Z1208 24),Z4857,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2000 u40 40),(R Z5551 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u24 Z2844 24),Z6668,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u79 Z551 79),Z4322,(R Z7632 u64 64),(R u79 Z551 79)⟩,⟨Z1385,Z4986,Z1385,Z1385⟩,⟨Z2222,Z5661,Z2222,Z2222⟩,⟨(R (R Z3182 u61 61) u64 64),Z6829,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7025,(R u65 Z31 65)⟩,⟨Z936,(R Z4564 u100 100),(R Z7830 u44 44),Z936⟩,⟨(R u93 Z1531 93),(R Z5369 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R Z5853 u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z184,Z3799,Z7263,Z184⟩,⟨(R u93 Z1082 93),(R Z4795 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1815 u100 100),Z5475,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,(R Z6376 u44 44),Z2651,Z2651⟩⟩,⟨⟨(R u104 Z386 104),Z4070,(R Z7548 u44 44),(R u104 Z386 104)⟩,⟨(R u24 Z1224 24),(R (R Z4879 u103 103) u120 120),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u109 Z2116 109),Z5575,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2961 60),Z6725,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z579,(R Z4391 u103 103),Z7718,Z579⟩,⟨Z1413,(R Z5008 u120 120),Z1413,Z1413⟩,⟨Z2269,(R Z5694 u120 120),Z2269,Z2269⟩,⟨(R (R Z3313 u124 124) u127 127),Z6852,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R Z7088 u44 44),(R u65 Z64 65)⟩,⟨Z985,(R Z4631 u103 103),(R Z7852 u64 64),Z985⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5404 u120 120),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2521 113),Z6016,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3864,(R Z7289 u64 64),Z247⟩,⟨Z1140,Z4815,Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z5504 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,Z6500,Z2743,Z2743⟩⟩,⟨⟨(R u14 Z478 14),Z4102,(R Z7566 u64 64),(R u14 Z478 14)⟩,⟨Z1327,Z4943,Z1327,Z1327⟩,⟨Z2170,(R Z5604 u120 120),Z2170,Z2170⟩,⟨Z2997,Z6755,Z2997,Z2997⟩⟩,⟨⟨(R Z617 u80 80),Z4434,(R Z7740 u64 64),(R Z617 u80 80)⟩,⟨(R u60 Z1431 60),(R (R Z5032 u103 103) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2313 109),(R Z5721 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,Z6876,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3683,(R Z7154 u44 44),(R u1 Z101 1)⟩,⟨(R u24 Z1002 24),(R Z4680 u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5431,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6120,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3886,(R Z7378 u44 44),(R Z294 u78 78)⟩,⟨Z1174,Z4836,Z1174,Z1174⟩,⟨(R u104 Z1961 104),Z5530,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2786 u120 120),(R Z6576 u44 44),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z522,Z4270,(R Z7614 u44 44),Z522⟩,⟨Z1354,Z4966,Z1354,Z1354⟩,⟨Z2187,Z5632,Z2187,Z2187⟩,⟨(R u60 Z3054 60),(R Z6799 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4490,(R Z7767 u64 64),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1463 u124 124),Z5321,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2334 45),(R Z5748 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,Z6948,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,Z7004,(R u65 Z19 65)⟩,⟨Z920,Z4532,(R Z7818 u44 44),Z920⟩,⟨(R u29 Z1502 29),Z5352,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5809,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z161,Z3758,Z7222,Z161⟩,⟨(R Z1037 u88 88),Z4746,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z6244,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z4031,(R Z7521 u64 64),Z353⟩,⟨(R u24 Z1212 24),(R Z4862 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 Z2071 104),(R Z5555 u120 120),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u49 Z2895 49),Z6684,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4338 u103 103),(R Z7696 u64 64),(R u79 Z557 79)⟩,⟨Z1394,(R Z4992 u100 100),Z1394,Z1394⟩,⟨Z2229,(R (R Z5668 u100 100) u120 120),Z2229,Z2229⟩,⟨Z3205,Z6837,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7029,(R u1 Z36 1)⟩,⟨Z958,(R (R Z4576 u100 100) u120 120),(R Z7836 u64 64),Z958⟩,⟨Z1553,(R Z5377 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z5956,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3821,(R Z7274 u44 44),(R Z192 u100 100)⟩,⟨(R u24 Z1096 24),Z4801,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1828,(R Z5481 u103 103),Z1828,Z1828⟩,⟨(R (R Z2678 u100 100) u124 124),Z6396,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4079,Z7552,(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),Z4887,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5587,Z2136,Z2136⟩,⟨Z2971,Z6731,Z2971,Z2971⟩⟩,⟨⟨Z595,Z4402,Z7724,Z595⟩,⟨(R u60 Z1417 60),(R Z5015 u100 100),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5703 u120 120),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3317,(R Z6863 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R Z7100 u44 44),(R u65 Z68 65)⟩,⟨(R u24 Z990 24),(R (R Z4636 u103 103) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5413 u120 120),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u49 Z2525 49),Z6036,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3874,Z7322,Z263⟩,⟨(R Z1144 u88 88),Z4820,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1945 u40 40),(R Z5513 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2750,Z6520,Z2750,Z2750⟩⟩,⟨⟨Z495,(R Z4107 u120 120),Z7586,Z495⟩,⟨Z1332,(R Z4948 u120 120),Z1332,Z1332⟩,⟨Z2174,(R Z5610 u100 100),Z2174,Z2174⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6760,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4450,(R Z7751 u44 44),(R u16 (R u14 Z686 14) 16)⟩,⟨Z1440,Z5042,Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R Z5727 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3355,(R Z6880 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7163,(R u65 Z115 65)⟩,⟨(R u24 Z1006 24),(R Z4696 u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6144 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3990,(R Z7387 u64 64),(R Z298 u78 78)⟩,⟨(R Z1195 u88 88),Z4842,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1966 104),Z5535,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2796 63),Z6592,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z536,(R Z4282 u103 103),Z7618,Z536⟩,⟨Z1358,Z4970,Z1358,Z1358⟩,⟨Z2204,Z5638,Z2204,Z2204⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6803,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4495,(R Z7778 u44 44),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1473 29),Z5327,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3456,Z6954,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R Z7016 u44 44),(R u65 Z23 65)⟩,⟨Z926,(R Z4538 u120 120),(R (R Z7822 u44 44) u64 64),Z926⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5358,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u104 Z2466 104),(R Z5823 u103 103),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z166,Z3763,Z7243,Z166⟩,⟨(R Z1041 u88 88),Z4786,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1772,(R Z5464 u100 100),Z1772,Z1772⟩,⟨Z2626,Z6272,Z2626,Z2626⟩⟩,⟨⟨(R u24 Z359 24),(R Z4036 u120 120),(R Z7530 u64 64),(R u24 Z359 24)⟩,⟨(R u24 Z1216 24),Z4869,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z5561 u103 103),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R u113 Z2939 113),(R Z6700 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4354 u120 120),Z7703,(R u16 Z566 16)⟩,⟨Z1404,Z4997,Z1404,Z1404⟩,⟨Z2233,(R Z5680 u103 103),Z2233,Z2233⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6842,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R Z7033 u64 64),(R u1 Z40 1)⟩,⟨Z967,Z4595,(R Z7842 u64 64),Z967⟩,⟨(R u29 Z1564 29),(R Z5386 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z5976,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3830,Z7279,(R Z218 u13 13)⟩,⟨(R u24 Z1107 24),(R Z4805 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1871,(R Z5486 u103 103),Z1871,Z1871⟩,⟨(R Z2705 u61 61),Z6416,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z446 65),Z4087,(R Z7556 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),(R Z4894 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u44 44),Z5592,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2989,(R Z6741 u44 44),Z2989,Z2989⟩⟩,⟨⟨Z605,(R Z4407 u120 120),(R Z7729 u64 64),Z605⟩,⟨Z1421,(R Z5021 u103 103),Z1421,Z1421⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5711 u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3321,(R Z6867 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3671,(R Z7127 u64 64),Z87⟩,⟨(R u24 Z994 24),Z4655,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5421 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6064,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3878,Z7351,Z270⟩,⟨Z1148,Z4826,Z1148,Z1148⟩,⟨Z1949,Z5521,Z1949,Z1949⟩,⟨Z2777,Z6536,Z2777,Z2777⟩⟩,⟨⟨Z505,Z4116,Z7593,Z505⟩,⟨Z1342,Z4955,Z1342,Z1342⟩,⟨Z2178,Z5618,Z2178,Z2178⟩,⟨(R u63 Z3016 63),Z6770,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4456 u120 120),Z7755,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1445,Z5049,Z1445,Z1445⟩,⟨(R u109 Z2323 109),Z5733,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3366,(R Z6894 u44 44),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7177,(R u65 Z125 65)⟩,⟨Z1013,(R Z4716 u120 120),Z1013,Z1013⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R Z6168 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z319,Z4003,Z7490,Z319⟩,⟨(R Z1199 u88 88),Z4847,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z5540,Z1975,Z1975⟩,⟨Z2810,(R Z6636 u44 44),Z2810,Z2810⟩⟩,⟨⟨Z542,Z4296,Z7623,Z542⟩,⟨Z1369,(R Z4975 u120 120),Z1369,Z1369⟩,⟨(R Z2211 u44 44),(R Z5648 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6809,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4506,Z7782,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1485 93),Z5334,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z5774 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3472,Z6968,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7020 u44 44),(R u65 Z27 65)⟩,⟨Z931,Z4548,(R (R Z7826 u44 44) u64 64),Z931⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5365 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u104 Z2475 104),(R Z5839 u120 120),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z175,Z3774,(R Z7250 u44 44),Z175⟩,⟨(R u29 Z1057 29),(R Z4791 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1811,(R (R Z5469 u100 100) u120 120),Z1811,Z1811⟩,⟨(R u60 Z2645 60),(R Z6292 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4058,Z7536,(R u24 (R u16 Z367 16) 24)⟩,⟨(R u24 Z1220 24),Z4874,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u45 Z2089 45),(R Z5568 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2950 60),Z6718,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4370,(R Z7714 u44 44),(R u16 Z571 16)⟩,⟨Z1409,(R Z5004 u103 103),Z1409,Z1409⟩,⟨Z2238,(R Z5685 u103 103),Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6847 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7061 u44 44),(R u1 Z44 1)⟩,⟨Z979,Z4615,(R Z7847 u64 64),Z979⟩,⟨(R u93 Z1581 93),(R (R Z5393 u103 103) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z5996,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,Z7285,(R u65 Z232 65)⟩,⟨Z1127,(R Z4809 u120 120),Z1127,Z1127⟩,⟨(R u45 Z1886 45),(R Z5495 u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2719 113),Z6440,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z4095,(R Z7560 u64 64),Z459⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨(R Z2162 u44 44),(R Z5600 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2993 u124 124),Z6748,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4422,(R Z7734 u44 44),(R Z612 u80 80)⟩,⟨Z1425,(R Z5025 u120 120),Z1425,Z1425⟩,⟨(R u45 Z2302 45),(R Z5717 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,Z6872,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,Z7140,(R u1 Z91 1)⟩,⟨Z998,Z4667,Z998,Z998⟩,⟨(R (R Z1657 u80 80) u88 88),Z5425,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6088,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,Z3882,(R Z7363 u44 44),Z285⟩,⟨(R u24 Z1155 24),Z4831,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u104 Z1954 104),Z5525,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2782 u120 120),Z6556,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z509,Z4260,Z7601,Z509⟩,⟨Z1349,Z4960,Z1349,Z1349⟩,⟨Z2183,(R Z5626 u103 103),Z2183,Z2183⟩,⟨(R (R Z3048 u124 124) u127 127),Z6793,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4472,Z7761,(R u16 (R u14 Z788 14) 16)⟩,⟨Z1453,Z5316,Z1453,Z1453⟩,⟨(R u45 Z2330 45),(R Z5739 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,(R Z6910 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7202,(R u65 Z129 65)⟩,⟨Z1023,Z4738,Z1023,Z1023⟩,⟨Z1736,Z5448,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6196,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4010 u100 100),Z7497,(R u79 Z328 79)⟩,⟨(R u24 Z1204 24),Z4852,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1995,(R Z5545 u100 100),Z1995,Z1995⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6652 u44 44) u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z546,Z4308,Z7628,Z546⟩,⟨Z1380,(R Z4981 u100 100),Z1380,Z1380⟩,⟨Z2215,Z5656,Z2215,Z2215⟩,⟨Z3158,Z6814,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,Z7787,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1490 93),Z5341,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R (R Z5784 u100 100) u120 120),Z2382,Z2382⟩,⟨Z3493,Z6986,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z6996,(R u1 Z8 1)⟩,⟨Z906,Z4527,(R Z7793 u64 64),Z906⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5347,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5798 u120 120),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z158,Z3739,Z7216,Z158⟩,⟨Z1031,(R Z4743 u103 103),Z1031,Z1031⟩,⟨(R Z1760 u100 100),Z5455,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2605 113),Z6224,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4023,Z7516,(R u79 Z340 79)⟩,⟨(R u24 Z1209 24),(R Z4859 u100 100),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2001 u40 40),Z5552,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u24 Z2847 24),(R Z6672 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z554,Z4326,(R Z7690 u44 44),Z554⟩,⟨Z1388,(R Z4987 u120 120),Z1388,Z1388⟩,⟨Z2223,(R Z5665 u100 100),Z2223,Z2223⟩,⟨(R Z3183 u61 61),(R Z6832 u44 44),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7026 u64 64),(R u65 Z32 65)⟩,⟨Z941,(R Z4568 u100 100),(R (R Z7831 u44 44) u64 64),Z941⟩,⟨(R u93 Z1533 93),(R Z5373 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z5855,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3803,(R Z7264 u64 64),(R Z189 u100 100)⟩,⟨(R u93 Z1083 93),Z4797,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5476,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6380,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u104 Z392 104),Z4074,(R Z7549 u44 44),(R u104 Z392 104)⟩,⟨(R u24 Z1226 24),(R Z4881 u103 103),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u109 Z2121 109),(R Z5577 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2962 60),Z6726,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4392 u103 103),Z7719,(R u16 Z582 16)⟩,⟨Z1414,Z5010,Z1414,Z1414⟩,⟨Z2272,Z5696,Z2272,Z2272⟩,⟨(R (R Z3314 u120 120) u127 127),Z6853,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7093,(R u65 Z65 65)⟩,⟨Z986,(R Z4632 u103 103),Z986,Z986⟩,⟨Z1606,Z5406,Z1606,Z1606⟩,⟨Z2522,Z6020,Z2522,Z2522⟩⟩,⟨⟨(R u14 Z256 14),Z3866,Z7290,(R u14 Z256 14)⟩,⟨Z1141,(R Z4816 u100 100),Z1141,Z1141⟩,⟨Z1924,Z5510,Z1924,Z1924⟩,⟨Z2746,(R Z6508 u44 44),Z2746,Z2746⟩⟩,⟨⟨Z483,Z4103,(R Z7581 u44 44),Z483⟩,⟨Z1328,(R Z4944 u103 103),Z1328,Z1328⟩,⟨Z2171,Z5606,Z2171,Z2171⟩,⟨(R Z2998 u124 124),(R Z6757 u44 44),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4438 u103 103),(R Z7748 u44 44),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u60 Z1432 60),(R Z5034 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2314 109),Z5723,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R Z6877 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R Z7156 u44 44),(R u1 Z102 1)⟩,⟨Z1003,Z4687,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6128,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3974,(R Z7379 u44 44),(R Z295 u78 78)⟩,⟨Z1186,Z4838,Z1186,Z1186⟩,⟨(R u104 Z1962 104),(R Z5532 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2787,Z6580,Z2787,Z2787⟩⟩,⟨⟨Z528,(R Z4274 u100 100),(R Z7615 u44 44),Z528⟩,⟨Z1355,Z4967,Z1355,Z1355⟩,⟨Z2188,Z5633,Z2188,Z2188⟩,⟨(R u60 Z3056 60),Z6800,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4491,(R Z7768 u64 64),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1464 u124 124),Z5322,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z5757 u100 100) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3452,Z6949,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3508,Z7006,(R u65 Z20 65)⟩,⟨Z921,Z4534,(R Z7819 u44 44),Z921⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5353 u100 100),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5812 u120 120),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z162,Z3759,Z7225,Z162⟩,⟨(R Z1038 u88 88),(R Z4747 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z6252,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z4032,Z7522,Z354⟩,⟨(R u24 Z1213 24),(R Z4863 u100 100),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z5557,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R u113 Z2921 113),(R Z6688 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,Z4343,(R Z7698 u44 44),Z558⟩,⟨Z1395,Z4993,Z1395,Z1395⟩,⟨Z2230,(R Z5670 u100 100),Z2230,Z2230⟩,⟨Z3207,(R Z6838 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R Z7030 u64 64),(R u1 Z37 1)⟩,⟨Z959,(R Z4583 u100 100),Z7838,Z959⟩,⟨(R u29 Z1554 29),(R (R Z5378 u100 100) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z5960,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3823,(R Z7275 u44 44),(R Z193 u100 100)⟩,⟨(R u24 Z1098 24),Z4802,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1834,(R Z5482 u103 103),Z1834,Z1834⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6400 u64 64),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,Z7553,(R u65 Z434 65)⟩,⟨(R u29 Z1267 29),Z4889,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2145,(R Z5588 u100 100),Z2145,Z2145⟩,⟨Z2978,Z6734,Z2978,Z2978⟩⟩,⟨⟨Z599,Z4403,Z7725,Z599⟩,⟨Z1418,(R Z5016 u100 100),Z1418,Z1418⟩,⟨(R Z2291 u124 124),(R Z5708 u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3318,(R Z6864 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,Z7102,(R u65 Z69 65)⟩,⟨Z991,(R Z4642 u103 103),Z991,Z991⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5418,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2526 49),Z6040,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3875,Z7323,(R u14 Z264 14)⟩,⟨(R Z1145 u88 88),Z4821,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1946 u40 40),Z5515,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2754,Z6524,Z2754,Z2754⟩⟩,⟨⟨Z499,(R Z4108 u120 120),(R Z7587 u64 64),Z499⟩,⟨Z1333,Z4952,Z1333,Z1333⟩,⟨Z2175,(R Z5612 u100 100),Z2175,Z2175⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6763 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4451,(R Z7752 u44 44),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1441,(R Z5043 u120 120),Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R (R Z5728 u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,Z6881,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7165,(R u65 Z116 65)⟩,⟨(R u24 Z1007 24),Z4702,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6148,Z2575,Z2575⟩⟩,⟨⟨(R Z299 u78 78),Z3994,Z7389,(R Z299 u78 78)⟩,⟨(R Z1196 u88 88),Z4843,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,Z5536,Z1967,Z1967⟩,⟨Z2797,Z6596,Z2797,Z2797⟩⟩,⟨⟨(R Z538 u15 15),Z4286,Z7619,(R Z538 u15 15)⟩,⟨Z1359,(R Z4971 u103 103),Z1359,Z1359⟩,⟨Z2207,(R Z5639 u120 120),Z2207,Z2207⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6805 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4496,(R Z7779 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),Z5328,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5769 u100 100),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3458,Z6956,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R Z7017 u44 44),(R u65 Z24 65)⟩,⟨Z927,(R Z4539 u120 120),(R Z7823 u44 44),Z927⟩,⟨(R u29 Z1507 29),(R Z5359 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2469 104),(R (R Z5824 u103 103) u120 120),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z167,Z3765,Z7244,Z167⟩,⟨Z1042,Z4787,Z1042,Z1042⟩,⟨Z1788,(R (R Z5465 u100 100) u103 103),Z1788,Z1788⟩,⟨Z2628,Z6280,Z2628,Z2628⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4041,(R Z7532 u44 44),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1217 24),Z4870,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R Z5562 u103 103) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨Z2946,Z6704,Z2946,Z2946⟩⟩,⟨⟨Z567,(R Z4356 u120 120),(R Z7704 u64 64),Z567⟩,⟨Z1406,(R Z4998 u120 120),Z1406,Z1406⟩,⟨Z2235,(R Z5681 u103 103),Z2235,Z2235⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6843,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7035 u64 64),(R u1 Z41 1)⟩,⟨Z968,Z4603,Z7844,Z968⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5388,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2513 113),Z5980,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7281,(R u65 Z221 65)⟩,⟨(R u24 Z1108 24),Z4806,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1873 45),(R Z5490 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),(R Z6424 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4091 u103 103),Z7557,(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),Z4896,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2158 u44 44),Z5593,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2990,Z6743,Z2990,Z2990⟩⟩,⟨⟨Z606,(R Z4408 u120 120),Z7730,Z606⟩,⟨(R u60 Z1422 60),Z5022,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2297 45),(R Z5712 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R (R Z6868 u44 44) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R Z7130 u44 44),Z88⟩,⟨(R u24 Z995 24),Z4656,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1654 u88 88),Z5422,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2531 49),Z6068,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3879,(R Z7355 u44 44),Z276⟩,⟨(R u24 Z1149 24),Z4827,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1950 u40 40),(R Z5522 u100 100),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2778,(R Z6544 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R Z506 u78 78),Z4254,(R Z7596 u64 64),(R Z506 u78 78)⟩,⟨Z1344,(R Z4956 u100 100),Z1344,Z1344⟩,⟨Z2179,Z5620,Z2179,Z2179⟩,⟨(R u63 Z3018 63),(R Z6772 u44 44),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4462,Z7757,(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1447,(R Z5052 u120 120),Z1447,Z1447⟩,⟨(R u109 Z2325 109),(R Z5734 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R Z7181 u44 44),(R u65 Z126 65)⟩,⟨Z1017,Z4735,Z1017,Z1017⟩,⟨Z1725,(R Z5444 u100 100),Z1725,Z1725⟩,⟨(R u49 Z2587 49),Z6172,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z321 u15 15),Z4005,(R Z7494 u44 44),(R Z321 u15 15)⟩,⟨Z1200,(R Z4849 u100 100),Z1200,Z1200⟩,⟨Z1989,(R Z5542 u100 100),Z1989,Z1989⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6640 u44 44),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4298 u120 120),Z7624,(R u79 Z543 79)⟩,⟨Z1370,Z4977,Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R Z5653 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6811 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4514 u100 100),Z7783,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),Z5335,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R (R Z5775 u100 100) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z6969,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,(R (R Z7021 u44 44) u64 64),(R u65 Z28 65)⟩,⟨Z932,(R Z4556 u100 100),(R Z7827 u44 44),Z932⟩,⟨(R u93 Z1527 93),Z5366,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2478 104),(R Z5843 u120 120),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z178,Z3793,Z7255,Z178⟩,⟨(R u93 Z1070 93),Z4792,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5471 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u60 Z2646 60),Z6352,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z4062,(R Z7538 u64 64),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u24 Z1221 24),(R Z4876 u103 103),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u45 Z2090 45),Z5570,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2956,Z6720,Z2956,Z2956⟩⟩,⟨⟨Z573,Z4378,(R Z7715 u44 44),Z573⟩,⟨Z1410,Z5005,Z1410,Z1410⟩,⟨Z2239,Z5687,Z2239,Z2239⟩,⟨Z3306,(R Z6849 u44 44),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7063,(R u1 Z45 1)⟩,⟨Z980,(R Z4623 u103 103),(R Z7848 u64 64),Z980⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5395 u103 103),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2517 113),(R Z6004 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7286 u64 64),(R u65 Z233 65)⟩,⟨Z1128,Z4811,Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5497,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),Z6444,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z471 14),Z4098,Z7562,(R u14 Z471 14)⟩,⟨Z1315,Z4940,Z1315,Z1315⟩,⟨Z2164,Z5601,Z2164,Z2164⟩,⟨(R Z2994 u124 124),Z6750,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4426,Z7736,(R Z613 u80 80)⟩,⟨(R u60 Z1426 60),Z5027,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),Z5718,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R Z6873 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3679,(R Z7144 u64 64),(R u1 Z92 1)⟩,⟨Z999,Z4675,Z999,Z999⟩,⟨(R (R Z1658 u80 80) u88 88),Z5426,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6092,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z286,Z3883,Z7365,Z286⟩,⟨(R u24 Z1158 24),Z4832,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1956,Z5526,Z1956,Z1956⟩,⟨(R Z2783 u120 120),Z6560,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4262,(R Z7604 u64 64),(R Z510 u78 78)⟩,⟨Z1350,Z4961,Z1350,Z1350⟩,⟨Z2184,(R Z5627 u103 103),Z2184,Z2184⟩,⟨(R Z3049 u124 124),Z6795,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4476 u100 100),(R Z7762 u64 64),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1456,(R Z5317 u100 100),Z1456,Z1456⟩,⟨(R u45 Z2331 45),Z5741,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,Z6912,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7209,(R u65 Z130 65)⟩,⟨Z1024,Z4739,Z1024,Z1024⟩,⟨Z1737,Z5449,Z1737,Z1737⟩,⟨(R u49 Z2591 49),Z6200,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,(R Z4012 u100 100),Z7498,Z329⟩,⟨(R u24 Z1205 24),Z4853,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1996,(R Z5546 u100 100),Z1996,Z1996⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6656,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z547,Z4314,(R Z7629 u64 64),Z547⟩,⟨Z1382,Z4982,Z1382,Z1382⟩,⟨Z2217,Z5657,Z2217,Z2217⟩,⟨(R (R Z3179 u61 61) u64 64),Z6815,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z883,(R Z4522 u103 103),Z7788,Z883⟩,⟨(R u93 Z1492 93),(R Z5342 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R Z5789 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,Z6987,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3503,Z6997,(R u1 Z12 1)⟩,⟨Z907,Z4528,(R Z7795 u64 64),Z907⟩,⟨Z1500,(R Z5348 u120 120),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5803 u120 120),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨Z159,Z3741,(R Z7220 u44 44),Z159⟩,⟨Z1035,Z4744,Z1035,Z1035⟩,⟨(R Z1761 u100 100),(R Z5456 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2612 113),Z6228,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4027,Z7517,(R u79 Z343 79)⟩,⟨(R u24 Z1210 24),(R (R Z4860 u100 100) u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2002 u40 40),Z5553,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u24 Z2853 24),Z6676,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4330 u100 100),Z7693,(R u79 Z555 79)⟩,⟨Z1389,Z4989,Z1389,Z1389⟩,⟨Z2224,(R Z5666 u100 100),Z2224,Z2224⟩,⟨Z3195,Z6833,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7027,(R u65 Z34 65)⟩,⟨Z954,(R Z4572 u100 100),(R (R Z7832 u44 44) u64 64),Z954⟩,⟨(R u93 Z1535 93),(R (R Z5374 u100 100) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z5858 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3816,(R Z7272 u44 44),(R Z190 u100 100)⟩,⟨Z1091,Z4799,Z1091,Z1091⟩,⟨Z1821,(R Z5477 u120 120),Z1821,Z1821⟩,⟨(R (R Z2676 u120 120) u124 124),Z6384,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4075,(R Z7550 u44 44),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1227 24),Z4884,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u109 Z2122 109),Z5579,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z6729,Z2965,Z2965⟩⟩,⟨⟨Z593,Z4395,(R Z7722 u64 64),Z593⟩,⟨Z1415,(R (R Z5013 u100 100) u103 103),Z1415,Z1415⟩,⟨Z2275,(R Z5698 u120 120),Z2275,Z2275⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6854,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R Z7094 u64 64),(R u65 Z66 65)⟩,⟨Z988,(R (R Z4634 u103 103) u120 120),Z988,Z988⟩,⟨(R u16 Z1612 16),(R Z5408 u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2523 49),Z6024,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3868,(R Z7291 u64 64),(R u14 Z261 14)⟩,⟨(R Z1142 u88 88),(R Z4818 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1934,(R Z5511 u100 100),Z1934,Z1934⟩,⟨Z2748,Z6512,Z2748,Z2748⟩⟩,⟨⟨Z488,Z4104,Z7582,Z488⟩,⟨Z1329,Z4946,Z1329,Z1329⟩,⟨Z2172,(R Z5608 u100 100),Z2172,Z2172⟩,⟨Z2999,Z6758,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4442,(R Z7749 u44 44),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u60 Z1433 60),Z5037,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2315 109),(R Z5725 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z6878,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,Z7158,(R u1 Z103 1)⟩,⟨Z1004,(R Z4694 u120 120),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6132,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z296,Z3975,(R Z7381 u44 44),Z296⟩,⟨Z1190,(R Z4839 u100 100),Z1190,Z1190⟩,⟨(R u104 Z1963 104),Z5533,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2792 63),Z6584,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z533 u15 15),(R Z4276 u100 100),(R Z7616 u44 44),(R Z533 u15 15)⟩,⟨Z1356,Z4968,Z1356,Z1356⟩,⟨Z2189,(R Z5634 u120 120),Z2189,Z2189⟩,⟨(R u60 Z3061 60),Z6801,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z794 16),Z4492,(R Z7776 u44 44),(R u16 Z794 16)⟩,⟨(R Z1465 u124 124),(R Z5323 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5759 u100 100),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3454,Z6950,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z7007,(R u65 Z21 65)⟩,⟨Z923,Z4535,(R Z7820 u44 44),Z923⟩,⟨(R u29 Z1504 29),(R Z5355 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z5817 u103 103),Z2435,Z2435⟩⟩,⟨⟨Z164,Z3760,Z7238,Z164⟩,⟨Z1039,Z4784,Z1039,Z1039⟩,⟨Z1770,(R Z5460 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2616 113),Z6256,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4034 u120 120),(R Z7524 u44 44),(R u24 Z356 24)⟩,⟨(R u24 Z1214 24),(R (R Z4864 u100 100) u120 120),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z5559 u103 103),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R u113 Z2927 113),Z6692,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z562,Z4350,Z7700,Z562⟩,⟨Z1396,(R Z4994 u103 103),Z1396,Z1396⟩,⟨Z2231,Z5673,Z2231,Z2231⟩,⟨Z3208,Z6839,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7031,(R u1 Z38 1)⟩,⟨Z960,(R Z4584 u100 100),(R Z7839 u64 64),Z960⟩,⟨(R u29 Z1555 29),(R Z5380 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z5964,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R (R Z7277 u44 44) u64 64),(R u1 Z195 1)⟩,⟨Z1102,(R Z4803 u100 100),Z1102,Z1102⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5483 u103 103),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6408,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4083 u100 100),Z7554,(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),(R Z4890 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2154,Z5589,Z2154,Z2154⟩,⟨Z2979,Z6735,Z2979,Z2979⟩⟩,⟨⟨Z600,Z4404,(R Z7726 u64 64),Z600⟩,⟨Z1419,(R (R Z5017 u100 100) u120 120),Z1419,Z1419⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5709 u100 100) u103 103),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3319,(R Z6865 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R Z7106 u64 64),(R u65 Z70 65)⟩,⟨Z992,(R Z4643 u103 103),Z992,Z992⟩,⟨Z1639,Z5419,Z1639,Z1639⟩,⟨(R u49 Z2528 49),Z6052,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3876,Z7327,(R u14 Z265 14)⟩,⟨Z1146,(R Z4822 u120 120),Z1146,Z1146⟩,⟨(R Z1947 u40 40),Z5516,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2757,Z6528,Z2757,Z2757⟩⟩,⟨⟨Z500,Z4114,(R Z7590 u44 44),Z500⟩,⟨Z1335,Z4953,Z1335,Z1335⟩,⟨Z2176,(R (R Z5613 u100 100) u120 120),Z2176,Z2176⟩,⟨(R u60 Z3009 60),Z6766,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u79 Z768 79),Z4452,(R (R Z7753 u44 44) u64 64),(R u79 Z768 79)⟩,⟨Z1442,Z5045,Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R Z5730 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R Z6882 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R Z7166 u64 64),(R u65 Z117 65)⟩,⟨(R u24 Z1008 24),Z4704,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6156,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,Z3998,Z7390,Z300⟩,⟨(R Z1197 u88 88),Z4844,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨(R u63 Z2801 63),(R Z6600 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4290,Z7621,(R u79 Z539 79)⟩,⟨Z1360,Z4973,Z1360,Z1360⟩,⟨Z2209,(R Z5643 u120 120),Z2209,Z2209⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6807,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4498 u120 120),(R Z7780 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5329,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2356 109),(R (R Z5770 u100 100) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3469,(R Z6958 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7018 u44 44),(R u65 Z25 65)⟩,⟨Z929,(R Z4540 u120 120),(R Z7824 u44 44),Z929⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5363 u100 100),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u104 Z2472 104),(R (R Z5828 u103 103) u120 120),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z172,Z3767,Z7245,Z172⟩,⟨(R u29 Z1044 29),Z4788,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z5467 u100 100),Z1789,Z1789⟩,⟨(R u60 Z2633 60),Z6284,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u16 Z364 16),Z4042,Z7534,(R u16 Z364 16)⟩,⟨(R u24 Z1218 24),Z4871,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2083,(R Z5564 u103 103),Z2083,Z2083⟩,⟨(R u60 Z2947 60),(R Z6708 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z568,Z4362,(R Z7712 u44 44),Z568⟩,⟨Z1407,(R Z5002 u100 100),Z1407,Z1407⟩,⟨Z2236,(R Z5682 u103 103),Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6844,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7055,(R u1 Z42 1)⟩,⟨Z971,Z4604,(R Z7845 u64 64),Z971⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5390 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2514 113),Z5988,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R Z7282 u64 64),(R u65 Z226 65)⟩,⟨(R u24 Z1111 24),Z4807,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1879 45),Z5492,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4092 u103 103),Z7558,(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),(R Z4899 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2159 u44 44),(R Z5594 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2991,Z6745,Z2991,Z2991⟩⟩,⟨⟨Z607,Z4414,(R Z7731 u64 64),Z607⟩,⟨(R u60 Z1423 60),Z5023,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),(R (R Z5713 u100 100) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,Z6869,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,Z7132,(R u1 Z89 1)⟩,⟨(R u24 Z996 24),(R Z4659 u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1655 u80 80),(R Z5423 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6076 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3880,Z7357,Z277⟩,⟨(R u24 Z1153 24),(R Z4828 u100 100),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u104 Z1951 104),Z5523,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2780,Z6548,Z2780,Z2780⟩⟩,⟨⟨(R Z507 u78 78),Z4256,(R Z7598 u44 44),(R Z507 u78 78)⟩,⟨Z1347,Z4957,Z1347,Z1347⟩,⟨Z2180,(R Z5621 u120 120),Z2180,Z2180⟩,⟨(R (R Z3046 u124 124) u127 127),Z6774,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4470,(R Z7758 u64 64),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1450,Z5313,Z1450,Z1450⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5736,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3375,(R Z6900 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7183,(R u65 Z127 65)⟩,⟨Z1018,Z4736,Z1018,Z1018⟩,⟨Z1734,(R Z5446 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z6184,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z323,Z4006,Z7495,Z323⟩,⟨(R u24 Z1202 24),Z4850,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1990,(R (R Z5543 u100 100) u103 103),Z1990,Z1990⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6644 u44 44),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4300 u120 120),Z7625,(R u79 Z544 79)⟩,⟨Z1374,Z4979,Z1374,Z1374⟩,⟨(R Z2213 u44 44),Z5654,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6812,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4516 u100 100),Z7785,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1488 93),(R Z5336 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2361 109),(R (R Z5779 u100 100) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3489,(R Z6970 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,Z7022,(R u65 Z29 65)⟩,⟨Z933,(R (R Z4560 u100 100) u103 103),(R Z7828 u44 44),Z933⟩,⟨(R u93 Z1528 93),Z5367,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),Z5845,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z179,Z3794,(R Z7258 u44 44),Z179⟩,⟨(R u93 Z1076 93),Z4793,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5473 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2647,Z6364,Z2647,Z2647⟩⟩,⟨⟨Z380,Z4064,(R Z7546 u44 44),Z380⟩,⟨(R u24 Z1222 24),(R Z4877 u103 103),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u109 Z2110 109),Z5572,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2958 60),Z6722,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4379,(R Z7716 u44 44),(R u16 Z576 16)⟩,⟨Z1411,Z5006,Z1411,Z1411⟩,⟨Z2240,(R Z5689 u120 120),Z2240,Z2240⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6850,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7082,(R u65 Z62 65)⟩,⟨Z983,(R Z4626 u103 103),Z7849,Z983⟩,⟨(R u93 Z1590 93),(R Z5399 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),Z6008,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,Z7287,(R u65 Z239 65)⟩,⟨Z1131,Z4813,Z1131,Z1131⟩,⟨(R u109 Z1906 109),(R Z5499 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z6448 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z472 14),Z4099,(R Z7563 u64 64),(R u14 Z472 14)⟩,⟨Z1321,Z4941,Z1321,Z1321⟩,⟨Z2165,Z5602,Z2165,Z2165⟩,⟨(R Z2995 u124 124),Z6751,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4430 u100 100),Z7737,(R Z614 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5030 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2306 45),Z5719,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,Z6874,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R Z7152 u44 44),(R u1 Z99 1)⟩,⟨(R u24 Z1000 24),Z4676,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1659,(R Z5427 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2552 113),Z6096,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3884,(R Z7369 u64 64),Z289⟩,⟨Z1161,Z4833,Z1161,Z1161⟩,⟨Z1957,Z5527,Z1957,Z1957⟩,⟨(R Z2784 u120 120),Z6564,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4264,(R Z7612 u44 44),(R Z511 u78 78)⟩,⟨Z1351,(R Z4962 u120 120),Z1351,Z1351⟩,⟨Z2185,(R (R Z5628 u103 103) u120 120),Z2185,Z2185⟩,⟨(R (R Z3050 u124 124) u127 127),Z6796,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4483 u103 103),Z7764,(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1461 u124 124),Z5318,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2332 45),(R Z5743 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3422,Z6914,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7210,Z139⟩,⟨Z1025,Z4740,Z1025,Z1025⟩,⟨Z1755,(R Z5450 u120 120),Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z6208 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4018 u103 103),Z7499,(R u79 Z331 79)⟩,⟨(R u24 Z1206 24),Z4854,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z1998 u40 40),(R (R Z5547 u100 100) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6660,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z548,Z4318,Z7630,Z548⟩,⟨Z1383,(R Z4983 u103 103),Z1383,Z1383⟩,⟨Z2219,Z5658,Z2219,Z2219⟩,⟨(R (R Z3180 u61 61) u64 64),Z6816,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z894,(R Z4523 u103 103),Z7789,Z894⟩,⟨(R u93 Z1493 93),(R Z5344 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),(R Z5790 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3496,Z6990,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7002 u44 44),(R u1 Z18 1)⟩,⟨Z908,Z4531,(R Z7796 u64 64),Z908⟩,⟨(R u29 Z1501 29),Z5350,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z5807 u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z160,Z3756,Z7221,Z160⟩,⟨(R Z1036 u88 88),Z4745,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1762 u100 100),Z5457,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2613 113),(R Z6232 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4030,Z7520,(R Z349 u103 103)⟩,⟨(R u24 Z1211 24),(R Z4861 u100 100),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2003,Z5554,Z2003,Z2003⟩,⟨(R (R Z2861 u40 40) u64 64),Z6680,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4332 u100 100),Z7695,(R u79 Z556 79)⟩,⟨Z1391,Z4991,Z1391,Z1391⟩,⟨Z2225,(R Z5667 u100 100),Z2225,Z2225⟩,⟨Z3198,Z6834,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z7028,Z35⟩,⟨Z957,(R (R Z4574 u100 100) u120 120),Z7835,Z957⟩,⟨(R Z1552 u78 78),(R Z5376 u100 100),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2507 113),(R Z5864 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3818,(R Z7273 u44 44),(R Z191 u100 100)⟩,⟨Z1095,Z4800,Z1095,Z1095⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R (R Z2677 u100 100) u120 120),Z6388,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z406,Z4078,(R (R Z7551 u44 44) u64 64),Z406⟩,⟨Z1254,(R Z4885 u120 120),Z1254,Z1254⟩,⟨Z2133,(R Z5582 u120 120),Z2133,Z2133⟩,⟨Z2966,(R Z6730 u64 64),Z2966,Z2966⟩⟩,⟨⟨Z594,Z4399,Z7723,Z594⟩,⟨Z1416,(R Z5014 u100 100),Z1416,Z1416⟩,⟨Z2281,Z5700,Z2281,Z2281⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6855 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,Z7097,(R u65 Z67 65)⟩,⟨Z989,(R (R Z4635 u103 103) u120 120),Z989,Z989⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5410,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u49 Z2524 49),(R Z6028 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3873,(R Z7292 u64 64),(R u14 Z262 14)⟩,⟨(R Z1143 u88 88),Z4819,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5512,Z1943,Z1943⟩,⟨Z2749,Z6516,Z2749,Z2749⟩⟩,⟨⟨Z489,(R Z4106 u120 120),Z7583,Z489⟩,⟨Z1330,Z4947,Z1330,Z1330⟩,⟨Z2173,(R (R Z5609 u100 100) u103 103),Z2173,Z2173⟩,⟨(R u60 Z3003 60),Z6759,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4444,(R Z7750 u44 44),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1434,(R Z5038 u120 120),Z1434,Z1434⟩,⟨(R u109 Z2316 109),(R Z5726 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z6879,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R Z7162 u64 64),(R u1 Z104 1)⟩,⟨Z1005,(R Z4695 u120 120),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6136,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3986,Z7383,(R Z297 u78 78)⟩,⟨Z1193,(R Z4841 u103 103),Z1193,Z1193⟩,⟨(R u104 Z1964 104),(R Z5534 u103 103),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u63 Z2795 63),Z6588,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z534 u15 15),Z4278,(R (R Z7617 u44 44) u64 64),(R Z534 u15 15)⟩,⟨Z1357,(R Z4969 u100 100),Z1357,Z1357⟩,⟨Z2203,Z5636,Z2203,Z2203⟩,⟨(R u60 Z3067 60),Z6802,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4494,(R Z7777 u44 44),(R u16 Z797 16)⟩,⟨(R u29 Z1469 29),Z5325,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,(R Z6952 u44 44),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R Z7008 u64 64),(R u65 Z22 65)⟩,⟨Z924,Z4536,(R Z7821 u44 44),Z924⟩,⟨(R u29 Z1505 29),Z5357,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z5819 u103 103) u120 120),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩⟩,⟨⟨Z165,Z3762,(R Z7241 u44 44),Z165⟩,⟨(R Z1040 u88 88),Z4785,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1771,Z5462,Z1771,Z1771⟩,⟨(R u113 Z2617 113),Z6260,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4035 u120 120),Z7526,(R u16 Z358 16)⟩,⟨(R u24 Z1215 24),(R Z4866 u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5560 u103 103),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u113 Z2933 113),Z6696,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4352,Z7701,Z565⟩,⟨Z1401,Z4996,Z1401,Z1401⟩,⟨Z2232,(R Z5676 u120 120),Z2232,Z2232⟩,⟨Z3209,(R Z6841 u44 44),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7032,(R u1 Z39 1)⟩,⟨Z962,(R Z4591 u103 103),(R Z7841 u64 64),Z962⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5384,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),Z5968,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,Z7278,(R u1 Z206 1)⟩,⟨(R u24 Z1106 24),Z4804,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5484 u103 103) u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4084 u100 100),Z7555,(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),Z4892,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R Z5590 u103 103),Z2156,Z2156⟩,⟨Z2982,Z6738,Z2982,Z2982⟩⟩,⟨⟨Z601,(R Z4406 u120 120),Z7728,Z601⟩,⟨(R u60 Z1420 60),(R Z5019 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5710 u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3320,(R Z6866 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7126,(R u65 Z71 65)⟩,⟨Z993,Z4651,Z993,Z993⟩,⟨Z1645,Z5420,Z1645,Z1645⟩,⟨(R u49 Z2529 49),Z6060,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3877,(R Z7331 u64 64),(R u14 Z267 14)⟩,⟨(R Z1147 u88 88),Z4824,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5517 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2769,(R Z6532 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z501,Z4115,Z7592,Z501⟩,⟨Z1337,Z4954,Z1337,Z1337⟩,⟨Z2177,(R Z5615 u100 100),Z2177,Z2177⟩,⟨(R u63 Z3011 63),Z6768,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4454 u120 120),Z7754,(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1444,(R Z5047 u120 120),Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z5732,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3363,(R Z6883 u64 64),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R Z7169 u64 64),(R u65 Z118 65)⟩,⟨Z1009,(R Z4714 u120 120),Z1009,Z1009⟩,⟨Z1712,(R Z5439 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6164,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z310,Z4002,(R Z7397 u64 64),Z310⟩,⟨(R Z1198 u88 88),(R Z4845 u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,(R Z5538 u120 120),Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R Z6632 u44 44),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z541,Z4294,(R Z7622 u64 64),Z541⟩,⟨Z1368,Z4974,Z1368,Z1368⟩,⟨(R Z2210 u44 44),Z5645,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6808,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4500 u120 120),(R (R Z7781 u44 44) u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1484 93),(R Z5330 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z5772 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3471,Z6965,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7019 u44 44),(R u65 Z26 65)⟩,⟨Z930,Z4546,(R Z7825 u44 44),Z930⟩,⟨(R u29 Z1509 29),Z5364,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,(R (R Z5833 u103 103) u120 120),Z2473,Z2473⟩⟩,⟨⟨Z173,Z3773,Z7246,Z173⟩,⟨(R u29 Z1056 29),(R Z4789 u100 100),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1791,(R Z5468 u100 100),Z1791,Z1791⟩,⟨(R u60 Z2639 60),Z6288,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u24 Z365 24),Z4043,Z7535,(R u24 Z365 24)⟩,⟨(R u24 Z1219 24),(R Z4872 u120 120),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u45 Z2084 45),Z5566,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2949 60),(R Z6712 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4364,(R Z7713 u44 44),(R u16 Z570 16)⟩,⟨Z1408,Z5003,Z1408,Z1408⟩,⟨Z2237,(R (R Z5683 u103 103) u120 120),Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6846,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7058,(R u1 Z43 1)⟩,⟨Z972,(R Z4607 u120 120),Z7846,Z972⟩,⟨(R u93 Z1580 93),(R Z5392 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z5992,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,Z7284,(R u65 Z227 65)⟩,⟨Z1114,Z4808,Z1114,Z1114⟩,⟨(R u45 Z1885 45),Z5494,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2714 113),Z6436,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4094,Z7559,(R Z455 u77 77)⟩,⟨Z1304,Z4938,Z1304,Z1304⟩,⟨Z2161,(R Z5598 u100 100),Z2161,Z2161⟩,⟨Z2992,(R Z6747 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z611,Z4415,(R Z7732 u64 64),Z611⟩,⟨Z1424,Z5024,Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R Z5715 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z6870,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R Z7138 u44 44),(R u1 Z90 1)⟩,⟨Z997,Z4666,Z997,Z997⟩,⟨(R (R Z1656 u80 80) u88 88),Z5424,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6080,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z283,Z3881,Z7360,Z283⟩,⟨(R u24 Z1154 24),(R Z4830 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 Z1953 104),(R Z5524 u103 103),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2781 u120 120),Z6552,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4258,Z7600,(R Z508 u78 78)⟩,⟨Z1348,(R Z4958 u103 103),Z1348,Z1348⟩,⟨Z2182,Z5623,Z2182,Z2182⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6778 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4471,Z7759,(R u79 (R Z776 u77 77) 79)⟩,⟨Z1451,Z5315,Z1451,Z1451⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨Z3382,Z6906,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R Z7187 u64 64),(R u65 Z128 65)⟩,⟨Z1019,Z4737,Z1019,Z1019⟩,⟨Z1735,Z5447,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z6192,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u15 15),Z4007,Z7496,(R Z325 u15 15)⟩,⟨(R u24 Z1203 24),(R Z4851 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1994,(R Z5544 u100 100),Z1994,Z1994⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6648 u44 44),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z545 79),Z4306,(R Z7626 u64 64),(R u79 Z545 79)⟩,⟨Z1377,Z4980,Z1377,Z1377⟩,⟨(R Z2214 u44 44),(R Z5655 u103 103),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6813,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,(R Z7786 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1489 93),Z5338,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z5781 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3491,(R Z6985 u44 44),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,Z7024,(R u65 Z30 65)⟩,⟨Z934,(R Z4563 u100 100),(R (R Z7829 u44 44) u64 64),Z934⟩,⟨(R u93 Z1530 93),Z5368,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R Z5848 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z181,Z3795,Z7260,Z181⟩,⟨(R u93 Z1077 93),Z4794,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5474,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u60 Z2648 60),Z6368,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u104 Z383 104),Z4066,(R Z7547 u44 44),(R u104 Z383 104)⟩,⟨(R u24 Z1223 24),(R Z4878 u103 103),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 Z2115 109),(R Z5573 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2959 60),(R Z6724 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4384 u100 100),(R (R Z7717 u44 44) u64 64),(R u16 Z577 16)⟩,⟨Z1412,Z5007,Z1412,Z1412⟩,⟨Z2241,Z5693,Z2241,Z2241⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6851,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7085,(R u65 Z63 65)⟩,⟨Z984,(R Z4627 u103 103),(R Z7851 u64 64),Z984⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5403,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2519 113),Z6012,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3863,Z7288,(R Z244 u77 77)⟩,⟨Z1139,Z4814,Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z5501,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2737,Z6496,Z2737,Z2737⟩⟩,⟨⟨Z475,Z4100,(R Z7565 u64 64),Z475⟩,⟨Z1322,(R Z4942 u100 100),Z1322,Z1322⟩,⟨Z2166,Z5603,Z2166,Z2166⟩,⟨(R Z2996 u124 124),Z6753,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4432 u100 100),Z7739,(R Z616 u80 80)⟩,⟨(R u60 Z1429 60),(R Z5031 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5720,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3339,Z6875,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R Z7153 u44 44),(R u1 Z100 1)⟩,⟨(R u24 Z1001 24),(R Z4679 u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5429,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6100 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3885,(R Z7377 u44 44),Z292⟩,⟨Z1167,(R Z4834 u120 120),Z1167,Z1167⟩,⟨Z1960,(R Z5528 u120 120),Z1960,Z1960⟩,⟨Z2785,(R Z6568 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z512,Z4266,(R Z7613 u44 44),Z512⟩,⟨Z1353,Z4964,Z1353,Z1353⟩,⟨Z2186,(R Z5630 u103 103),Z2186,Z2186⟩,⟨(R Z3051 u127 127),Z6797,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4487,(R Z7765 u64 64),(R u16 (R u14 Z791 14) 16)⟩,⟨(R Z1462 u124 124),(R Z5319 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5745,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3427,Z6915,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3737,Z7212,Z141⟩,⟨Z1029,(R Z4741 u100 100),Z1029,Z1029⟩,⟨Z1756,Z5452,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6212,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z332,(R Z4019 u103 103),(R Z7500 u64 64),Z332⟩,⟨(R u24 Z1207 24),(R Z4855 u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1999 u40 40),(R Z5549 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2841,Z6664,Z2841,Z2841⟩⟩,⟨⟨(R u79 Z550 79),Z4320,(R Z7631 u64 64),(R u79 Z550 79)⟩,⟨Z1384,Z4985,Z1384,Z1384⟩,⟨Z2220,(R Z5659 u120 120),Z2220,Z2220⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6817 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z904,(R Z4524 u103 103),(R Z7790 u64 64),Z904⟩,⟨(R u93 Z1495 93),Z5345,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z5792 u103 103) u120 120),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3498,(R Z6991 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40112 ok40112)
