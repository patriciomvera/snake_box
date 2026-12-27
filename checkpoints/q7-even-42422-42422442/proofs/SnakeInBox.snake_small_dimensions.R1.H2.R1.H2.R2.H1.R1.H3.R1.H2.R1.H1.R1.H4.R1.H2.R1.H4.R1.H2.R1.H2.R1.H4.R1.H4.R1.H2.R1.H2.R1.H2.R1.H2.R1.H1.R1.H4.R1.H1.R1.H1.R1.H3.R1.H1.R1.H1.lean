import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 140748629082150) (lf 57349)) (node (lf 11745468587) (lf 7896026202248525037592) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 738675560435449868) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 1044916484389896200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9003083065844430651448) (lf 9597722763)) (node (lf 11216124835161333678096) (lf 109964048269376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1089988771729391762) (lf 85222218039318) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 127550328799240) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 1008905283517022260) (lf 1108015258624950352) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 7084360467899201519662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 10402431024) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 675621313334919188) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119309428007061) (lf 9664692240) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 1008911877969543232) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130537660177088582) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 972859988790247446) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3252619) (lf 129749620391984) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1008889885857841176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 140747891376140) (lf 15772246155) (lf 15772246155)) (node (lf 1080994217999302828) (lf 90164517175304) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552835717) (lf 13423370312) (lf 135247849717828) (lf 112711552835717)) (node (lf 64325255864357) (lf 117661435084876) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 1130494776941264932) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443654324) (lf 1071986461069115400) (lf 16443654324) (lf 16443654324))) (node (node (lf 810731505810817156) (lf 105561438314560) (lf 1153055660595642472) (lf 810731505810817156)) (node (lf 106115288719513) (lf 7379517383576880857140) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 135250333057072) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786944) (lf 81369229557780) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 794689) (lf 7379562399781945344016) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 1080987063388209236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 138005219033168) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 1153049058022850582) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1098997064119550000) (lf 11074117765)) (node (lf 26941189349415) (lf 117659287601196) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 1130531059349127182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485231) (lf 127550328537096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745239183) (lf 1335420) (lf 140753863868484) (lf 11745239183)) (node (lf 6936804533563976614036) (lf 139653010145376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1071946881670430756) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 828739301813977100) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782161559) (lf 10939760724) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 1008905280899776564) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 1130537659237564472) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 891794095449096212) (lf 3227913) (lf 3227913))) (node (node (lf 11611185285) (lf 94568200896536) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 90170355646472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1108013062084804712) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 828752496758816804) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 1080943082922598416) (lf 1062950674377506872) (lf 13355835527)) (node (lf 1071961176664260774) (lf 112162266251316) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 891797948303196180) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722499121) (lf 118753161936904) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175837705) (lf 1080971124496269356) (lf 9076861042636729712710) (lf 26939175837705)) (node (lf 93696104703966975552176150) (lf 8855337969871575646252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509721) (lf 972868789379727398) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338862825528) (lf 738668409583337486) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5972893719) (lf 7526956208386795044880) (lf 5972893719) (lf 5972893719)) (node (lf 4362575917) (lf 9371909859828724056118) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 134150821412932) (lf 843877) (lf 843877)) (node (lf 3178785) (lf 1153055654958497812) (lf 3178785) (lf 3178785))) (node (node (lf 12282290311) (lf 774702704428941336) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 138003205521416) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 76969035268104) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 1153055656032239652) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 9076897053841562697766) (lf 548883)) (node (lf 15772016811) (lf 864774696976515096) (lf 15772016811) (lf 15772016811)) (node (lf 127557845983430) (lf 1130504670935449612) (lf 127557845983430) (lf 127557845983430)) (node (lf 132507057873101) (lf 140747420631048) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 11678277678) (lf 972886377069330500) (lf 1155085)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 137998776270870) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 135247849717768) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 1108019656671526992) (lf 14161436819)) (node (lf 3825655861) (lf 7896026214343152943150) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 10402529328) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 1153003977911222292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 972878684850667668) (lf 8855211853688846254096) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575599) (lf 1080973869248577608) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 140754334302278) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 1107967979624628246) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 108857020432432) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 9371909843336049639448) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 747682759824424974) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541573222) (lf 140748494503944) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 918828891648401546) (lf 1335380) (lf 1071975465952673860) (lf 918828891648401546)) (node (lf 93091568025196665124454420) (lf 139651667968076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 90170355908644) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800691) (lf 140753863868424) (lf 8523800691) (lf 8523800691))) (node (node (lf 98966046916740) (lf 963880284506996808) (lf 9076897092324469669996) (lf 98966046916740)) (node (lf 12416622745) (lf 864790090139303988) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 138001057873976) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 1098959680723877908) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 7527172381168909221904) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 9371954913417183887446) (lf 140750441906360) (lf 140750441906360)) (node (lf 1099008067021611172) (lf 1062968269717995608) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375425) (lf 747687701318516772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1071986461069115440) (lf 1006706695)) (node (lf 25841409253391) (lf 98967723868206) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 1098963530759962638) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 135247849455624) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 17046683715) (lf 1071965570347958342) (lf 1187857)) (node (lf 9002857884217955877012) (lf 7527055302971760164908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1107975678689460260) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 972854491232206860) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963853893275631750) (lf 1144031966183538774) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564843) (lf 7896071254737473241142) (lf 1564843) (lf 1564843)) (node (lf 2089183) (lf 108862053597252) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 1062930883168305172) (lf 3195149) (lf 3195149))) (node (node (lf 15369281669) (lf 105563317338136) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 10402267144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 1071986464089030764) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 891802891542118436) (lf 3457357) (lf 3457357)))) (node (node (node (lf 891803995751956615) (lf 107212048400400) (lf 891813886658396216) (lf 891803995751956615)) (node (lf 35737416622125) (lf 131953475846196) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750363153) (lf 1130531059751780372) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510795824) (lf 134148203773960) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44533509398541) (lf 819750800632234030) (lf 1062968266563715152) (lf 44533509398541)) (node (lf 105015777091735) (lf 8265060173910305767468) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687640) (lf 1062940781927301158) (lf 123159866687640) (lf 123159866687640)) (node (lf 1040507) (lf 1107963581577953294) (lf 1040507) (lf 1040507))) (node (node (lf 1677893641) (lf 684626316519211024) (lf 1677893641) (lf 1677893641)) (node (lf 499765) (lf 1144014369366966326) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 17181139012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 7305658333195195957270) (lf 3260709) (lf 3260709))) (node (node (lf 12416508069) (lf 9371720692151699734552) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 138004547862536) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 78070694395912) (lf 7449976939) (lf 7449976939)) (node (lf 3277145) (lf 9002839861568947552294) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1062950674377408560) (lf 1204357)) (node (lf 26941055131685) (lf 7896107267041817853976) (lf 26941055131685) (lf 26941055131685)) (node (lf 15571026121) (lf 1130512367516958732) (lf 15571026121) (lf 15571026121)) (node (lf 132507057823917) (lf 891795194289242120) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217707533) (lf 13087703092) (lf 1098987168514752580) (lf 42334217707533)) (node (lf 16308920467) (lf 112163608428616) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 1130533258909286422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 1071975465952673800) (lf 2007157) (lf 2007157))) (node (node (lf 3556974613) (lf 963877534855512118) (lf 9003074076237361938520) (lf 3556974613)) (node (lf 4362543157) (lf 7896071250339426730030) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 127553751547952) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 9002749779680795328532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269899) (lf 6715425569931664982032) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 9371909871923351961676) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 138004279394384) (lf 7047258149) (lf 7047258149)) (node (lf 3506485) (lf 1044917583902015510) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 118753162035248) (lf 2483101701)) (node (lf 130304812884109) (lf 1143997876692549656) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 1130504671069667342) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194347) (lf 91264834125832) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448974183116652550) (lf 14362001475) (lf 1099005860212703300) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 1015892) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 90170356006948) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 9076473701182937939980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832446984199) (lf 1144024267454660680) (lf 1153055660998295662) (lf 47832446984199)) (node (lf 499763) (lf 8265042163909842763828) (lf 499763) (lf 499763)) (node (lf 1024093) (lf 138001057972280) (lf 1024093) (lf 1024093)) (node (lf 3416479) (lf 8707691946493453205524) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 8855355968876922372112) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 1144046255204171888) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1130537661385048152) (lf 7047274567) (lf 7047274567)) (node (lf 3178821) (lf 891802890870849572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1099009158747635760) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 11677630510) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783528134) (lf 1130493676355878932) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856946281) (lf 101160438923272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361898509) (lf 810742501865848876) (lf 8560262136579375169606) (lf 44531361898509)) (node (lf 31339772698647) (lf 7527082324569524437036) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385289) (lf 137999849750566) (lf 5973385289) (lf 5973385289)) (node (lf 7986815065) (lf 8707836057283482812428) (lf 7986815065) (lf 7986815065))) (node (node (lf 963870385950048390) (lf 131954482577520) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 9371846809433940754486) (lf 1466523) (lf 1466523)) (node (lf 6510288977) (lf 118757658394692) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 9002983966861419020308) (lf 3162391) (lf 3162391))) (node (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 138001057775624) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 1099009161364930670) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 1071946878650286116) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 1071957873766563896) (lf 40133852274697)) (node (lf 62126769446959) (lf 109963377180726) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226405969936) (lf 140747891441684) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363565) (lf 972886377069330440) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5436219409) (lf 900815593925050414) (lf 140751984590928) (lf 5436219409)) (node (lf 100617327796375) (lf 1080958476085788716) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1098969578946330662) (lf 778333) (lf 778333)) (node (lf 2056427) (lf 891790796914212878) (lf 2056427) (lf 2056427))) (node (node (lf 48929945329673) (lf 100065222246416) (lf 48929945329673) (lf 48929945329673)) (node (lf 1024061) (lf 7896125303430559924288) (lf 1024061) (lf 1024061)) (node (lf 1876163) (lf 1130522267014070342) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 82468741185558) (lf 3211559) (lf 3211559))) (node (node (lf 12349391012) (lf 8264925054926368129048) (lf 12349391012) (lf 12349391012)) (node (lf 48933703852101) (lf 138005084798984) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726059) (lf 675621309442588680) (lf 15906726059) (lf 15906726059)) (node (lf 3375457) (lf 1062940778772856870) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 140749836845104) (lf 1204359)) (node (lf 59926403915789) (lf 8855355973274968883224) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1062934733606715404) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218402152620) (lf 1098960780235292680) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 112709673787531) (lf 12885450816) (lf 127550328799300) (lf 112709673787531)) (node (lf 31339638579221) (lf 131954818023496) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 1130537656955863062) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1062977062656868360) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704687637) (lf 900825483422752832) (lf 1153056759033544792) (lf 5704687637)) (node (lf 106115288719541) (lf 8855355985369596788782) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 130852286480432) (lf 1663131) (lf 1663131)) (node (lf 141304358904001) (lf 9002758786880050085908) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 532505) (lf 9371756716550672252944) (lf 532505) (lf 532505)) (node (lf 11806208975238779568176) (lf 9372026965513663807564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 138004682096720) (lf 7852564517) (lf 7852564517)) (node (lf 3227961) (lf 1107967979624726550) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 134148203872304) (lf 2483200005)) (node (lf 1062952877763674252) (lf 105564659515436) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 85221681266702) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 4563795976) (lf 17114734831) (lf 17114734831))) (node (node (lf 96216999387275) (lf 15033983072) (lf 1099008059235991620) (lf 96216999387275)) (node (lf 134702591025317) (lf 14362312790) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 1044925283906158628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323415) (lf 76971183046668) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834835) (lf 112163273277516) (lf 100615582834835) (lf 100615582834835)) (node (lf 417835) (lf 918833288352202804) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1062950677531951160) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 972858889278619668) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 1143993478645710864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 85221680726024) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1071984265065775208) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 1071946878650023972) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 819744752043212816) (lf 140753998102576) (lf 4764917767)) (node (lf 131403384971407) (lf 11677958190) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783495310) (lf 828747553519894548) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856913457) (lf 1107986671322202120) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473615) (lf 918828892922937388) (lf 1153040265150922822) (lf 3288473615)) (node (lf 34638307581975) (lf 8264961094718503436332) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 891803996086911014) (lf 6510288921) (lf 6510288921)) (node (lf 7852597305) (lf 1153051256375050252) (lf 7852597305) (lf 7852597305))) (node (node (lf 31337759301653) (lf 6641512492847125954576) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056347) (lf 100063880314934) (lf 2056347) (lf 2056347)) (node (lf 123709958095064) (lf 129752774836292) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440925) (lf 9076861015148939018260) (lf 3440925) (lf 3440925))) (node (node (lf 10847144912192639614982) (lf 139648178307096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 138001997414408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161865) (lf 140753864188020) (lf 7584161865) (lf 7584161865)) (node (lf 3391829) (lf 8707836070477622345764) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205143286557491204) (lf 819744752580083736) (lf 8781623057767711047736) (lf 9740205143286557491204)) (node (lf 62125695672337) (lf 123157516910646) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541484) (lf 1098987168514752520) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731948684) (lf 1080971124630487086) (lf 1108013059601662032) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 1008900882853265452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 140748629696550) (lf 778315) (lf 778315)) (node (lf 14020088513050138345532) (lf 1071934784022380558) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 48932092846089) (lf 9664364560) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 105561438453824) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1130533262130511942) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 9076626829067826954262) (lf 3375405) (lf 3375405))) (node (node (lf 15570763942) (lf 8264952076524132401176) (lf 15570763942) (lf 15570763942)) (node (lf 48933166948361) (lf 17181925384) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478797) (lf 81368424022024) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195235) (lf 1044926379995037734) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 9003074048749571244070) (lf 90119)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 747682759690207244) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630988) (lf 1062930883167813640) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 89620399226904) (lf 1153055657374416952) (lf 11476770955)) (node (lf 11216124835161333661712) (lf 112163071557696) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 64327403610181) (lf 137998776172566) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 129749620490248) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 140753326932048) (lf 14161191059)) (node (lf 1515577) (lf 7379508373079091216430) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 16844881968) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 7969669061156398088212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165338640532) (lf 139647641436176) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341879) (lf 1144019866925105216) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1107994370387132486) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 1044917583901917206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3375481) (lf 130849266237488) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 1080947480969510936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 698139315632504846) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 891802890870751240) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 13691543628) (lf 17180524612) (lf 774698310208405636)) (node (lf 64324987297813) (lf 123158993305676) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 90170355744804) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615604) (lf 1099008059235991560) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83572884127876) (lf 918844280247222307) (lf 1153056760107286632) (lf 83572884127876)) (node (lf 12416639129) (lf 8264961099116549947444) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 138005219033136) (lf 8389402717) (lf 8389402717)) (node (lf 141304291655872) (lf 1044916484390125588) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 4362280977) (lf 864770298930003984) (lf 4362280977) (lf 4362280977)) (node (lf 1153027620231151800) (lf 123153624596564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 17181139024) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 9076861016248450646038) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 1062977062656868400) (lf 11074183301)) (node (lf 26941189316623) (lf 123156845821996) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 1062934733740933134) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 129749620228104) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1015875) (lf 972886377069412422) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 16107143280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1130534359360454692) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365750) (lf 828739302619283468) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145171) (lf 13087244372) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 1080962874937835572) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 1130538758749208632) (lf 17114603743) (lf 17114603743)) (node (lf 3260681) (lf 9002902902068126203924) (lf 3260681) (lf 3260681))) (node (node (lf 15369347237) (lf 95667712540696) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 137999715434504) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1130538761970434152) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 891802890871013412) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 1098979471933341752) (lf 11208417415)) (node (lf 1071952929991475342) (lf 12080283700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 85222083919892) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 127550328700936) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361882121) (lf 94568939749420) (lf 1153051260267364422) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 900814491796176940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441666201) (lf 1130522264866586662) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693418338862694456) (lf 747675608838094862) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759301641) (lf 684626313834856464) (lf 31337759301641) (lf 31337759301641)) (node (lf 532541) (lf 1008906380411404342) (lf 532541) (lf 532541)) (node (lf 876645) (lf 138005084799044) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 738672805482364950) (lf 3178789) (lf 3178789))) (node (node (lf 100617059360903) (lf 8264916047727113371672) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 127553751547912) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 76970377445384) (lf 15638241481) (lf 15638241481)) (node (lf 3408215) (lf 91264834207782) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 1153055656166457382) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 8265006119719660945432) (lf 15771984011) (lf 15771984011)) (node (lf 14497161414) (lf 85221546950668) (lf 14497161414) (lf 14497161414)) (node (lf 132507057873069) (lf 747680004065902600) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005387) (lf 13087653934) (lf 1044943972181000260) (lf 3020005387)) (node (lf 16308936883) (lf 131954281152576) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1044920335768289302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 17180524552) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 900819991971561526) (lf 140753863868496) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 8855256906177794457646) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 16844980272) (lf 1827019) (lf 1827019)) (node (lf 141304358887647) (lf 738671705970737172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118759605084310) (lf 774698309066784784) (lf 118759605084310) (lf 118759605084310)) (node (lf 17114341567) (lf 109959484964936) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 118757658394704) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 140747555242006) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3539321) (lf 972886377069330480) (lf 1089541)) (node (lf 130303739125901) (lf 1008889887736987672) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 85221681004558) (lf 59928820162573) (lf 59928820162573)) (node (lf 110621361578709332567834670) (lf 91262686642184) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918828891447050372) (lf 688195) (lf 1098997064119550020) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 14362001492) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 137999715696676) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 140753998102536) (lf 8523800663) (lf 8523800663))) (node (node (lf 98966248267908) (lf 1008916280780783688) (lf 1153055660864077932) (lf 98966248267908)) (node (lf 12953526425) (lf 8265006135112823734324) (lf 12953526425) (lf 12953526425)) (node (lf 761941) (lf 891813891691561016) (lf 761941) (lf 761941)) (node (lf 3195139) (lf 140747420860436) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 900799095949033488) (lf 319523) (lf 319523)) (node (lf 565315) (lf 9372026971011221946454) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1130533263338471512) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 747687703466000420) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1099008059235991600) (lf 1543577607)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 1107970730014720014) (lf 16040681615) (lf 16040681615)) (node (lf 17114718383) (lf 17180262408) (lf 17114718383) (lf 17114718383))) (node (node (lf 9346855575561) (lf 17047249022) (lf 1098987168514834502) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 1130538757407031332) (lf 5973401673) (lf 5973401673)) (node (lf 7986913385) (lf 1044912086343876620) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870386017198226) (lf 123156242071648) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564827) (lf 8265006136212335362102) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 138001997414468) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 1071938082557263892) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 8254783496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 972867685371740196) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133315338247) (lf 1144003925214478352) (lf 1153030368606601272) (lf 40133315338247)) (node (lf 26941189365777) (lf 12080611380) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843385361) (lf 1062934734143586324) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488242360368) (lf 135247849619464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473609) (lf 819750794189783086) (lf 1071975465952673872) (lf 3288473609)) (node (lf 101717107859607) (lf 8855355984270085161004) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374549144) (lf 1130533259983028262) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007723) (lf 140747018207246) (lf 1007723) (lf 1007723))) (node (node (lf 3825410069) (lf 94567664025616) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 8265042170506912530496) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 17181925444) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 747680006884605974) (lf 3309861) (lf 3309861))) (node (node (lf 15637733541) (lf 7084333434206809341976) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 130852286480392) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176133265261412394) (lf 1044913185854963720) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440987) (lf 891803990382641190) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1071957873766367280) (lf 1335429)) (node (lf 26941055082509) (lf 9371846792941266337816) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 85221547048972) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 82468740972552) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5167751181) (lf 12215148598) (lf 1107994367903711300) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 13422461000) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 1071941933532561430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852679253) (lf 1098997064119549960) (lf 7852679253) (lf 7852679253))) (node (node (lf 5704458261) (lf 1008906383028650038) (lf 9076861052532334362712) (lf 5704458261)) (node (lf 3825639449) (lf 8265006131814288850990) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 138004279394352) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 1153011674492731412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 172045) (lf 7084360451406527102992) (lf 172045) (lf 172045)) (node (lf 1144019871287656622) (lf 8855446073854818779212) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693637) (lf 129752774836304) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 1062931982679932950) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 127550328799280) (lf 4630585349)) (node (lf 846771849111306380) (lf 95669054717996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 85221681168398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 972868784883023880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961448974183116652550) (lf 14362894422) (lf 1108013059601662020) (lf 9961448974183116652550)) (node (lf 134702322573461) (lf 17046683732) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 137999715794980) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 1153003977374351372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256632912558071889926) (lf 1144024269602144328) (lf 1153056760509939822) (lf 10256632912558071889926)) (node (lf 499755) (lf 918833285667848244) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 972878684984377400) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 9002839851673342902292) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 918813497142902800) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 85221547401228) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 140751985139800) (lf 7047274535) (lf 7047274535)) (node (lf 3195205) (lf 90165322580004) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 878296495001272336) (lf 1108016358136594480) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 117659421818926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122059348295822) (lf 747682760227078164) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856946257) (lf 972878680487821320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140973577) (lf 819749701120606252) (lf 8707836089169320017990) (lf 1140973577)) (node (lf 65424767508519) (lf 8264952087519248678956) (lf 65424767508519) (lf 65424767508519)) (node (lf 48933972287513) (lf 1130504672680280102) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986815033) (lf 9002983962463372509196) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 139648916504700) (lf 1253401) (lf 1253401)) (node (lf 2056371) (lf 9371864823832450269238) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 138003205521476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 9003056024455457079316) (lf 3277079) (lf 3277079))) (node (node (lf 10846928735012479320070) (lf 123155503644696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118210990497927) (lf 10402430984) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 1108016360619688046) (lf 15503777959) (lf 15503777959)) (node (lf 3293521) (lf 1098968476817162276) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9739988966106397196292) (lf 13087473688) (lf 1098979471933440056) (lf 9739988966106397196292)) (node (lf 62125695688721) (lf 112162400469046) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716473473078755344) (lf 738675561106538518) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 141303419363561) (lf 1044943972181000200) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731948684) (lf 900827139535339566) (lf 1062977062656868432) (lf 9731948684)) (node (lf 105015642742935) (lf 94566322176044) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 1130537658029604902) (lf 761939) (lf 761939)) (node (lf 14020088513050675347548) (lf 972855590743834638) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410057) (lf 105562780467216) (lf 3825410057) (lf 3825410057)) (node (lf 12953559221) (lf 8265060184905422045248) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 1107967979624464406) (lf 3227943) (lf 3227943))) (node (node (lf 127555698213028) (lf 9371729699350954491928) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729796874309) (lf 135250333057032) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 738671705165299720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 891803991053746214) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 108856349327408) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 918817895189413912) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 1071941932861472780) (lf 13758980235) (lf 13758980235)) (node (lf 8855504637150434525356) (lf 1107967979624251400) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95117487743109) (lf 13087801408) (lf 129749620490308) (lf 95117487743109)) (node (lf 29140480991253) (lf 13422788680) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 1130538756467507222) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 1099005860212703240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 105564055699520) (lf 8781713156148537688168) (lf 83418980840614172431630340)) (node (lf 12416639157) (lf 918829989817319470) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 138004682096688) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358772929) (lf 828743699055116308) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 794649) (lf 7084369458605781860368) (lf 794649) (lf 794649)) (node (lf 141300197744825) (lf 1144026463994871884) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 134150821412944) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 140747555340310) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 135247849717808) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129757137707210) (lf 137998239399950) (lf 129757137707210) (lf 129757137707210)) (node (lf 140203907735727) (lf 108856349163528) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731956875) (lf 16107462768) (lf 1108015258624950340) (lf 9731956875)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1130531060825522212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323383) (lf 972854491231944716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879251) (lf 1144026468625399884) (lf 118207768879251) (lf 118207768879251)) (node (lf 11585104751533025017898) (lf 963869282075836468) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523620447) (lf 1130533261190987832) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 1044916484390289428) (lf 3383707) (lf 3383707))) (node (node (lf 10773348927598900822020) (lf 8855401004873196158992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 85222083428360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 1098968476816900132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 918841536031588368) (lf 891813885987291192) (lf 4765048839)) (node (lf 105015105872015) (lf 100067638165556) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 1130504671472320532) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 140749836845064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957263) (lf 918841537910636588) (lf 9003056051943247773766) (lf 5435957263)) (node (lf 65424633159703) (lf 7527136367765052981292) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 1130512369261789222) (lf 5973286937) (lf 5973286937)) (node (lf 7852466233) (lf 675618014800035854) (lf 7852466233) (lf 7852466233))) (node (node (lf 48929945346069) (lf 6715299469142098378768) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150015983770) (lf 1144014369366638646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 138004547862596) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473693) (lf 1153051256911921172) (lf 3473693) (lf 3473693))) (node (node (lf 12282355879) (lf 6420241640352802766872) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 10402529288) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 140754334679156) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424597) (lf 8781695104366632828964) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205143287027277830) (lf 878307490654584856) (lf 1153049060304551992) (lf 9740205143287027277830)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 16309215443) (lf 85222217875478) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541480) (lf 1107994367903711240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1187982) (lf 864790095440904244) (lf 140753058463824) (lf 1187982)) (node (lf 9076653869361651925142) (lf 9371954890327439704108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 140754334040102) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 1098956382189256718) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101715094462613) (lf 117657408552976) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 8265105220901695832128) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1071965573368102982) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 1153022669743390742) (lf 3391789) (lf 3391789))) (node (node (lf 15570763940) (lf 9371756720948718764056) (lf 15570763940) (lf 15570763940)) (node (lf 57729259970569) (lf 698136016963354636) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 891794094777597960) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228003) (lf 1062940778772955174) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155659) (lf 3309929) (lf 9076861025044543668262) (lf 155659)) (node (lf 15772000427) (lf 9371765728147973521432) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485861384) (lf 85221546786828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 110016382146554406048989228) (lf 1071938082556772360) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 11544059948) (lf 1153056756886061112) (lf 11476787339)) (node (lf 3691421747) (lf 12885590080) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 891797948437413910) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 130849266335752) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 98966986260532) (lf 1099009158747635792) (lf 12013723795)) (node (lf 35737953558581) (lf 7527082325669036064814) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 108862053597232) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 8707538824106122330132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118757524684948) (lf 7084324422609508073488) (lf 118757524684948) (lf 118757524684948)) (node (lf 8523341871) (lf 918844280784126024) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 1130538759688732742) (lf 1990819) (lf 1990819)) (node (lf 3178801) (lf 1062931982679834646) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3408249) (lf 134148203774000) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 1143997876692221976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 698140415144149006) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 90165322481672) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918813498284261508) (lf 13690830915) (lf 1044953867785797700) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 131955086458956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 137999715532836) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443539636) (lf 1108015258624950280) (lf 16443539636) (lf 16443539636))) (node (node (lf 98966248267922) (lf 918844286085726280) (lf 9003083094431732973676) (lf 98966248267922)) (node (lf 12953526453) (lf 7379562419573154644020) (lf 12953526453) (lf 12953526453)) (node (lf 794717) (lf 17181138992) (lf 794717) (lf 794717)) (node (lf 141303352131776) (lf 1062930883168043028) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 6510092313) (lf 8265006115321614434320) (lf 6510092313) (lf 6510092313)) (node (lf 140750441922748) (lf 131949717749844) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 17181925456) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 1153051257046138902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 90169886736517) (lf 3441023) (lf 1071984262045827120) (lf 90169886736517)) (node (lf 61026184060967) (lf 131952938975276) (lf 61026184060967) (lf 61026184060967)) (node (lf 129757137707148) (lf 1071941932995690510) (lf 129757137707148) (lf 129757137707148)) (node (lf 17114718439) (lf 130849266073608) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 1597564) (lf 1044943972181082182) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 139654083887216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 1098968479434702884) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 8707691942095406694412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782145159) (lf 139648916504660) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 1144013269855338548) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 140749837656120) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 972858889278717972) (lf 3293449) (lf 3293449))) (node (node (lf 12148056197) (lf 98966247473176) (lf 12148056197) (lf 12148056197)) (node (lf 12027664485213765386246) (lf 91269867290632) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 140753058881640) (lf 15638257863) (lf 15638257863)) (node (lf 3424585) (lf 90165322743844) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355901063) (lf 1080971122617221136) (lf 1107986671322300472) (lf 13355901063)) (node (lf 1071961176664260750) (lf 117659824472116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 972862741596012564) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 129749620391944) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 107213927448620) (lf 1153055658313941062) (lf 3288473613)) (node (lf 101717107957927) (lf 9371846803936382615596) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622395033) (lf 1044926383417786406) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693417238545760312) (lf 78070694674446) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48929945346057) (lf 8264825971336519286800) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389140541) (lf 9371954895824997842998) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 135250333057092) (lf 827427) (lf 827427)) (node (lf 3195173) (lf 738672807629848598) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 8855211858086892765208) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 138004279394312) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145161) (lf 76971182751752) (lf 16175145161) (lf 16175145161)) (node (lf 3424599) (lf 140748628820006) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 101160438923312) (lf 1106053)) (node (lf 8633859947400709554314) (lf 8855301930079440338968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15570903238) (lf 137998105083916) (lf 15570903238) (lf 15570903238)) (node (lf 130307900154029) (lf 828744798566531080) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3020038157) (lf 12080930868) (lf 1062958370958917700) (lf 3020038157)) (node (lf 12282388627) (lf 12885917760) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1130531059885998102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 1044953867785797640) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 900819985864613942) (lf 140753998102608) (lf 1220629)) (node (lf 3825655833) (lf 9371765740242601426990) (lf 3825655833) (lf 3825655833)) (node (lf 2056415) (lf 118757658394672) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 738671708118220820) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 118759605084308) (lf 7527055287578597376016) (lf 118759605084308) (lf 118759605084308)) (node (lf 12819292335) (lf 1008918473160163404) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 138003205521488) (lf 7852597349) (lf 7852597349)) (node (lf 3391797) (lf 891795194960723990) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1098987168514752560) (lf 872488965)) (node (lf 103915460010125) (lf 1080947481775046680) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 137998239137806) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666995246) (lf 91264028819464) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891648401540) (lf 1597524) (lf 140751984590916) (lf 918828891648401540)) (node (lf 101716973740197) (lf 15033172052) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 891802896575283236) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 639588116121894924) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1080973869248479299) (lf 1153056760375722092) (lf 1237015)) (node (lf 864792845495992472) (lf 864790092823658548) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369933) (lf 1130512370469748792) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 828743700665794580) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 8855337954478412857360) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1080987064193646688) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1071975468972752984) (lf 7449944167) (lf 7449944167)) (node (lf 3522881) (lf 828752495148138532) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 1108015258624950320) (lf 2617319431)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966907023) (lf 698140415546802196) (lf 14966907023) (lf 14966907023)) (node (lf 9372026984762366017710) (lf 101159633616904) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140973581) (lf 783720904101576748) (lf 1107994367903793222) (lf 1140973581)) (node (lf 1499191) (lf 8855220876281263800364) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 140748495478820) (lf 5973401625) (lf 5973401625)) (node (lf 7986913369) (lf 1062926485121794060) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026202252887867526) (lf 131952335093872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 9371810780636921724982) (lf 2056383) (lf 2056383)) (node (lf 6510338137) (lf 10402529348) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 1098959680724140052) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 112160387203096) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 16844718088) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 1044925280483409956) (lf 3178833) (lf 3178833)))) (node (node (node (lf 40133852209159) (lf 1144021517400522768) (lf 972878680488017976) (lf 40133852209159)) (node (lf 62125695688749) (lf 139650057355316) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 1130533258775068692) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 17180426248) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957257) (lf 878301994572759086) (lf 1098997064119550032) (lf 5435957257)) (node (lf 135802102669479) (lf 9371864818334892130348) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 1071947981182058534) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 78070694838286) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 95667175669776) (lf 5972893717) (lf 5972893717)) (node (lf 499757) (lf 9371846814931498893376) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 108862053679174) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 9076545764274534137878) (lf 3326245) (lf 3326245))) (node (node (lf 15637880999) (lf 7379481339386699038744) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 138004682096648) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 1062927584632881160) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 91264834371622) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1098979471933243440) (lf 1597573)) (node (lf 59926672416805) (lf 918817892505059352) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 972862741059141644) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 972859988789870600) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81000834017446539126980612) (lf 13087719478) (lf 140750776483908) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1108004263508508680) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801155093) (lf 1144014371850010678) (lf 9003083083436616695896) (lf 46732801155093)) (node (lf 4362543129) (lf 900815588623450158) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 129752774836272) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 747678907372978196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1279072875734794252) (lf 810727103401459728) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1581121) (lf 1008918475039309900) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 138004547862608) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 1071939182068891670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 129749620490288) (lf 2483134469)) (node (lf 1062952877763674276) (lf 98967589650476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 137998239301646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194343) (lf 140748628738056) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189231337482) (lf 15033720928) (lf 140753058463812) (lf 1215997189231337482)) (node (lf 103916265447589) (lf 123159664394326) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 972867689868099620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421687) (lf 738667310071709708) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777027746147745798) (lf 112163272949836) (lf 1153056760912593012) (lf 10256777027746147745798)) (node (lf 516147) (lf 8265060178308352278580) (lf 516147) (lf 516147)) (node (lf 15034196172) (lf 1044936279022436408) (lf 15034196172) (lf 15034196172)) (node (lf 3482023) (lf 891794094777991188) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1080943082922999824) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 10402881584) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1062977065811017832) (lf 7986864231) (lf 7986864231)) (node (lf 3227973) (lf 972867685371478052) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 783715955024183312) (lf 1108019656671526960) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855441318030) (lf 1130494775867523092) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946225) (lf 1062950674377408520) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854089) (lf 900814494413422636) (lf 8781623065464292442182) (lf 26939175854089)) (node (lf 65424767508503) (lf 8855247897879028072492) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385241) (lf 91269867536422) (lf 5973385241) (lf 5973385241)) (node (lf 7986683961) (lf 9003074034455920082956) (lf 7986683961) (lf 7986683961))) (node (node (lf 1677910037) (lf 83572547584016) (lf 1677910037) (lf 1677910037)) (node (lf 1400987) (lf 1008906378532257846) (lf 1400987) (lf 1400987)) (node (lf 141302345490649) (lf 127553751547972) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375389) (lf 8781713109969049321492) (lf 3375389) (lf 3375389))) (node (node (lf 10847144912193109418018) (lf 131951596797976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 16844881928) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 1107975676206120996) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 774708756306296856) (lf 1107986671322398776) (lf 79791760533807327459983364)) (node (lf 35737416605713) (lf 12214501430) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473473078722576) (lf 1130493676490096662) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347177) (lf 1062958370958917640) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731948684) (lf 918841538044854318) (lf 1071984262045827152) (lf 9731948684)) (node (lf 135801968320663) (lf 8265105209906579554348) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 1107976778201088038) (lf 761931) (lf 761931)) (node (lf 14020088513050675347516) (lf 1044913185855504398) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893705) (lf 109960827043856) (lf 5972893705) (lf 5972893705)) (node (lf 12953559213) (lf 1008911876090396736) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 1130531063107223622) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 140747555078166) (lf 3309863) (lf 3309863))) (node (node (lf 15570616484) (lf 6715425574329711493144) (lf 15570616484) (lf 15570616484)) (node (lf 44535120437257) (lf 138005219033096) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 81367081844744) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 9076689888258703278118) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 5369266224) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 9371864807339775852568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1925323) (lf 1098963530625744908) (lf 1925323) (lf 1925323)) (node (lf 1080994218401956012) (lf 140747554865160) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112709673787525) (lf 13423108168) (lf 130849266335812) (lf 112709673787525)) (node (lf 64324987412517) (lf 139651399532616) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 140747891458070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443654372) (lf 1108013059601661960) (lf 16443654372) (lf 16443654372))) (node (node (lf 99516071190675) (lf 105558753960000) (lf 9076861061328427384936) (lf 99516071190675)) (node (lf 101717107974297) (lf 1008901982364893230) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 134150821412912) (lf 1810525) (lf 1810525)) (node (lf 141303419248833) (lf 81368424251412) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 532497) (lf 7527091316375616405520) (lf 532497) (lf 532497)) (node (lf 141300197728441) (lf 1008923970718318676) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906709733) (lf 138005084799056) (lf 15906709733) (lf 15906709733)) (node (lf 3309881) (lf 9076770944255903072278) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 17180524592) (lf 4630814725)) (node (lf 1062952877763625100) (lf 112161729380396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120960038027404) (lf 972862741193359374) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194287) (lf 5369102344) (lf 16175194287) (lf 16175194287))) (node (node (lf 96216999387271) (lf 16107044931) (lf 140753326932036) (lf 96216999387271)) (node (lf 134702859460757) (lf 131956428636256) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 1062939682415673380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310192311) (lf 1098955282677366796) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 123156241842260) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 1008905279020630068) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 1071957876786708536) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 1062930883168206868) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 1080943083728535568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 85222217662472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 1099005862830047336) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 1107975676205858852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 107212048072720) (lf 101160439021624) (lf 10134610055)) (node (lf 131403384938639) (lf 105565196386356) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 85222083821588) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 108856349327368) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398543) (lf 1008900885470511148) (lf 1153049061244076102) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 8855301941074556616748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 91269867634726) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7047159865) (lf 9076473702282449567758) (lf 7047159865) (lf 7047159865))) (node (node (lf 1677910025) (lf 7084234350616960499728) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 8265105215404137693238) (lf 1548349) (lf 1548349)) (node (lf 140752589668568) (lf 130852286480452) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490077) (lf 9003083046053221351444) (lf 3490077) (lf 3490077))) (node (node (lf 11745419399) (lf 7084324427007554584600) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 16844980232) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145191) (lf 140753998405750) (lf 16175145191) (lf 16175145191)) (node (lf 3490133) (lf 9076861023945032040484) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205143287027277828) (lf 900827138058944536) (lf 9076861034940148318264) (lf 9740205143287027277828)) (node (lf 11215908654132681342992) (lf 12214829110) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 137998776008726) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525096) (lf 140750776483848) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1187980) (lf 98966985932852) (lf 1071986461069115472) (lf 1187980)) (node (lf 9076626847213796245654) (lf 9372026947921477763116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844770111562) (lf 101165472088112) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2089087) (lf 9076861011850404134926) (lf 2089087) (lf 2089087))) (node (node (lf 119307280507029) (lf 123154966773776) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592303) (lf 8855401031261475225664) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1130534361642156102) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 891795194289618966) (lf 3457325) (lf 3457325))) (node (node (lf 1400875) (lf 7084369463003828371480) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 698139315498287116) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930605) (lf 81369229328392) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309923) (lf 1071947978161913894) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286739) (lf 3342697) (lf 1153051258119880742) (lf 286739)) (node (lf 11745452171) (lf 7379562404179991855128) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 828747552983023628) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016824868412175078228012) (lf 1098959680723648520) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7453250302387237781643) (lf 13087637548) (lf 108857020432452) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 117660629778496) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 85222218137622) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 134148203872264) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 107214464319540) (lf 1108016358136594512) (lf 14161207443)) (node (lf 31339772813337) (lf 7379517380278345973806) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 138001997414448) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 9002686729286012026900) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972878684850667668) (lf 7527046280379342618640) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 8855355999663247949896) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 140750777180230) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 1098960780235669526) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3424633) (lf 17180426288) (lf 1597587)) (node (lf 95119232770189) (lf 8265105198911463276568) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 738675560569667598) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826572574767) (lf 972867685371379720) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046280383705464964) (lf 13691805772) (lf 1062968266563715140) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 13691224140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 828752501791981604) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 140753326931976) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 918844288233209928) (lf 9076870070726705397868) (lf 810731505810817156)) (node (lf 106115288703129) (lf 7527136372163099492404) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 101165472186424) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1071938082557001748) (lf 3162371) (lf 3162371))) (node (node (lf 1297089473536000016) (lf 9371810759746200797200) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 140750441922744) (lf 1008923972597448790) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 1044953871208480856) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 9076870023447705403414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3473791) (lf 140753058463792) (lf 1105927)) (node (lf 61026184060943) (lf 11543740460) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040681671) (lf 1130534357884059662) (lf 16040681671) (lf 16040681671)) (node (lf 140203773452463) (lf 134148203610120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783705509597364358) (lf 17046986878) (lf 1062958370958999622) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 17046683772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1130537657895387172) (lf 48934106603545) (lf 48934106603545)) (node (lf 1112522164304265398) (lf 972854491232108556) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 819738705199775878) (lf 1144031964036055126) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564851) (lf 7379562420672666271798) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 140754334187576) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 1044916484390387732) (lf 3326217) (lf 3326217))) (node (node (lf 15369412773) (lf 100065759117336) (lf 15369412773) (lf 15369412773)) (node (lf 12027736542807803314182) (lf 137999849668616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 140754334580840) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 972867685371641892) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 89619862355984) (lf 140749836943416) (lf 13356032135)) (node (lf 1071961176664227982) (lf 123157382692916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 1044920335634071572) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 130849266237448) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 1144008874291871788) (lf 1044953867785797712) (lf 5435957261)) (node (lf 105015777091751) (lf 918828887621337132) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687688) (lf 1130531060959739942) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 1098956382188994574) (lf 1024123) (lf 1024123))) (node (node (lf 48932092846103) (lf 8855121781696298680336) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 9372026953419035902006) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 138005219033156) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 9076536757075279380502) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 774702707113295896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 129752774836232) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 78068546912264) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490135) (lf 7969822193439333613606) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 972878680487821360) (lf 1138821)) (node (lf 1417261) (lf 900803493995544600) (lf 1417261) (lf 1417261)) (node (lf 127557845983430) (lf 891797947766325260) (lf 127557845983430) (lf 127557845983430)) (node (lf 132507057823949) (lf 82467935666184) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167521805) (lf 12080144436) (lf 1071965570347876420) (lf 5167521805)) (node (lf 16308953267) (lf 139650862661696) (lf 16308953267) (lf 16308953267)) (node (lf 102762974708232082422267924) (lf 1062934734277804054) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 1062968266563715080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5704425491) (lf 900827140072210486) (lf 8781713147352444665944) (lf 5704425491)) (node (lf 35737953542169) (lf 864786791604420654) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 138003205521456) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 8707601874500905631764) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269907) (lf 9371729694952907980816) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 1080976068271833164) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 127553751547984) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 972859988790345750) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 140750776483888) (lf 1409359877)) (node (lf 130303739076749) (lf 9372026936926361485336) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 828747553117241358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584177088541540398) (lf 891803990382395400) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1171471) (lf 14362632278) (lf 1062977062656868420) (lf 1171471)) (node (lf 99517816152213) (lf 16107044948) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1130512369127571492) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 639588118269378572) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 1080973874818842696) (lf 9076897093423981297774) (lf 47832447000599)) (node (lf 516157) (lf 7527172400960118521908) (lf 516157) (lf 516157)) (node (lf 761933) (lf 101165472284728) (lf 761933) (lf 761933)) (node (lf 3350935) (lf 7969822183543728963604) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 9371846788543219826704) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 1144037459111149664) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1130534362850115672) (lf 7986815079) (lf 7986815079)) (node (lf 3547567) (lf 90164517273636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 140753326932016) (lf 4764803079)) (node (lf 61026049777679) (lf 109962840309806) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 738675560972320788) (lf 16040648847) (lf 16040648847)) (node (lf 1974385) (lf 891813885987192840) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854093) (lf 878297596391964716) (lf 140750776565830) (lf 26939175854093)) (node (lf 31339772796967) (lf 783720901484331052) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 91269867372582) (lf 6510288981) (lf 6510288981)) (node (lf 7986913337) (lf 1098955282677628940) (lf 7986913337) (lf 7986913337))) (node (node (lf 963870386017198214) (lf 131949717749827) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1466539) (lf 7896107283534492270646) (lf 1466539) (lf 1466539)) (node (lf 6510338129) (lf 16844980292) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 1107966880113098772) (lf 3277077) (lf 3277077))) (node (node (lf 8412526040113556504708) (lf 10201235480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 101165472088072) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 1108015258960576620) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 1062939679261327396) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40133852209157) (lf 10939990040) (lf 1062950674377605176) (lf 40133852209157)) (node (lf 35737416622097) (lf 105565330604086) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396644407632368042000) (lf 1071941933398343700) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507192107241) (lf 108857020432392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398537) (lf 864786796906020910) (lf 1108004263508508752) (lf 44533509398537)) (node (lf 135802102669463) (lf 1008900880974118956) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866572952) (lf 1130534359494672422) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056435) (lf 1062927584633323534) (lf 2056435) (lf 2056435))) (node (node (lf 31337759285257) (lf 98965710602256) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 918839882737614912) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 138001997496390) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 1153012774138593302) (lf 3162407) (lf 3162407))) (node (node (lf 15637880997) (lf 783709903683698712) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 134150821412872) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1098956382188716040) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 972868784883269670) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1107986671322202160) (lf 1138823)) (node (lf 59926672416781) (lf 7896125281440327368728) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679563) (lf 1044920335097200652) (lf 1679563) (lf 1679563)) (node (lf 1080994218402152652) (lf 1062931982679457800) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 95117487743115) (lf 12886237248) (lf 118753162035268) (lf 95117487743115)) (node (lf 31339638579237) (lf 123158724870216) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 1098963531296833558) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 140751984590856) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704425477) (lf 1144021519950659638) (lf 1153055659521900632) (lf 5704425477)) (node (lf 11511056563710617616408) (lf 900815591307804718) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056395) (lf 138004547862576) (lf 2056395) (lf 2056395)) (node (lf 141304358904033) (lf 7969741118750436147220) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 204817) (lf 810727106085814288) (lf 204817) (lf 204817)) (node (lf 4362543153) (lf 9371954907919625748556) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 130852286480464) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1098960780235767830) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 130849266335792) (lf 4630618117)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 891797947900542990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 101158828245000) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997189231337478) (lf 15033172035) (lf 1071986461069115460) (lf 1215997189231337478)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1130522264732368932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 7969732107153134878732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84023517546404981246148614) (lf 1080976073842098252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 8855355988668131672116) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 1130531062167699512) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 81369229721620) (lf 3514795) (lf 3514795))) (node (node (lf 10773132750418740527108) (lf 79173159387152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 85221546491912) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1130533264412213352) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 1044925280483147812) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 878300893047848976) (lf 140753863868464) (lf 2617434119)) (node (lf 96218744414351) (lf 131953073193006) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528078) (lf 85222083657748) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913489) (lf 1098979471933243400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898505) (lf 900814488306475052) (lf 9002983994349209714758) (lf 44531361898505)) (node (lf 30239992635415) (lf 810742499248603180) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 137999849914406) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 9076861010750892507148) (lf 7852597337) (lf 7852597337))) (node (node (lf 13745439023113) (lf 6346364587667236257808) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 1080963973643927606) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 138004279394372) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391773) (lf 9003074038853966594068) (lf 3391773) (lf 3391773))) (node (node (lf 10847144907794593103878) (lf 10201563160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430036103) (lf 108862053597192) (lf 14430036103) (lf 14430036103)) (node (lf 7584161895) (lf 1130538762775740532) (lf 7584161895) (lf 7584161895)) (node (lf 3375445) (lf 140748494864420) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205138888510980100) (lf 810737553325326360) (lf 140749837041720) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 117659958689846) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461164236816) (lf 747682760361295894) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507124990184) (lf 1071965570347876360) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731948684) (lf 1008901984982138926) (lf 1099005860212703312) (lf 9731948684)) (node (lf 7010591510958326464662) (lf 8855446056262632734764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (node (lf 14020088513050675216444) (lf 1062927584633421838) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5973155865) (lf 112159850332176) (lf 5973155865) (lf 5973155865)) (node (lf 12685058221) (lf 1080969471202066496) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 1062958374113345606) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 828744800177422358) (lf 3326247) (lf 3326247))) (node (node (lf 127555698213028) (lf 7084360455804573614104) (lf 127555698213028) (lf 127555698213028)) (node (lf 57730333745221) (lf 17181138952) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712109) (lf 828743699054886920) (lf 62129722712109) (lf 62129722712109)) (node (lf 3514795) (lf 972868784883367974) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 118753161936944) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 963853888913047576) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663115) (lf 1107970729880502284) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 90163174998024) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552868493) (lf 13422362691) (lf 134148203872324) (lf 112711552868493)) (node (lf 31339638464533) (lf 13690896460) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 747687708499165220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 140753058463752) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190661) (lf 105564056027200) (lf 1153051262549065832) (lf 99516071190661)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 138005084799024) (lf 6510321749) (lf 6510321749)) (node (lf 141304291786976) (lf 891794094777827348) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 794641) (lf 9371765723749927010320) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 1080981565829988436) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443580645) (lf 135250333057104) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 9076843001849941131286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1062968266563715120) (lf 10000375941)) (node (lf 1433647) (lf 11543412780) (lf 1433647) (lf 1433647)) (node (lf 129756131049612) (lf 1044920335231418382) (lf 129756131049612) (lf 129756131049612)) (node (lf 17114718443) (lf 118753161773064) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956871) (lf 16107724912) (lf 1099009158747635780) (lf 9731956871)) (node (lf 134702322458773) (lf 15033401440) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130533259848810532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 1107962482066325516) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118207768879239) (lf 131948912214083) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 98964368687156) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 1130534360702631992) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 1098959680724041748) (lf 3211529) (lf 3211529))) (node (node (lf 12148121765) (lf 1143993478646038544) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115941660810297348) (lf 137998775795720) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1130537662458789992) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 140748494602276) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 963877532305375248) (lf 972878680487919672) (lf 11208351879)) (node (lf 855780147877691534) (lf 109963242962996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388905489) (lf 137998641954836) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695729) (lf 5369266184) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140957193) (lf 1080958479508570156) (lf 9003074066341757288518) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 7527172396562072010796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 137999850012710) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862825560) (lf 738668407435853838) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3825410071) (lf 7379382255796850196496) (lf 3825410071) (lf 3825410071)) (node (lf 4362575925) (lf 8855401025763917086774) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652184) (lf 138004682096708) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522845) (lf 9076897043945958047764) (lf 3522845) (lf 3522845))) (node (node (lf 15503581351) (lf 7527046284777389129752) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 118757658394632) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 140754334695542) (lf 15638257865) (lf 15638257865)) (node (lf 3539285) (lf 9003083054849314373668) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1006739467) (lf 89620398899224) (lf 1153051259327840312) (lf 1006739467)) (node (lf 11216124826914795126800) (lf 139650191573046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16309182611) (lf 1130504671606538262) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 118753162035208) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 107214463991860) (lf 1099008059235991632) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1144008871808827436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 138001057775664) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 6789077440436839301140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119309428007063) (lf 131951059927056) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523358271) (lf 9371909865326282195008) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1098987171132375110) (lf 1925315) (lf 1925315)) (node (lf 3522861) (lf 82468741349398) (lf 3522861) (lf 3522861))) (node (node (lf 3154485291) (lf 7379517368183718068248) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 698140415009931276) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722466349) (lf 972858889278226440) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342691) (lf 1098969576328790054) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p35312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c91852ad89320f1224bc3ad0b76125c1e452ab905a1cf403c52a9a33e1ef225ec4bd0eed4a9e3f78774a54b15f432644a98952129428d52a3a3ee2002950c0eb1f654a7e12281d6a53b186494dc57d0d3914261d5859709060efa25ec7a70f8648ba25dc4bb0a1212f294cc485077d4a5e27783cd09d14a560ae8078a5270b6c165529182ca1264508528f8b76126c1e4528d900a4a2e03c82ff8fde1d1217ec2fd068e0bfa09ac0510269475e0d491d6859706ac1655289871644ea943c8210e994a162c18577250712b41ec5281802200340a3527f801a052293ec1ab03ae487c03c42cb8b66015c0ec42c785960cfc163527b8a8a0f3425a52798a7e156293bc5410ab5468e2a486390e1d1a961c891a2829f141427f838f0e21052e0a7801902951a8620b84528c431a942b786a08c3b18842b6861c81231b9c296809109ea1804110927590721df640e877ca4e71a5c34c8b788eff1ebc3bf52718102028a937c38d05ed49b62c28028a4d704040a452698ad615b432652678a1a114a8a5c2550dd2452a932c7a7100d3abe3948800837306a401a821903713ab60808126819b3ab40668eaf01ca3b92931c081018d49862a2851aa4bf0204053525d8dda1c8a364c6830d451b1636285770d91194681a90370ca240ca92dc1af24b317440f352578a66476292ac19713a9469e1c491a6a49b13fc92652538a821564926c50308a1157e0cf924c8abb157c27f855c8f4b212c19d87af0f49494616f88450f2f20a43cb4a058d5e1aac502524f8b921c24361524d832e274a925c6c30d820bd425b524987121932095c19f0255491e0ce81971391033606c80cd1d71491604080a4a48706440524ead81b6039c0788eaca48306c41018028a47f16ec027922f107e01ea909c04f242548f689e832b024148ee16981d8a4730e241cf5237817e03ea91ac04f0062484a919c73d0e531ca43dd922ea46316fc917c3ad078d48b62878452a4570eb402d83c8a4530a1c1ad4deb81b637aa913c34306aa08ca912c1af0b9a161a911c1ab02ba0b6c039922183b2487e8a7873ca43b041c2528480932f48744cb86951329487634b8699136d486e03b87658eca4866417873e8f0f20843c352178bb6075c90ad14f10011f4e3f787d28f0b20b43c25213875a0f1c03b883f8f7620b439e47d7907e21043eb52118402097a907c489241b20dc3edc8290fb5482e32580c708a548262c386ef0d12146a903c3ad03561dbc3dd81d90d5e0f22343c6870d3948161868315168d480e0d49197037948061be8398a3ff20dc413c6e30e671ccc41351fd86ca1bd28fdc5230de547e61d583bca3ef20b43dd51f58a0e146421e51f3835206e28f8c19d032e283237ac6e70de947be06f80ed01d63ae277fc16902ba05cc77f51ed8a561bce37386f2a3d712fc27551e980be477a8f3d1e5177a05545dd51e582d2057462651e38dce0dac37a51e18b82179a8efc06708a547761d5858f07e60ef28edc5a30d3947662a08558a3af0a7c2c88039037547561008085018d02b60808122815302a400780aca28f1bb42a386bd0e211cb637486ab0dfd13d61b786010df110de2a1872c886310c427a8436941714b42fd91468e5b1bb438d83a987161c4a095c197033a282a092c125002204aa1d3c3a9067a0e9a395c00b0e5a1caa8e9d1410fe1474625991c6a39f0e4438a51cd8fd21d0a8e5c5910371472625583d8a38f0bd48dc51c58d060bbc36351c3851e0d6a8e0c28705f146fe00f8148a37b04040a647158dda1c523cdc8130f35311e1008232902320b44084c45988e311428d47b78fde1eda8ddc82f0ec946e634186c6a36f0a54196476d8202010c15f81268e5f1cbc3b640878322021a3f4c8130fd146d629991b3882e10f28d8c1c1005146be0d781e6a35b04140a351ab8202051a8d4c57d0d3d469e1008264a34b0cac8bf51a38dda15243258712a34306bc2e981e68e9f204c3a7480b9042202a3c9c6830d391ce639c8792a33f20bc3d947e190821f823bdc8350ef546768a187f2a3371f8442088308fcf1fdc3f351998e661f928cbc7b70fde1daa8cac37522f1464e3c788290eb146463d9882f1005463e34b836b0ded46362f686189037206c334518b8f1e20a441b5189840209828c3c5c30bcd18561008615038608d28c2c59f0d3e15dc2f351838e6e20ea419c5c90d851cc641985fd0e622064336481b907e210440b47358e6a206a8b0c36d22c146068a08830a2ff0dd41cf517386d245ca8bec32b073d44ee193913aa2f706c40d9835aa2f3080411c51778836146a8bac34104c1454e37391528e771cec3ca82dea2e71b9c29886970ded455e1bd91568eaf20d43ab5171a2b60e628b7c1bf06ee08ca3c6c8350f1945b61da83b70a3545ae14282a6a2d3131423c848ca2cf11e424f5165a28a19b28b1c5fd0441458629885fd0df1457e143820106ee0d6a8aec6e706221a5c1cc86f522b7450c3d55159833a25d24afc199033a257a8abc28505bd4556191818aa2a714c437b51518ec6453e416876ea29b212c1cc87ad8e721eb28a5c705108e1e0e40e87828f0321043c05149820200a28a3c6690df2451640c9143906a20ca8a0c841107d44fe19f82f8a27b0c9489dc373073d44e61bb82348f5320fc42087a88ebb0cdc11047378e6e1d7289bc41d08a1) (ReplayFast.packedGroup 6 0x3d9497e8eb51f554bf60b193049d6b3f047b281632586011c006801900be3b84069807502463ad2959c59d0bda19bc30d4eb5875a011c39f8747105e1e9c3d987c3251e3f5475a8fc4a55b158491743c5875a0f124c2cfc9008e2614031805d1f563894770815301a64aca4c2cfc9130a4bf275acf0d258e3f4c2cb8487077d26167b281531c4a3f04023898526023eac97f876f105a1cf49618078930b3d940a98e251f820eb4023800d0032005c981807b1f561d1c02f81e10f4e1f0c9478fd5130a4ab47e549859c4a054c03d873f105e1ecc7d985df1f824b0c2718fc50d8e1a0c3458fd30b2e0efc1de848708463c3407d8397014a04a475a82c301260dcc1bb8984a5fb4bf47e4530580f2487c97f53038b7e4882980c05f1dc203547d952fd9eca054c7128fc1008e4b0c03c87450fde1dd497f8fab00be3b847d980d5008e3f047b281531c4a4b0c03c87450fde1dd497f92fd1f554bfe16892c0a5fb017c07d8974800f001c71252fb871644f2957c05b25824abc3bb52f986ea08ca943c3c9092a13aa3dfc0b3250e1efa97bc5110a1612d297ac6cf1fa509f63d9882f00b609f2979c1d705021e163c2876ea57f4afc7e852a1905a1d42003d2a1000d4bc616881d8a5df12bc177814aa5634ac403c52e9882e115a91dc1ab24754b9e0b181791eca4a0c7e546058bd21812971c2bb02494b6e01f9148a50717141d9840725054b3e2bc857b00514aae1d682db251e4b04953d2a70f81481e95587baa3930ecc2e18407239115962db922e800f3f342b28006907f20fc03d4497809e125a2b2c5650ac24b3c96d92e31faa162497492cf240e4b9c7e552ed8a921c5296dcfab009a4b6a971c5891f8a165c97152078b8a101c90352eb8ac2484a967cfc90ac24b3a974cfcf0b263f12973c1ed0daa3f023fcc82f0ff215a296fc1691e1909f63de92308013007c05540079f9a001c13e80091faa4b7c7e081ed1f5606ac02685bd25b74b143a287ef0eea4b6a972c1ab009a48ee2de923aa5bf4b7c7e580090daa3f5203dc07b000201f2004d2df1f9600247d5804d258a1cfc41787b325ca1b247e0400980124b7c7e592e58b3a1b6c971c7931fa54b861d58033077d4b7e2e284070b3a481a96ec17b237909f67e6827d000d481e90385e6a5a3083c30d52bb811203f213ecfc904fa3f040f68fab25864ae62df92128f3b1dbc416873d258909f602792c300ee1d1c3d387c32596013c95d8fcb258601dc3a287ef0f121e743a387a70f861cfc41787b3075a16740d785c725a20b3418581e7047e3ecc13e8281041e193c7e283bd0846186c2be85ed1fa216dc1e48fd70d5e4ae47ea52d1a5860eb42ce92071f8a0ef421192d11faa1b3c7e992d7a536185a968cfb325860eb496b92d102a6058c0b78f651e1a12bc8de52d1875a16747e292d1077d4b5e961859d1f8a0efc7d982f51eca058c968c7931fa61a6496652078cea3f5a003cfcd1f9e481c0038fcb25a23eac02692d71f824b143a287ef0eea1cfc41787b3009a06ac3648fd50b7a4b6e0eb92db1fa209147d946c99f8a0eac01983bf0a1212143648fd305763c3296dc44f1dc2090c7d952d7800e3f2c026817900f61cfc41787b30e8a1fbc3ba804d0daa1b6c7eb8fd51fa61a0c2cf92db059a0b4496b84b31ec94b6e0d585c503b216e47e886730e12179c1e686c0a5a300249688fcea5b3030407d52d78b8a1b1c3418fc525a63f4a96ac44f01f5486690c87b2a5a700cc28446c9806614247e9859f0d914b460038fcb0daa1b6c7ea8fd3258f167c3c946298caa18a2003c5c50766101c1ec84ad09563d947ea804b258a1cfc3a387450e7a20bc3d387ef105a1fe440a87750ea2001c7d592b5835616f416d81d8800f17141d9840707b212ac7ea84ad1eca001c16a8008800f17141d9840707b212ac7ea84ad1eca1254003800983da3f02003c04b02c61b3c09b8fd31fae0024003859f0bce193c3398fd10bd216d431486a90ad1481e7e78fcd1f924ad47e6804f258601dc3a287ef0eea481c16692c11f56171c3a387a70f860eb49638f65251e3f5496785b71fa23f5c384867303b60eb4326857d078a125436052cfa586484a966c397062d4b1e02792c300ee1d143f78775240e0b349608fab0e8e1e9c40a92c71faa4b262dd9212a58306ac2df81d8a40f013c96180770e8e1e9c40a87c3075a481c7b2928f1faa4b2496552078e8a1fbc3c487470f4e205439f882f0f661fe439e882d240e3f0495892c0a59748c47d55207875a4b2c7ea85bb240e3eac7d983970b8e06bc7d981e7047e0a0413e85ff077a3f12965c3ad0b864b1c2578fab0d8a1b1c0d585bf0cfe15a42f48fd10e123f5a964c5c7035e0eb40f3823f1f663f5c96485b71fa21c24362849507894b261d683c9092a1b1437e87091fa217a432a862aa58f171c0d782f5095e079c362823f0dfa3ecc7eb87091fa217a432a85b70c554b1603b92c380663f12910c1ab02c60b44910807aa56b3f247e592bb1f824ad4960c1ed1f554ad67e592b51f914afe3398fd6a57b090c0eb52bb809e0eb40bc86d50db601ec7eb8fd51fa61d1c3a285c30d061e9c3f787c30eea4adc7d592b905ea4ab47b252b9875a1b1c92784951fa216dc1e452b7875a06ac2df81d907920b3424a86c6a56b013c0ba92b380f64ac63a392af8f4e)) (q (ReplayFast.packedGroup 6 0xe3c8a34fcf80ce4682159c34f06920be211ec2b306b508de11b834104793f3628184569f9708c41ad4815807620527e4c01f014503e606080f89f8b13fc7e0c50308a53ece1c6915e9f570a5409347778f4e1dda7b2c2e506b53c3620b84408c5717243154ee18356091432c92169c4b48542ed4cb38bda44da25ec5b1097927b695185da935f105c228483f895a13aa3ecc8350fb120561d5858f2531201e2e882ed23711e4e081851a8d934a9436043bf87560efa0ecc1ab03b118be0d585b325e118ae38486c08197032c03b43c780c606bc17a9258800b00147d9407d8b461e4a003c5b1245d001641f8e25000e01f424a862f1f9200142ea81f5078e3d9425989af00090f1e002840302ca4b2c00289af092a18bc7e48067000a100c3a387a7078e468411f8815100e174c00286d71fa63f5c341924f0d863f4437e85ad0cb218ac2b185da878f0f1c002462f800a100c1d685b1009e0f240ba86c8878f0bb44d7407d907e0f1c0028e25000e100c2ea81f500ce27b47b282eb0c5e1e9c3a392dd1e1a00bc0b880eb00f932c6017817100f118be317800493db019c002840302ca4b2c3a387a70c5f18bc4d7c6d11fa918be40a862e8187030c01443c7800a389400384c10baa3f24207883f03ea013c00285b1075a100c4d78f0d02e20f1a4d7c005080626bc9488f6500c60bac8de49af809e00142d883ad0806054c0bd86c91eca12641e4483f800a001c36e8fc0902706ac94f47e5893a1eee27e87e510521faa3d9c5b32579096e2c785ad0cb2176a003cfcb000a17540fd81f5000e3d940bf82eb04b612b40a5425b800a17540fd80071eca07d47128fc9081a096a1e3c6c9078d0ef6115835a84b7013c00283ef0b620eb4175817f00c6096c1de849507921eec416873d02d23c340758077005602b21dec17f029a040496f425b809e00141f785b1075a05fc3649286800f38940ae8e25009600142ea81fb03ea001c1ed825b00ce3f141d5858f006601e439f8747105e1e9c3d98807102a0ef421188131faa12ac3174813800a3f142c783db0b5e176c365864f0cbe19647e98fcf1fa2168c3a9c5ed0c2d18be0d7800505da4964362823f0c961bf47e885ad0cb218ba12dc007000a175420641358e8e49942ed40079c4a00142ea81fb03ea001c16687531f920ecc03385d323420f642a2849509563f543b788131e1a00bc07f825b02691d469328746826b012c03c873d105a03ac3a881351dc2030435689ae902700140c0825b0d5a284a3b7c64b239d1d4e0258005075a16c41f786c9251e0f247ea84950ba246e43628fd30b1a1d4c786802f00f21d1c3d38fd7100e1c242ed86591fa11d4e0c084ea8d9300141f787bb105a1cf4965426f8cbe176a059d21900f1001e02580071e1a00bc07f80b31f920ecc03385d307b2125409b875310261d0c98640b3800e3c3407f802f009600141f780790e7a20b43a88132800f06040038fc900ce174c1d9800507b212ac7ea80b304b70fec7e240b3830200144ff831b0d9618847e94007809600141d683ef13fe0bb418f81db1faa281c4f6928f04de20fa002ce251f9a1b2400380051eca019494180b283cf487c039400584b6001400382db1faa02cc12d82cd000a01340d58fcd0d92171400383db239212ac03086c70d8a3b842b785e70c723ecc0f38fd1048616e40eb425b8d92001c7e68fc507f23f2c12d8f650e9b0194941425b9f663f140198005009a06ac364825b00c23b8406a824303a61dbc416873d02ba01ca12dc0071f9a3f141fc8fcb000a01340d586c923923f542de825b03b11d2e226851a84b70574961876f105a1cf4002804d261902ce0598fca84af0ecc03284b307b1079e3b988210e9a00140268fcd0d9247240308ee101aa090c05b40059f9a3eac0f681f11c4a00147128fcb000e02ce1fc8fc4800b3ecc7e686c900ce3f048e48fd5258a001c1ed8fcd0d9217142f38fc100ce4a0c7b2804b23923f5416a92c325ce0ecc1ec849503ce3b8406a80730e7a20b43a58751026e00140598247257d079e00383db1f9a1b242e28fc100ce4a0c8e48fd507660f642508545196632c4224844f0a364bd40d78cb319624c3c0f3825b04ae473c7eb85570c421a1c391837306b54c3e7eb85570d0e0bec1c3838f0e454c36075807288b3105c28d445588aa142c22c530b905a1d2a984c78504fd4bbe0bf92eea5e706ac97946c98d923f22983c62d0eee1e9c40a53058e2e4c0e2a1855aa603001409952c58b3e4bd23cfc8410f3e0cea3cec15309d51d163a988130e851b260038e2507c63f12003cfcd000e1e7498080611dc238940328f6500ce3eac0238fb3258a3f2c0b280d51d6a01ec16d873f0e8a3f5441787ef0f661dd495e85610d914b167d984070356171406a8243258a1d143f78775257a074c2de85b9059a3f547e884ab0d8a1b1c31c856f0bcd4c0603280671c4a011c0308ee11f563f047b2816305a23ecc75ac1ab01aa090c03d921f03a526161c5871907491e767e680071c4a26147d58fc90b7e3ad43ce8fb2a5fb0ddc164479d80ba3b8402380d50f3a4af60d592bc9d6b38947b2815d1d694b2e075807a9d6b3894961804700f21d1c3d387c31d694ac634186c09d6b011c7e492cb130b07b47e48e25130a3f040238eb500c63eac961817325613ad69618fc1008e) (q (ReplayFast.packedGroup 6 0x44742d6865901aa01dc9c1c2ff100a499485d5381a6ea3a929bec17900f54d560768ea4a6a719648265351a2023a940279127016a44744f6858f217527b62d689ec816b3a9482680eb016948d62cd9334816b02d48709351224e02d4870904d246a4c9c8025235a24e02d487085b71d4a07ac91a8fdca5b700cc90940b5816a3a9488093530002012c0268fa3200a1d349aa911307fe01ec39f919f237642ec9bf91011d4a1d3488983ff035e01841d9929126fa3b5c7ac808125b54d4e893904d1d4a4d4c7ac802f26ae01cc39e914f1026401439f91bb21764df49bfc1eb1fb94df62cd934326f707b483e5353a2023a949bd937526a54dee75283f521754d4e8269127016a440432d806107663a9403b873d0e82453c3c387d1102640140d7937b1dae020401f9353005204047d1537b88e210a485d5353825a449c8268813200a06bc05a91010cb601842e283b3010200fc9a991af005207ac14681ed05f60cf41a4823508e24dc621180aa8e9711243a548138b72204a9a9c03f209a449c05a91010cb608fc13f820f018249c205ad04d224e3a9477e80b520fa4d4c8a7937103da40129bcc47126ef1f443a05353816a41f49bb8ea5209a0354024873d00ee01cc85d935121c23a941fc91130e9a4d4a9bbcea5006207bc7ee40b59d4a02d49bac03321754dce1ff9100a6e316e43ff536785424d9a9b7c59f0bcd02d68269127048e3a9406a804926da1cf498580b4a6db3a9403b807302f2058c8898fa30e9a4d3c870536b88464da62cd91f8a6cf16640dd52918b364a429b2c5b7005a038c9095363883217ca3a7c28705f5046e3a7811aa6c30174063535f81da01da9aec5b9009a035c127935b80ee4d6690f81d6a6af3a940ab81711f461d3488953559d4a07b43a6907d02f2444a9a9c15d1f454d46752934f87d244029a6c66307ce176a9a5c7d108e14d261c3913ca32347e48c885daa68f00d410991f2a68b4afc896534380760a7c0dd5341892a0f2a99fc09f087d4cf609d810aa60346ec40185da80a3014498592a1260202c299dc03d0b364cd414f93398f721cbc0dd533780b616fc4095335890a0efa999c3db265d4cc602982430b664bca24cc49907ca0f2295fc5c1257d4cbe2cd91f3232e0efa996c375073e0d2411c47a58f4a1c023a7c74f0ed13eae01e8fab037548562d99214a6570f6c994d0bb2202195c932531f85d64c7c7e744458e4a1c7c1cd8714887f10fc2818444a64f16fc02d8245231d4bfe01d92fea64b4c7c0635323a366105c27f8450a64309742e691aea63f076c0a55287a50e48c2099c0ff02b204ca8e3c5d1238d4c56190839e845708ac2f89314a63b0e1c1d047cd806e10a43e6528f8efa0cea3e6c4710f9e1f348cf91f7251d1efe02a8565048e1efa98dc6630cae3ee2104c287058102de1048586816b02dc00180b4a5cf47dc97353198a1e1464229462d848e18b298bc5750c2d4c56041820ca62748c4214930ca623154423a530f884e4772986d29d08e14bfe24283baa5eb0e3c1ad52f18d1218aa973c80124c94b169628fb8a42b1ecc331921493db48bc32b89eca5bf47dc7eb52dd8a6610ea918c03724614b16341862aa587165c1df52c183b24a9c1e4450b8a16156a95fc6730bcd4ade2e192b0a55b06bc01452ab851a042a954c56123f14a8e95483c8a53f142c2ac529d8fa21ed294cccad195e146a948c42923f14a3e95691f8a50f46449325215a42a4992942d2650b1e00ec401919f077d13b62a084ec9423132426c8a108f67014c3d952838b66075a93ec7d3100949962c785daa4b3172c1ec4fdb8cc6196c7ed524ba54e457a918c42923b9488e02a91caa31f463c7eb521d883e00a290bc71d074d473e299855aa3973f5c2df8243231f1f0c3bb81d6a2c747642a08fcca2c315043505157859a05427e0c59d0bcd3b862e983d8941717141ec4841a3b215047e0483580b64ada417c5d1249520b602592229053013493e48218dce282a40ec5b31dc109be2c5826e8d931724364409186de024240ac36f22c5202602487b28fff013495e47fd80b64aaa3fdc05b25fd1fde0d491ca89eb1b9c27a472d8a7a1cb237dc6e70df506f60d481bc836f06a40db41bb835206ea1ddc3ab07750f061d583c08feb0c148ab41d38356074a1e4c3ad0791075e0d581d683ab06ac0ea47018dd21c02383c6e90e0d1c0e37487028dff1ba437f47ef8dce45823f6c6e7231d1bde37386f687970eb41e546f98dce1be2382c6e90e091ebe1fb88148ebf1ebc3af47a18fee1e823eec7f70fe91f2e3fb87dc8f4f1fdc3e547478f4e1d1a3e0c7ef0f811f2640e87c88f8b20a43e2478f90521e3a2f5c8350bd51c9e41a87268f8f20d43e3479590821e523e8c8210fa11d264178748801720b400545eb901217aa2b4c7ff0ad11fae3fe85688f471fec2b444fd8fd613f23d0c7ed09f90cee3d1833a8e4f1e8419d400b8e4e002a8dec5a32539468e2be86188acb01542b251a180ca4a128afc05b2581125e1f68496837316540dc5153876e48728a3c6ed23453f5e02d92309fab0e248bf43a98dda0ea2085c18f02151a3e377868e841b06c4106470f8dda1c3a388c6ed0e211c4e3768712839f06b40e745f38de217ca1ecc3b307b10a4e0d9829289030edc2404fd386e2454a3b7c5490edd095e2e782569fa3) (ReplayFast.packedGroup 6 0x7b48268fdd20fa4d1c01891f303763b5c107829f01023d6401f90bb24674dc48fc512d8b7e075a894d34701c2486a88ec56103ad1de605a81330ef23a92889c133016a3a948898779809e1de2889c133016a1de475293751d4a44741f785b124664c927d5c05f26413e8e01880e124364d5277ec0df00f53ad62d9804d25060764142833b870209543c1833a9b9f16cc2c886630bb51fee23293448ef3113c87040b381661422317c8050bb50b6602080fc85af121c9614211892a0b3496041338c5e1de47528efd009242ec019934f00ee1cf48a7912d200a04cc7ee81ef26e504ce75290bb00661de477e8049269e01dc39f919f0c5e04cc3fd8181222614249bf817b1f46054c18191bb021a44b48028dcf23e606ec1b3904d04223ad416b82d90f3e1e2c15347fb8ef23a9477e8049217600cc9a780770e7a453c896900526ae18bc3bc8ea51dfa012485d8033269e01dc39f91bb233e04cc89690050ac216cc8fc911d084607bc7ee91f3041e41349a38ed7007e3eac00f80fb014d18be83e8ea5225a401431781730ff644a47d182d1138d44a631793870ff73a9483e81730ef23bf4024912d200a0b3475a904c8c5f41f43bc8ea51dfa012485d8033269e01dc39e914f225a40148948fa305fa1fec168862f21c244740c5840714e144a63bc8ea51dfa012485d8033269e01dc39f919f026604040be91130a1244a49bf937b02664e140945387826604043bc8ea51dfa012485d8033269e01dc39e91f7225a40140a3814b00ca125487085bf07914dee9bf87791d4a3bf402490bb00664d3c03b873f237604cc14a937aa70b3a9485d80330ef23bf4024934f00ee1cfc8cf91f9237604cc021803f1fba3b5c04991f2a6ff1de47528efd009242ec019934f00ee1cf48a7912d200a15849ab537b83760afc7ee47799d4a42ec1fa9100849b164401885b300921cfc39e91bb229e1fdc0dd8809250607641428367049209343cf877904414dce88e880920994b6e14a8181024918b601783f9266904ce7ac8ea50c5a41f40b7912d200a00bc77e80492202035c039873d229e4d5c77e8ea5009244b48028f59005e18b483e816f2202035c03981331f461cfc8cf85610b7e16cc870911d0e9a444c1ff92da82671cf495082d102654d5e95e904ca5970a7c0db462d9eb218b488e92cb20994d3e9bd8efca68b09f48fc52cba25a4014752802f1dfa012406a87b30eea0bfc96580768c5b3a94017912d200a3bf4024862d26ae43842df904d01aa4af43ba82ff269e01da316cea5005e3bf402493450c5a01ca9a2d12d200a3a940f78fdd005e3bf4024873f0e7a467c8a7904d01aa4af49a885610b7e44a4870859f268a444c9b9937ea68b02d42039344a6ff3a9401792daa6f7034c752536d8eea0f6c17f8076a5b74cd485d512da5b64474896937aa6a3166415180730eca06ea896d12d1d4a3bf482693511fba4db47d18163270a0a5414f81251eb14db675281731d4a41349a88fdd1dfa03548969385052a0a7c7ac810126563b5c11b821301ee255a7d5c59b1f554d4696d81eb223944b685d92db223a3a9477e904d01aa0124896912926f63a94019936d0e7e46ec9b3937ea25b3a940198efd0092413406a8153016a173489692db223a4e1c03a873f237607ac7ee859b268e3b5c96d911d26a23a940198efd0092413406a8153016a173489692db223a4e1c03a873f2376467c8fc842325b644740f58fdd23e64e2610780fb01514e1e2cf83db0bcd4e16752803101aa0124039873f237606ec2cd90baa6a3166c9bf532b807e04a296dd2db21c24d447528efd0092413406a90bb006601dc88086630b1e1cfc8cf91f9084a0efc29387410fa244b46e78475099e1f9407d89ad079a26ea3f2c53908f21f9296dd0bb0b623a941f7904d1dfa035496d512d9d4a3bf482680d5009244b499553558b224d1a896c64f1d4a42ec1fd80330b1e01dc39f874105fe467c8dd87d1100a0efc93285b121c202d489691012176163c75283fb26aa3f740f4907d0dba1b6488991290c9e18f431c84751f9e152c94b862127071c8c9c0c38722754d5675290bb006606ec14a86990c4244a2995c0b5223a19cc89641358b2204d2893c03300f1158e2c885ad0cb24c049a340cb805a012406540b5a656158c76b9127016a44742d691010cae4a1c85d535381be01da94ac04b005a4a5209ac13500ed4d469658ea4a6573a9405a92cb22394ca625384a10a35158e05a911d1d4a158c965c4012201046e08d81ba8ac7449c05a911d0b5a3a942b18fdd0b224ca482686590bb6201417f92caa65302d488e85631fba164489385ad26564ca417f880526a6176a995c15326a24384752804b009a3e8c802817502e6444c83e84ad263d4ca69c093259d4a4d5403b4563a7023a949928efd0092158c03b862d81aa41322b1d3251dfa449c05a911d0b5a1cf417f8811100a413432c85db0ac618b2992d32926a243840409381209a449c05a911d2202195c03085ad1d4a03bc33b89ad079a4cac40282ff00ee01ec025804d02a63e8c9929004a6534ca47ac9127016a44742d68ea50192440432b8169270601ea994c041035a4e049a890e10766449c05a911d0b5a3a949c28efd0102018401481011f46012c9aa807705fe20149945355a6aa44029c2d381209a3a940249127016a)))) (q (q (ReplayFast.packedGroup 6 0x89419c819305514bb654d814f15020dcc52f86970a6e28ec3f788390e6a20dc399833d0bfa199c33686230aa21b7c35392eca83b20e43be9404a80f189c129540583fe09b41105159a226272a0a7c14f22b14f7e300852d0df54e4e29684f4913b105c21d414f829e2272548c32303e1127e31e80c108ad053e29b8a3b06c24f7c2998a910126147454d84f510761cdc0ca810d10721df441b873310621f843008a9327261a54a0284c109c2155c54a814f093e1b8c29e8397153a088435281ff149d053e355814f1539501629b8a3b06c24f7c2998a910126147454d84f510761cdc0ca810d15264b0452f939327c70ca40c653dfa4ee4e4c064853714760d849ef8a9d0a861c5c2ac8a9b1532130427082770bfa2a4c54a84790d2a14a49b9883710721f6c3be848d091204349f183030622297c0c98225036a166c1638779237a390a9f1c83d0f5a20e43be853714760d841cc83370326088224fc479278e127c181812d03054f7e1b0837f23b213845498a950a7a1aac381884322864dcc54d53c7898a1a54371539588f2131424f5391836a07d229bd391072a4e549c891590a6e0c8c1948a7127a2297c14293c690570a9c37187398e7220aa9e3ca910a5e14dc1818a9b0d2e501229bc53715354eee3ed848c810f107c04348a183c649ba29bd39106ca14dc4508a9326e220f43d6837715324eec9e38271149e06fc9f153bb86164eec53853c7873248041bf837b149e2a7453886ed19fa3eca450d3910a6e2a6452f8697062214c45498621023240549dc8271050a293c9ef8a708a6f14dc54d489d83422a5a29bd39122b24e44450889d03422a5ca0f8a5f0a6e2a4c34a9371106220dc8a08733278e2a749e787170982138454a814f0dc61b7c1cb830b0baa4164538867d0d6a1aec305c6110c16161a0a7c6a70d5e053c53853c78a0613fc28088a1113a0dfc9e3853d152a1384a0e87010c46115c05f94070512047499e541d89fe140435386ad28394f1e38193250d4e1aac5388a9509c24f1a29bca9326e220c48a0942509c22a5429b855b0e2e2a74a11c37f277f14f49df45378a6e150ca118a9ca84b4f3c2ac8a9d0a6e14fc1bf87030d562a52a0fd3910a620d9414a831122e61a5c41b883b0f1e1cdca0f82951526188408c82ab032a06d404482370c262a442149062a8471aaca10c37f0e05507e3109072a83b12e40a08a70a80f4f9407e5391a80e2a74540837527222a5c0cd89cb262a29c41c1853b0d5a1c0ca0dc84322865026a048a9aa62b0e1c98a5391a7222a6aa06c3870749502e19283a6a7232a04a06853106e2501c54e837528163f541cf9217149e4e341c38a990c4e29c435687011086450c37c85f52722027c996540b9502502ca0cc31f14e1505626a8a92a8170c0c5409407153a502ca0a89caa82f030412f5415a716504e1928a5ea82320f49b8538b8a624e2aa07c69727915036a038a9d150225d40cb89cb2817502c9d68a98a8170dd41958fd5073e293c9c683870c4e29c435687011086450ca04d3711525501e5408375280e4dd454b540795020e2c1ba819b0a4a272c1cf913b06060c8452f8a9b14e21a5c1429405a772500e08c8a92a8034d249928a708f8f206c33484f90f8e20629ffc31f073d4ff6142830927714fee3138820a7f306fc14482c0a7ef14ec99253f588f21314355848d0fae1c0a9f9c10d03054fae1bb93eaa7e301940c553ef8a6615629f2c09b27c94fb610080c10c960e4413253e383f64f8c0f853eb850e06fc16053bb850e4eea9f4c5c70bcd4f9e3138704a7cb025c01453e38b8e08042f3859d0469021e05d8086a7c306fc0f853df84020e340ed81f103f209840e191e0a2e345c437b53dd8e721f7a9edc28527b31a6c9dc51018a521b8c88086f6a7af17ec9eac39922b61be29e9d0bb085d4f4604f80fca79f1c5c2ae53cd8e6e4f2e95d8194a7930a149dcc36b27714f1e0a084b8a78b18f413053c383c602f412f53c18ebe1f7a9dfc6ab0e054ef641887eca7774ed40df81fb03e2171c9b753b9854e1e3c9dbc8370ded4ed60df82c2a7670dd49a753b18d321b8a9d7c1bf04694eb6195921697171a645c553ab8a0247629d4c4e123b14e9e29685fb274b0dc437c53a386563f529d0c05f005140162b79004a73f1194410539d90761f742a951fba64a1a54421914323f54e6e29487eca7330aec310481b90361c123e3c7c708654e5e38e9276a72b2a049c9c19913954e4654c85fb15214e3e2fe87ef24ea08729c6c385149d4e2e142836b0d2e1fb40889387a3160a9a9c2c84322861fb29bfc39f26f70d2411a537587161c6c1d253738a521a5437b53718d2a3f4a9afc6e326af1ccc422534f87120e929a3c38904c94d163588702a64b0e0c3568702a5870a143cf52c186ce149c049914982320652889c32b074d440639988368fcf1f9c42450e18d4e1c0a85dc7a7107541f641b87330dc941362d1869f200b15f430b4fdd812629127b4c1db04bd3d661c383210745382e7ac8f6900b601647054f699eb238bc02b8e109eb3012c026804f1ed13b5e2cd93469d4b012406a80728ef305bc9a1876500f504ce02e9148816b3a949ba8ed7016a04cc22790e11d4a44041f4877926bd3b5e05a8133089e4384752910107d21de4889873f0e7a467c8dd91f71fae48bc802856103d6) (ReplayFast.packedGroup 6 0x233ea2c946f031e0644467946b255a372465e824519d206bca308028a55b233ca378519031e143c0c8842b1b2e114412283b3255a3372a35d45f18315166a359459183151ae1098217197931166228247048633b2622c5190a1e141c28a8c29048a3112a32c34306aa08e428c85071a2a519460251cb86860d5411c85190a0e472c68a8c0528c651962208ca3043251bc2158d08a8c7301468a834306aa08e428c818f0a0e06440d68029088634041d9842d0b2600dc68288db011a518c8fc87b917921d1ca32546387c62f228e5c34306aa08e428c818f0696141c0c8946328d651dc12f9479035a00a422183b328f6300c5fd8c0b181e014c8e583e3176d51ee10b947b119d51e61a5834306aa08e4a31947704be51ac28c850728f2085c467844328f751bc2168cd5048630caa3ccc0317f630041218215119d51dea35834306aa08e428c8507088251dc10b94788e530f6c394547798261984a3b8c01042a51e6a2f946ea8ef113c6078c13031e06440d680291816517c1ee8937124e51d62f2840ca8e7487c03b546f831e064446c88db005151ae0c7819128d600a4a378d58a8e314642838440a8df0d0c1aa8239035a32f460c82130a32141c221946d11b151ae1a183550472518ca358c18a8db10a46c9546b99d20ecc6bb85bf1ab200dc5f380e107c6484aa31c18f032206bc01483b328c630646ac8d77006e518465e81eb17ce36d4070946987f6519e2d89212a8c335642cd8037076635dc5f383e328c151960278076a8c7141c28c844328c65172980d3010fed518e28385190886085446d945fa8be302c2138c12a8c3013c894545d8766517410b88db28bf10b42158d4ca8bb063c6058c0f1802164c0f481eb180e2edc60b803307f6013c32f85b10bb6201417f807902a605bc0918bfca8b7306c60c858b06860d5411c8c05031e0d2c0c88c0304c209144678215180206b40148c0b0766303c02d83e11039233e0c78191119e23340145459842a3002a2bc1db064607e24dac4cf13695156304860f0b0d514e103826486670ed421d42258aee15ac351421f844a0ccc10f54518a762a3aa27c19f12e5513684c8e8107c64312a25c3dd07ea393aa24c3f507e63a7aa23d0a31cda100485a544583b6098aa21c0bf07ae1152a20c56b0aea187c33b543f8a521a6c37d920d287150f69948452a877487c0ec543988f2131c24654378a921c42a17c36104d250ba8d4c5a323521862a1ac061097d07760ee81f084cf0c8c0f081f084c7099c1a48262a867030431e8264a86301841ec44f58a424e7427a542f83fe0882a16c717285318eca0c53038d7a4c0a590c31106162c82159c1db056609829d8c5a1039d4d5e381935706224ec2a0fc38f0d8d506e3559394a8330e4438947e38fc6450c9b852798a6649e2a0ac71d0ab9504e31181d107120982a04c5230fd92e2e34b8b8a812307fc1358090a80f1a6c153540388fa042aa00c54507ae1a829efc1db05f94eee13681ff0bfe024c110538da77620da981c14105f54a961c5839ea3570cac91c481b88c2206a8b5c389227545661b692c10d361d7c41e93de953b15dc9524a998a5a1be254bc6890901283e2678a0e94e30bac03191aa939747fc7e944f98dc64d5c38143a98e364c0a155c38727fd0aa62a483a8829f053c54082a915320aac18184f9280e272a27cc2ab06060aa454c814f150213e48b545378a6649da27cc2ab05522a6454d814f1502148c18183a70e322a7429d84f914be506ca0044f986061fb4184883114e245041c39315067e0d04a0a87030dfe4e34311942685570aa454c853714762a6c1b786e7029e2a0427c89cb28262a5c291832b22b21c6454e853b281220c441b883b22821e3c39b932514e20e1c1cf913b0682297c34b819f12ea5064a0182aaa83306d40f881db271a03f4a14808905370a6c0ca54158d4e1aac17d8141152945660a78a8109f245628c5d18b0549504e9d689ca89f30aa454c814f150213e4a03c19b22d7485c54b4a938c7210da415d3df230606523aec533260913e60a78a812832053c54082a91532505429b8a3b15360dbc3ae941309f21a5c142882a8ebb1a9c35786ad152a2a742a3838b0e321c42154c53714762a6c0a78a8105521d74a094a4f908a20dc99284f10df11d7618185fd06de1a5c37a88370f1e0cac18f89cb14e245ac27cc115152510ce21984f90aa50aa654d85371476053c54082a9073e0e241c3838b14e22a743ae884322861fba3aec6ad149d0aa61548a9d0a6e28ec54d87ef10721df4418878122820d0419e833f0bfa0dbca0f8a71280e0be43538a4f1ed20984060862312ea1c0413c808d0eb9293e527938d2857189c380540783a2076c527938d03fe09b4a035429a2821e7c38281ff0c46293ca13c1db04c1507e1548a9d029e2a0429b8a3b15361fbc41b87330f1e20c43ca837314be0dbc14283830d2e0c2435682a50dc20b740da85d503a207ca154c14f15020e9c29b8a3b15361fbc41b87330f1e0dcc52f836f0e362a5c0cd869713960aa41368a4f283e1754a128a71050a0c2415386e5021a13040c6542586820cf419f81db04c21c2417c541f83f207ec0ed81b514e24bb6142830905490aa60a78a81074e1c6c54b853714760dcc52f8a9b0d2e1fbc41c877d106e1e3c2fe836f25da17540fd81b5043a)) (q (ReplayFast.packedGroup 6 0x13c6058033193b472c9324c97805a519a538cc9717d61a8c32c8bd3176e29c45ed47bf8a32143c22840cf80fe033c3df4c9783722fdc3388bd3176e175435185190a0e2f6c21e8663085203a45c389b1081a113c07b4a71a46210a4074930c905f12ac40345d78bae06e436b86d1105d26d660f8cc91f46158c02780491ba6360c2278c4a905f358403e8d648baf06e436b86d10bae2fbc03e8bf28baf06e435186d10dae1b7426080331bb229c43d8919f229e47dc401825b0bae499433189b5193a20bc02792e3099a01e2417c82f1afd26d602681d704e601da2ebc6a303721b746ec8a71233e200c12d87b50fa21b4436b85d50b62175c4da482f8a1e14546bd8d831b0e33643848683105d26d635181b926a6521c64b8c9d089e03bc07b89b508e9325e26086710822377412b8c969bb31b4436b873f05fe467c402825b26a651fc3388ddd00fa3762a3fc0330b1e47e4211948f291a48c460e53539ba601f46e852e3809e0f2264ecc131b2e032c2278c38992f32749a98c2094e300cc3d7850914e251fc6034a71992e038477e807702a629c40268cf125c6314a538cc9701c201dc0278efd02ca054c0c78191035e07a45388c61008a524264bcbfd183a0aec092815302f601e40258bfe94e329c409282bb192d52461d98028a8e301ec77e9470a91f00cc96991f90846366ca46c5a300fa1d4c6e9548b8bda4892a43cd8300fa35fa3a2c18f02451a8e35187451a2206e43688d210dae52329a9c1651df91a8e3a28d110d462f242008d08a52b063c25681488d471d14688948725b64a540158d0d180a06e45e4948b26a6523c3518cfca5b7163c68046a38e7e46ec8cf802b2922348468092db0086315c16b8d1d0d060ae435152db8056328c02292db0375524617f88050b5e176c32786cb1a3a0d541a191bd0c42072c119548fa91e1b4c690548f8db2523603e8d1ca917063c027804d009634146678c7b095a054417a82eb1a421b4c67e5295a90e00ac6868745180a06e42c485a51a0201146888bc907f62f2465181fb03ea0604538812518f60a540dd876b05fe4a52936c18f0322160c93654878e8a06440c79487005252260d681af03e9521e68487451a22301428c85070766340421e83f30852233e20689268e8b301428c818f0a0e06443a288cf00523404684843d08522f2407180fd10b5233e0d6834306aa08cc2c08745259e06e42ce88cf0bca47d430d48cf8b3a233a967c18f03224b3aa41c3dd029d51a62ba861e8e8b1d146868d01180a2f241fc8d090852520c62b817128d24bfaa41c0e307f200ac0218ca325221ee43a38efd00ee054c0bc8165009a33f463d8a71199d51fe0ba8efc8e8b340401581b9180a0d541a1874500862f241198ca328fe3464a418d08a90b1cbc2b4548381c60fd49b292911a0a1ee43a6874718f6012c03b548187b6101c68293651a1151fe2ce85190a0e19bc2f6843d0c351d160dc859d0e8a19bc2f691f5008a51f60e0861a8e8b315c680802b180a34640228bc91a12038c1fa93651a0a101c3a281eb199d233e46785e6a8f71674a36c66f0bcd1d16026874d1416472463d84951a42055c07f947905b61d1409b546b831e0d2c1a8814902a205fc17c4fd787fe053a467c6751a4906e67eb81b91a01110e3b2807283733f5c6028d15119e164c21681b90432328c0218bc918ae110c68683f902e218b4a34c7b928c71d1c77e4443979200aca3291f90f621ee48a787470086315c5e4818f1dfa054c0ab816f18f633f4940814903d20b342568ccf22be34120dcc5070a32110c7eb8c051a2a10b4467834306aa08e40dc804328c607145685463a8c6315a0dccfd7180a3454467802b1792328c216859303721dac3db91f928cb0fd46844fd7a8ca2f9ca3288cf1ab2306401580e128fa32f40218fd71b6a0feca3594691aee113c6e486590b5a4a1c6c9546ba8ca233c6ac802b183251f465e80431fae36d41fd8c4301961cfc8cf92311b253f5e6ac947b1ab251f465e8c6b28d61cfc39e919f229e47dca40946d1aee3f5ca3f546da8da472405a81eb03de33a491d8d38a8db31ac6ac8da928da4bfaa40c04d28ff07ac674546b81c251aca3c80771b52323c027874d1aed51f676b876b0f6e51ec9488d92a8f70fd46c954798096055c039546b82e23bf41ff8d92a8cb0d0c1aa823928d62edc10b85190a0e11045ed842b01d25192a35d46b119e00ac609866101de302ca2f859307ea51de98691f8a8e303bc609546f8802113c6b9546b8a32141c22080e1042e0d0c1aa823928be519607e8986a8c704645735461a3f2517690c8076a8b72edc0748bdaa8b303bc0708c12a55b0bac94048f591ea3572639c18f02a605bc0ab8ca718e60bac0a351cb8ea201da47cc04d102523d61fa8d968f0b09142dc804d04fe1e140eb48f388023532467c34306aa08e428c818f0696141c0c891cb119e06b40da94630052110c1d992ad11ea085ca2e8c1b1816303c601945b04c219541228c1711f217945db83e311e523d61d985070a32110c1aa834b183237246ac8d7728b209846748245012623d2a2cc5b7006e07ac5f38db501c20f8c02780770cb21d4493252ad86860d5411c88cf0322063c0d688870051233e8e5834306aa08e40c7834b03225194a38945928de233c13081af0052517c60c94611979) (q (ReplayFast.packedGroup 6 0xd2c5f58261048a324c585530d811603cc5dc805f178a2f24975804726122fac3e6d28711e60f6c3e65309848a4c2440947cd97b6022c0798bb900c22f5c5db92eb008e1f345e95287811603cc5dc806117ae017c5e285bf176e2f245f18bdb0cc60f9c9438bd281e7022c9868bd71792019c5e28243069602bc1aa825f01e54c360578bb281e702bc97580f312d94bae9758c0501be2f22975c0eb28b54a66a2789a4a45b15c42b98028a3c30f9c1f98d48a3970ecc2294ed787661142001c4290005371608a943e9b6730fc1218ce49aff327c1218c269a8b4acc22b4c7187ba35525d9c519078648b2597c35506960644063844f04c11d261f0814e8d470f0c3df461b87b623ca212d2b919a9022e0dc86a3084a186c045859d0a32141c21e87bf012b17b4337861680070f7401b84710f9a1f3c00187490129248e19481f091e7167433791e08e5701dc39f919f25d647e2087c0770e7e1cf48cf914f23f248ec2cb9486811714640c785070322305c5f18d8f1ae600b4a2c83e9075a013c5d988f3042632e40d6843d081a35544918927011600a40218c67021e1cfc03b410fa33e1cac08783ba91e7305c5f18d8f1ae651645d9804f07d200b428c818f0a0e06444798cb9035a10f42068d5515be249c01480430396319c5978111023201d490c83ba91e7013c1f4802d11e52ece2148d5491e74bac894461b8d4610945d98d8f0c3636e432d8be311e635540c8818f076606bc014802b182e363c60f8cb90086319c21483f528b207a469a816f1dad186e351842517662f8c6c78c170322063c1d988f3035e00a401581b90a32141c21e8d55183e32e42f685a50382186a60fc3f5183d186e30d86711b892ece47981ed0372167447985d317660f6c6bf8bb317ee35a41fa8da2984330846a883f51b1530861fc83ff1a992ece0c8818f076623cc0d780290d4606e40a784072532472c33a8c211a8a36cc0bc94710e7e2ecc8cf8da31ad23334214804325fe31c2968c17300f5472e28c8507087a23cc0dc83550686472a94cc5190a0e10f40dc88f306aa0d0c64991cb83d608cc30e4ed7a6f251c26eecc6502f231626ecc1410311366e1a5835123921d3417d4d7f8cea179a649c67517ed26ee03b921f102523ce4dd83b30a320d54287834b0a0e064421e8c9304c223cc22b4c9799ba0fd466a41e7809a079c4094c93837216741aa818f068606442f6866f0c3608cc0d691b0987b01eca3c817118ee1d346704c1f9dae465c94849bb884a1a8c60b8be31b1e33946aa8c1f1b720134070802d08520fd403b873f0e7a467c8a791f90ac21ffc4dd4c1f809a038401688130eea0bfc03b83f51aa930560c78043056e060409040cf980633b466c80cf1851302e0168033181530062db921297671cfc8dd8ed71ad12e168a881d694e300c40168c009377113c61f49b597ae0f845e94425884a1f963f28bdb07e62f4a479c0fd018d1f961fd88f28baf36b412d8d508ac7108c9684425970a1a8c53885d7037251642b18bb3182a304c3318d7f183e0f0c60085910062376439f874105fe467c3e888050bb616b42d78c1b136a12ac2278c0b08ea11c407b83bf0a3e10943f289ba8ac717542b18c1d881a053a2b1c5190a0e06440c78563087a06e42d281ad170a0ecc0148c1d0bda51f260ec5190a0e158c21e86a314e251645c285d70baa30743318c3d1aa210442148b86987b1a8c2eb8a7128b2158c60e8663239530de94a8c80983b362c6cb8d4d0cb24c322b1c6a314e251642eb8c970ac630746498c3c983b1a8c0028663183a51fc6604c1d8d4600142eb8cb514e2516464b85631bba1cfc8cf923119512e163518a710bae06e43279459183a00b45c28d9b28ce158e2ea85190a1e141c28a92991f46158c0268049009635ec66c8c37190a4c8417581fa9b3700b4a2c85d50a32141c21e840d1b36519c6a44d9b805a366c6b685b1009e32726cdc1ad031e06449188429250e1ee449385b10e8e00a40e28efd00862cbc0888c60970b29c40dc86a30bae30742ea8519031e141c0c883b31b36362c61e8cb5035a00a46a8843d0822010c918842918ca1ee45c2811328c530f67d18563009236b42278c3c9b3706e435185d714e230743278c931b364d4c660800528ff16b49438ca88017022c005535383721a8c53885d7183a366c327945923970ecc0c78191035a00a4021930d1aba31742d691cb0bb616349a98d60a6ab15f430f5353837201f46b286d31a4e0ae431051cb805a200c402919f05fe3bf4a3c8153252a472a986c3b3005a4d4c4018805233e0bfc98692311dfa51e40a99295190d4d4e12d93131b2d366e327945919260ecc01685ed0ce2172c6ee873f05fe467c4028ccd035a169498685871ad248c493282d70b5e366c3418d9ea61b063c0c881ad0052010c631923118b9472e6439231190137760168efd019601dc0a9804b252a3772649d3551f46158c3b5804900960bfc77e8153252a324c6eec44f18493076a2c864f182a35fc60f8c010b2200c46ec873f233e46ec0dd8c0b052a30040188591077e1a643108c1c9bb351c403b81530096376260fcd7f0766063c0c881ad0b4a00a4605802b00862ff460f947128f2054c6ecd29517fd307e39f82ff233e201416b825b24ca307460d85af0b6617b460f8c030d0648926bfcc0f0b62) (ReplayFast.packedGroup 6 0x33d43418586826b164439f91bb03761fdc1b382ff100a1cf48a78dcf026a4a0c5da865703fe093475a4ce99952328c64f858f0cc616cc2ed4c27982a30741d9800b031e064460f8c27084633a46c18d8700ee1cfc39e919f229e2ff48ee8ca919aa06b4404802900c230ca6c3c18f0322011c0268029035a327a6c1cc1d0766307c9c84ce98322032407780a314e2465c5fe4c27983a0ecc60f800b01a206440558c17845e07d260acc1d0766002c068802b006600c40178c1f195231742d2822f039e0adc0fc4c13884637246a64bfd884634248ee8d0094e30344107822f0fee328a4ddc20f015526b6682921310c300cc680407f8056484a005c08b00fe36cc02f800b184e21846018cd919da4d9466e4861811636cc02f800b00fe309c4308c0b0b66022c02392eb00ee1cf48a79283135a09149098d04935b16cc97592131af52186045804725d6344460b8ce51b7200b44dd400b811636cc02f807f25d633a40058d73182e339401692b8801701fc6d98ce90116011c00692eb00161dd417f807700f600b401781530e8a2ff2005c07f1b6633a4975800b0b62302c909400b80fe36cc5388ce900160344045805d00be336464292931b06172468a8d868017022c02e805f008e08fc05e800b1ae633646da92828017022c02392eb075a002c60b8ce5005a16fc9ad400b8116011c9758c131b6a4a0c6678c0318ee3e8c331802d193e21844d6807703f2103c39e8741182a1e1c629827f01fe002a6dac08b008e4bac3ba82ff00ee01ec0168db49827304c66e802d28e64a0a674d3211b1e0fbc6b64a7181a219c40458db300ba017c03f804725d6361c674802d005e29c460b8bff18062ff41f785b12442301c60a91e9881e053a674d2eb011601fc6d9805f01a219c46c391e919d24ae467251e98b620fbc97592129b93163c8fc4db380fe4c6268ac5ed0e1219c43264c27984e0fbc674c3e91b1d309e6b984011ad915966138565198101fe045806700fe07d2624c5b91026075c1278c2a81633394676825b19a901fe045806703f20184032804725d63724624807f187e100461c407f8fca305c6458db31b1e00b403f83ff0162369c39e8c1528f2319a624c06100ce011c6248c17187e36cc68a4c49808e019c0328061019614642878c4908ad032e61c8c1319ba032c03f824319d1312600d80d10bda169400e85cb0b0e01840328067008e198c8f48c29184a2fec2d9802d00ee1cf417f914f100a4a4c2ed8c4b0b1a1a0c62451e980ca019c065873f0e7a467c8a787b3180648c466a40cb80f6032c6da4dc9811601846158d11180a342420080cb0e7e467c9188d00819f033c667406987a201a26dac15d17fd31c66388d8e9b53226c0d088b89b27315c2428d00976f067c5db4c7198e235ca6bbd24712a935660c78191245934e61ed807682371664151811a9a2b032c03f8ce981621cf2416c5bd105932f6121816305a23a9490f81d2991f0fec0a74c6ba2a247ca068c0d11b2530661f1922e8c3709f49b441b987c6053a068c61b0372034460c8355068608d407d8c42983f063c0c881af00ce00a25f3c59b007a486c8f94b85970a47ca30dcd150372034460c851906aa0d0c2838191046a186c21d80aa8c37186c0dc8cbd01a230641aa8343046a310c5f380c9007e356463583f50b3605a40a7807b0e7e0bfc8cf88050c5a36a42038db5089e096c6e4461b837232f40688c1906aa0d0c11a8c4317ce032430d818f032235dc1f4814f183e33a40d7805f005200fc6ac840d18d6166c3bc81ed1a71307e0688c1906aa06e41a18235183e310e28c8507087602a260fc1b9197a03245f3803107d24ae230dc5070322005419980aa8373034460c8519031e141c0c881ad008206e46748c1f0c3600a46ac843b0766490c6bb80c917ce00cc95c461b991e011c60f81b901a2306402085190a0e10ec92180c91a2a310c5f3861b029e07bc2064c43991e35dc60f81b919d201749118c42991f011c60f81b919d201840328be71886323c06b8d5900663454121921500ee36d439e914f03a60b440f78d3883732f9c98585190a1e47a40dc537982c601ea0dcc0d118320644020818f035a00a41d9814f03d61032068c08901a2310c60f81b926f1307e9858be68373307c5f380e301a2310c04493a51b6a06e402681d100c201740f7861aa74b2f9c071802d009a01dc39f919f246235629bccce900be022a60fccbd1ab22f9c0168c1f1a29477e026807681a32f9c05785190112143c06891df01150346068930b87ea3562068c07f01a2012467480cb0e7a02c41218d1481634c2c0584135880216cc09a535384862632990c3e928dd4a662c585da993b1f9464e8d4c976f2edc94c530d9a12365c4098cdca50f14c49d24c9382ba079a5dbc1a112f9186e6748c8f1aee34e46c985bf07d24882079c08b179203cc5dc805f250e0d0c1aa861b0472011c9758be7176e085c649930d176e2f9c10b85190a0e2f6c220866108562baa986c67317ed324e5e28bc917d61f3632a93088c372f243e6861b17d6196c5ed461b8bda4a1c3e6864f0b3a022c0798bb906aa0d0c30d81ef0466186230dc05d177a017c5e2806117ae2f3c168861b255d1f36943808b01e62ee402f8bc500ba2ef45db8bc906960d449868213178207bc5e782f705a21f345e28bc906aa))))) (q (q (q (ReplayFast.packedGroup 6 0x333c1a5835123921d342038d21060231ec16d890a80d701ac6809465001a022c01f806b18ae01046518d010056002c09b8d05049a07b467e933b026a3434025874d18f5093603581371a0a00340458d010082328c2cd803f18ae00ac00580d1199e342402680b11a324d746158b2f019201dc39f814f233e101c3168d0c81630034058808a826f003404580d1001602c435141358f5e05bc945876a80d701ac006808b01a2002c05887be80ff16fc8c7406b801a022c01f802b0016034428c850f0b8a01ac0e8807f0e9a101ca3d8457165e03240a788f523ca079a03fc04d0b8a010401f802b0026003400a80d10b3a308403f8135189e318c077807717ce1cfc39e820f233e453c9b4881308464acc637413598420134020802b01a204d439f873d233e453c409813701de093431691f9196a36b42118be7041e4aca126c04101a2166c0588cc0826f001491a8d8a826b01dc65880ef1b1502c62ce85ed0cde185c050861880ff308402680d118ba32a46a68d51016203bc65881e726a21cf46ae8d61229e17b42c386831aca16f43ff844f186501ae09a806b001600340458041007e01fc12680ef03da04da126c00b001a022c020806b026a01fc015824d03da25640b8807b0e7e467c8dd8bfd1a4e48d46534bfd801a022c01f804106860d44160802b01a22ff465482d725fe33142118ccd0cea41325fec0d10f5e4b2c9b3820f1ac235a45dac675237925666a88cb51a6620be2cd87788f5f166c9a142818232044c4ac424d80160034045806b026a00fc03f8c65049a07b462c424d801a022c020803f189e31742cd8c630056002c068817900f61cfc3a0919f23761f449b491f30846083c9598c6f0cb64c4209bcd4d18c60014697933b1b1504d6035800b001a022c020803f005633546298c9f0b3633740778c3d0e7e467c99a8ce100ff101c0a7406b801600340458041007e01fc0358c97001600340458041007e00ac1fa8c2118c600143a681ed0b36321c69794790eca4d0a035c3f519ba318c035807107ea0f6c5058495184200148e4874d0b36367c64380ff03da34bc9a182d50ec64a8409b407f801a022c01f8c5d19aa02c403f80ef1a9902c60b880b11aa101fe006808b007e317400583db00563084505849523921d346b28c81009651e407f873d254204dc0f682d51a4d002e00587e500fd02c60a98157186d01fe0058d5507ea363a005c0b11a220a0467287af1ae6002c07585bf00fd002e058828119ca01340058d111aaa00cc0688135049a01dc65c873f0b4a08bc0e7919f03f20adc15c8c6705ae36f23d7c0b105023394026800b1a22355401980d103221ebc0068061026a093461f807719721cfc39e822f233e453c05592bd08464aa23d7c3b30162002c0c781910f5e32e4404c1ad008200a23d7c00b050202c46728d11009a3554019813500ee1cf48a788131b721cfc8cf8be726d2083c21192d501510a06058800b1a22355460e83b3183e00fc0208c671972166c09a8779050234d40258c8b255a054c0bf807b1b4e1cfc8cf862c850302c40058d55183a0ecc60f80411972166c01f8c67006601dc39f919f23760b5c0dd8a711b7909366aa859b0066064409a807717ce1cfc107919f246504d60778d8e816304d405880331a9902c609a8d4d026a307412680b1008e0184684828119b902c61268135183a02c466e804d1a12113c140cc3901aa51cc40440b1849a163c09a8c1d1a120a0462287af009202c406a807681631cf417f914f100a4a0c05847af9852365c026881c85032cbc6cb80c90b5a196466e804d1939093609a8c1d001609343d780c90766307c02082811006467c8dd8c130152083c3fb80048f5f113c68485d781aa30e2126c00b183a0ecc60f803f026a318c60e83b3183e002c01f80410b1e312c09a824d0e7e467c8dd8c130502113c00293890fed0a066cb825b1a1109360b4807a826b30740058c15184e003401f8041026a09345da866317fa113c611858f1896096c9328cc118de16bc3bc8dd31a7a0bb492d823f0bae1ed43dc87870e8e1cbc140807b03760e540a991b68baf096c16b87af1ba220bc2eb4c4b801a200c402919f23760bfc1df807700f6012c0a98c4b189a4ab494a8ddc989733d46394c23995231742c88d5d0b5a176c401880523760bfc8eb807b28f2349c0a992ad19012ff6331824d008200fc1d980d1184632a462e8c330b22012403b873f05fe46ec40281bb0bb60a8c2d785ad1ac235945fe8d5c9847198c1268041007e0ecc0688c4b23ba108c07d80a9041e308c39f82ff237620143fb825b24ca313c2d782d719d1308e03b807b009205a46114c4b8f72467c3a3880300ee01ec93280490096054c2d78c2518960bd49404cf5822a06ea674ccc1199233145fec5ed0d06168c9124bb5984e4b6c00580411946340460e8c15049a00fc62b816900f61cfc8cf91bb05ae06ec68e8a71852a1882126c0c901de035c6808c2b089e34642d6865724ca200c8cf91bb17fa29c40544135984e003460e8135019203bc06b8b2f185504d60058c27007e003460a8c1d026a01dc03d804d0096054c6298c77252a05c467041358016309c020803f0026305460e808905fe2014674824d009a04d2126c2ff100a1cfc8cf83b301a2333c66a80b118a6198c2f685cb05ae499467885af0b46) (ReplayFast.packedGroup 6 0x35b41f08d4c81ef03dc0058be280ff016c03f424d807a218209bc2d705464ce209ac40d01ef034428c850f01ee19bc22840f7801604d45e98bd717920f6c068859d026e2f1407b85ed049a07bc5e0803d25be1d8c3d8810f0ac64da2126c0d10bda002c079859d03e208bc30c4137801604d45e980f307b603440f581ed026e01f45e78bc1007a063c1a1835105862fbc9b3876b0f6e0b5c9958bba826f07b40058bd301a207ac5e083db0b3a04dc5fb824d0f721cbc087820f1769093601e936908464b5a09bcbcf17e61b3c5f7413581a223cc3df410f807a166c8f940f797ae2f6c5f58bd3178a0f7499340958322028c035c6130149002e068800b012a0f6c479806b0f7d033e212845680d702541d9806b183e04d41aa818f069606440678061089e325c47a802904c2091444440cf812a0f6c068800b0b8a1674a3685190a1e115a065c15d190d025606580cf0016025408781eb195a04d40358d49035e35b4077818f06860d2c0c8859b01ee011c0258029190a07b41cf8d2b029e0e5c0b98779081621ec0be8c60821f04d406780cb1ada03bc04a806b01a2002c0c88cd9009a04dc1178d4903de02ac0198d2b0846043a09bc0cb019e336402681351ada03bc04a806b195a352407bc03100ee1cfc8cf819117ce09349b440cb812a04d4035800b031e143c28381910766307c284802901962cbc064856501ee35340a78407087a354207bc3b3183e06440c78029035a03dc01980770e7a453c409844f026d03de07b8cd48acb143c283804d0096337463b874d19c210f62ac85511169032e1d9806b183e032c02680491851032e1a583b300d6307c1aa825f026a10f40c8818f0a1200a40d6926d012a002c06880cb0cde15946198cd51952090c01888f100ee0f3439e8d69229e18ac95e85bd1ac915960d683b300d6307c09a803300ee1cfc39e919f229e03dc2b2842326d247e46bf911c8acb01ac1d98c1f001603440d680f7006601dc39e914f0b8a04d42ce81910156083c2f38be7079a35fc0eb81d30b7a0b343638cc881ef064464f80f7049a2f9a284c095001603441d9806b183e04d40c8804700ca018421e8425188a032c11781ef0156108c2b2803300ee1cfc39e919f229e47e42848561176a075c67c4565990233546ae8d270b724882284c03323f215842cb81d719e110962e2859d0cde0f442f340cb887a04dc0658d4d261a00cca394137832233046ae803117ce01dc107873f0156467c9b540cb8322196c065820f0156108c07b881326961dca07bcc9f19aa00c4a2e936881974c2464f8be719a90256068800b0a32143c04591f5012a018406592271a89025609a80cf01164bac8fa804701a2002c2ce8c0f005a01dc39e914f2632017c66c8813012a35ea065c06b026a033c04592eb019647d4023801d00160d541a58c1f00ca018412f80f7181607bc09b8c0317fe2fec65e8c06826f04dc66a842912ed04de28481371902109461245099a4e30bc212c42926a504de1a5835106060b4465e82f7186610a44ce40cb808e00746b68c1f00ca018406540cf819e302c0678031006632a4068800b00d6033c0178033009e0f0c09a818f032206b411781eb03de028c0648c5d19aa349c2df9223244230cc640805d0052053c0b9840b02fa21ca067c6a3019e0f0c09a80d10016167428785ed0cde185c30c8423041e08bc04f81370d42142421280ef19ba186c6a64425809e2f9c21245098322097402f80c6887b03bc2eb4137809e001465480ef0e55033e068800b019e16742f6866f23ea185a067c04f25d601dc39e91f7229e04d40058137019e484c2b085b7183644a40f58564826f4bac045805f026d033e1e180cf188a44b209bd2b9242616dc67641358a12342403581351a0a04dc0058d01006610f42e18745259d10f621e800b1a0200cc09a8d05026e1464287862d106a114400d801d01a216742f6866f0b0e1a0c30b86191a3a108c107822f0b2e328c430d1f9232e47ca41ac62d087a3404019806b026a341409b804f0a32143c936886100ee1cf48a791f7106a333c229813501a2341409b8861121634642db89ac9217097468a8d2490c33424682804f0a32143c06480d71856498c228823f04ba01fc667462d826a14642878451026a341402781370c5a342468080330e8a218469085bb087a484c06480d71856097493148619a4216ec0c78ccf0ffa31eca35849509c60f240a387c3059a1ddc8af47459a421d1406b8c2b00be017466787fd18f51d169648d20887b002c3168d010066342406881351a0a04dc027859d0a320d541a1850701164bac602843d003a006c03b948108521cfc39e8d19233e453c2f685c1256647e42c382330b2e07bc0f58d1d19fa333c341923b1a4118b609a840a8a1304d4682814f026f0fa46844135826a51946804135826a018461583b300d6307c667800b01a204dc686840711e63464430935d1a1104de09a806518f605941d9806b183e0184667804d00161714068886100f2340439f873d233e453c2848c491a3a346433783d126dd04d61d9806b183e333c026800b031e0644045802910c206b46808ca30b36519409a8d0d026e31ec0b280790e7e467c8dd936923e6093621189ba826f06b40f88d0d1a12143c283813702f6364c2ac8551127904de686874518ae364c0b8887e826b)) (q (ReplayFast.packedGroup 6 0x32c62788704995b0e2c38c83a099530e145604ca78e3230da651c4f70fb21232167c5c1059d1f1e2328273070a189c3e34c9fa4c6003492248a1827a2282158c34f056208d264ec6ad0dc531361c08c4c992f044ca1c4c8b802a009c0914c878a921c4c388863f083132160f98675074d320638f83a696bb1aac5ae4c7b87c239ba035c06b046531de41891410e5507361bb81cc859f170c38a4249859e0922639c3cd18e3151422841cd839a167c1614c6f821a0b02633c5c30d8531963af94109893188c624466b88d6176433547a5870a4efa124c38105a609243d24c638b922a7436147fb8b3600f43fd4c618a8a0e3c35e8c4e98bb1ab43804c59851204041604c5786ca1bda629c6bd0e29313e31c8714989b1ab4a15424b84961c02625c5d90dc931263538714988b107431f85f2987f138c61ec3cd081530e60e282c6986f18e46114c33823e0b0225dc3cd08a90f4e09f83d3097530be1dc8430985706d4163441b8366106a614c42d20b9309e2fe81ff04393096a18845698471524389424b8672092c16e40c3818a030a610c4e30315307e260818a9837072c08f82c698331a5426a9100982b072c9224c138d3a0b0a607c69d05892f062f28bc09817169c34e4c07890e4a12602c37d14a9300e1858a7897ff0d3c1a08355016d2ff61a7834105852fee08e8028978b0a2c3474ae98bfa2ba220dc2890051106635d8bc4841b106420d820c97ef141c28c8c43088102de8bd80b706b52fce1bd8a7897df01049384beb837e07d25f3d1d524c645ba5f1c56f0ad61b1a5efc35b22f608142c34bd7876a3b5a5e7d15103752f262a4870e855b0ab41ad46478c8e161a5e2c6b50b0d2f060ed81f8977b08149b14bbb8efa50ba5dcc5fb08ca459454cc5fb15312ede0e381fa976b188c12942af855e08ea318c6310c6a161a5d9c77d04412e860df81fa9713151422b4637840208d2319c6330c6e161a3fdc46b0ff52cbe1b8938e94e300e49a842e387c20b8a508c5b3253127b629d91fa93770f9c4f649b58b624d322ebc38527cd166629c85d6819f16640674425884a31c24d6c04f183126761c7930293230dac6e2495986ee4ed201ac035252124f601e932e9217135c50846eb80a64af22f5c6eb0bd51cae1c1872a91eb150497448f38a663c3243dc54b176d218601e936890ab172468a483580b644b2404c06525291f961fc92d285af00ec16b47bf86ca4572234c5a508d11de60338ee08e8b076c937472b8a7a4d12351c543071e1c42258c5cf09620f62316c7250d4918ae1a4833d0469186e13892008baf130c8b34565871a3da22b1c34f067e4eba2a8c26104ca02049d0450f86ca4dca284c05f24b5126622b926300c21142234c041045e073a171c0330b1e16c417180790e7e1cf48cf91f7077e131497142e38b6200cc2c784d5099a4a8c1df42e185c60cd41704009807e002499541d7809a4a0a09ac18f03222022079c4ab0d8903762d192d68163019412b80b0819f0a8c0dd40b1895a51aa04ace2503ad015602e81508017034428c8355031e143c1a58191001602545e48bdf08d22ee45ed8055026a2f5c1d98bd307e203cc5e2825f048602c406e88f1019e00a206ec00b026a2f5c02a80d108d203cc5e48bb9178a090c05883b317b603741e8834b06aa097c0c78191005203ec42a40b18a32143c058845681e702540058bdf17b60154079813517ae2f4c1f883b30a1104d62348bb280ab002c5ed8469177202545ef8bc917c6198c1fe813517ae01542d8922f25ce2f4a09ac09500162f7c5ed8be307fa2f242348bb9076604d460f8bc5242a2f4a09acbdf17b62f8c1fe8bc90cc603cc006803f17a610445dd9215026a12145e28b89250a16bc2d68bf317d618f4176925a88d3002c234806117ae02545ef805d177a017c5e285bf008e2f240688bdb07ca4c9c24c87fd17d61f0c5f987770b9244b411f8d1517ed11a604a800b17be0344287850717b615645e983f1029e102c23484108a13307c0f581ed007e2f045e7933b177511a61d98bdf17a60fc40a78551031e06442f28469116a00a2234cbd317be2f24079803f01622eec5f584850cb62e821a8c32b03e109362cd824c83ab2edc45a4137813e185a07bc3f3029d025607b83b3001603440798bc9012a0f6c2038bdb17c62f4c331858f03aa307c015803f00822eec5e0813717de168c1a884691006096c2ed8beb0b5e17b4912868317e511a68cf91bb23ba043c211820f01510d46005809507b603dc5e9840717c6163c1d981d5183e00ac079803f177601045e0813717de2f241a88beb04b610f640191bb14e206ea1a8d2d501ed07565e9840717c6163c5e48bdb0cc60f6c5e285b3242a49945dc8801229e113c0308bc50b660f6c5e4818f17d62074122805703aa0f348ab8bbc812b03dc005843d17c61d3404a8bc906960d442348061089e47245f580c10a1207b417d8fce8a132fcc5de834b06a22f14180824505b6292a234c00b01a210f45f185190a1e23cc22b443d8fca053a04ac14f0016034407b80950fca2f8a04ac0f30b3a171421e80950bcd10f6079800d11e600fc0208a0b23922fcc5e08bbb0e9a2ef428c83430a1e0d445ed8457165e07b45e78d9b0582056416a829f132227d423484e1164504d6079804103f503de005813501ee26d40a74425a3c2) (q (ReplayFast.packedGroup 6 0xe244d4805f235e1774a2049a98a9613bc07289ab13524c2c83690eb1cfe425c7fb817325951a1e3439270a53717748d752838b464a6c30f4ebb8d0e497a4d4d031203e4a0c71f8ebb0852038c4d45233864a06926f0c5e5081a17942a58de110f547be1c383891f9d378619281f906e6104494b934923563f3a49ac54b0abe066c4aa42b186ee0ac227ac5210a3e24d2073c9830a7625dc919896b09ea2602072c0e523de039c0788de0a62315bc9aa530d884e164ca3b530b81e248ce919897912e2260c4bb898113db18044f65303878e12d296dc1ad25b54bfe5b280aaa5eb027401452eb850e0e3c17b52c98ae6160430f428985124cf295ec56b28d148b60d0922c801f003c00680c697bf0ddc5ef42b58e3218e42a492c917ae0ad420b92e9093e114405f80bb25d64af497a92cf24db0ca493681f1035a2fea97ac0fd25914bae96485490c720ad497480bb017e105c228849f17ae152c2f280fd013a104494b832903f207cc7e78bfb005204e40c15235831a062c08e8150985330a483742b5a59203ec2a4863925922f5c38c854b017e02ec91a92cf01fa0ca497581af17f6063415a818309ce1c5409d8347067a2d940144bfb807e2fea95ed2bd1f9d4bae8db892301554b6e0d781f0a46b4b2405d854b0bca48d496d832903f62e840e292e7815603f296dd29708194b5e86190e707de39fa969c1a115054b3e0d0819b13914b2e01981e69dc30e3c35a8ee0808b047c0224a1f89b2287a964c71910f5287e2648a1e856b06340c184af09cd0ab615a82aca5871bb414392f4a57b18e42a48c61071e0f6435d8714a553158c1948958a54719d421f52a187b215dc2405299823a047c06152958d2a272a949c5e50ced4a4619481a4a51f06340c184ad09cd26ae26784d713551a1e5b28cf10d0e168c2cf8676a51715dc2b5869c982706b40d98c12a50b136426789ce924706fc4914c138b0a15cc6095283a06238fc1fa901ea4db0ca40c681f90e9a060a91ac5e5082148ce4b58463147948c675d82191f6941e61ec8450a01f229c443939311893f9e8078fe7048a41e2916c4c9150d06962a5812b12aa06944b94a1f899e287a4adc30b12b5303e66e8c0ea44f0c344cd466d88ba19b28a6c37f229a4efa911c37f158133560498cd4a4430c841d3521f86060e9a90aca67074e0c0c18f832b2429486e2eb9181153148564e98a7927162afa697c6971a5d484e0ed9416a41318847e69056a3f717640a750118b4e1a7a7e6cfcd20222d027e6c6971f9947d618f8325052501568eb8054a3cb197481e4de585de0cb2072d1ef1bca039471e51e18716365a8ebc01f0032031a8eac547283146de19481c503e145261b4852b22912eb65d693bca31f463c8d6475582721d528d6c19d151146a68a6872aa32f456c900518fa226157a14cd275043d0a5e14b82990329459e03191ac8deb17f437a516586be0a9a8aec5fd0f7d455e9cd8aeea2a30d9437c512d884e2e1a5d6c36b04952e569c3829c972711ec28d477b88fa042c1a9851a8e4f173c90446f58d2e1bd214ec36b0df508763bd8727053a087257bd18d0bda369a574cae9172a2be42ff8bac95d32bdc2fd8ae895ef2e4c57b4f6983823da2894c1070a35447611985ed0b4a185a880c38f0a923e8c31f8714a1771abc26286e2a09b0e0496150118d322e8a7e6c69516793e8e2a485870832191438a4f69814208ca591cf6916462caa7b4c31106122d2a770c28f05f13b5e14282a49d6b13fc7e64e2583b60e348c44ddd88fe1a3a6e9c6ef05220d6a6e8c01f002202926e7c01f0149045634d8529022a4ee26e2c6230dfd36f638f93b284970a141254db9879a103a6dac36b153136ce8c1939a9b5b07040fd41f3835a06bc0f94da78ad619326cfc37527fd366e14682fa9b2f0dd41d2424b8dd21ab41254d93a2824efa6c3c5e50cf9314e1c78c529b07046434c82a69aff17142c34d7b88f2122a591c30b16450a6614f8299251e086a6b9c03f1f924caa14bc367052d3596a12839e9ac30984191834f0e891d6e31e94448eab0a343a242978eaa1d6c3cf877d052d209e80a91a920210ce641b8313104d0a5e19c82970435357641891729aab45cc6a8d181277d35362d082369a930464a034d458a6204649ec4d3d850a210c422878d0f2e1ccc15382df02b61b8a69ac1b50bea08d2699c59f0d3d34be29893b89753008400980a496cb010401f82c096bb2ea45ae8b6497531ab43578ba88c8f19043234bcf8b362f3a695c5e503f508861b082209a4f00340914d25858a010c1614d21804600540514c33838a30ca68cc3db10c1345621890bb2725344631e92e8972718045c94d0d8afa15d43634d098bfa3352682c5a30c3134060d881af04c133f62a38714844749d411146498b4a1862321c6430c92161a67cc5750c3133c601f8041058d2e7626a8b9c99db179433d4ce98fce1272672c47d0a352ed60e88bb499c346043d24cdd8582169c162414d80ca053266cc4fb091133561b7822124ea1bea667c30d1831333629685fb0df510be24484fb085d0836106835a8f8f14bc04787c6999316948c64cb199621be261cc11f1871331602e814684970e048a0879504961e7a653c38b194d33062e391ae985704346154cbda4c600349384cb9884e218265ac3850c4e0952336c5d90cd9) (ReplayFast.packedGroup 6 0xd4c1a682f70a1a144c0fc8c670d6216ac2ee85c10b8a12fc02c8c9b1bbd0166705834d06a60bdc63f805906ae0d3413086ed1a0e336c6be82d3048a2c2202cc357069a0984376805918f233bc16a849b16122d843138b5e80b31bb491d82d30eea1f0402c8c951612091463e4b0996121aac5864c7f86ae0d34130835305ee33fc6698c7f1a5a34fc16d849b27051ff66b583e317f11ac60d68353069a0bdc0fc85a118ce1bc4377858703f2143428983b3097e0d4c1a682f70ffa1ac46a1938d17ea36141f18d66a71b1bb448882d305b631fa6a1cbc719b60f8c66b47fd87660d4c1a682f707b617943fe8c9b19f6143428983b3097e1bb46ef82d31223245c355891099370d141a686ed12530e7c39047fd99a631fc69687fd1a851ac62868513076612fc1a9834d05ee1bb4487892912661ac46a18cf705a2326a6a9d38d17c235c41f18d52a71b4e345ea83ed1a954e361ef83f917b1319e37786ed18cd4e269c48d5307e636329c5cd2d0db236029c4c3f707fa353a9c1c24516114dae43d91ad12f94da696789d303322a229b2d36507ce0fcc6a553659ade0f846a7536399be016c6b7535b8d2217d437953578da6348a9aac26f26a71b646e649b58b1e26d466f53519aea355c1f18be49d6f163c2c68d62937b08548f949b3842a3ada4d8c9b3137a18044d849b38bfe17f44d945cd8b8217340fa405980b2126c1e540958b660252901c59b24054a3601985b1251a49929a6c65b26114d2e0188076a45716fc9154b8f9c720f7c71d4af195e218045c7534586e64c841d053439432024c4f25203a4060f0299ec00522160a8483b4d278032349a99dc09f046d4ce62988553233a3f4a98cc32722764a4e1d3838b0e3d315e8ff8c56a5230dd498a528f84ee0e62938c311229948d69cd869b271937761918bc085c7013c171475586461d5261cc3291871033e01c80ce85230a446ee523386aa002c2fa83430471340601880048aa334042a84dd38a8a50f265ec53d27e917ce1bf9356801f039c9678325001d072e0c78dd2801f0ad42a58723001e17cc0e580c1017e32f42ee93e1269246ba90ec19b10e532f65d085f38be6003c15a854b01f61c8c3399318946f0e1444549a9895a4cba485d235015517ce2f980e7259d17ce1b98a370cea17cc51b8675001e072c05f80c12466039c20793491352105c2288545121632f40a74fe79cc20fcc7464a37a526003c33b921d0396175406083732466039c15a839f269247bc0a784d7029e149451b9271251e1a547f3528f8336273a938d0ed21560fd47494a378d2228dc9478fe724e220c441b91410e661b9418693f713b14a3e0cd89c69fcf296453e8fe713ad28de4e08a33146e3f9e1868fe6a43b493444e800f039602ec1b9921d073e0d1c97f527186de1bda91ac01f024548ce919867501ce152c94b840d09dd48ce33b80e70a961794277521d81fa003a073c0e70ce60ad42a581cb065207e49c18faaa3970cf417d4fc5876a472a766ca6f0e562a3a5fdc1a1112d072e07d800e808b072c0224441802e003405540e78a960ad407387228513047414443b78342226a073c00f06e60c9c07e934901f6020405f80e7031a48d4609927117f5039e1b9800f01fa0c9c1cf834701f602fc040934922d6152c1db84171826039c8d784410a8a138c5eb845117f64a3a220c4e71d9a105c33b8407249a10ea1dbc373001e03f4193839f068e2d9407d80bf01024d248b580ab01ce46bc9f040e7982615dc2bc8bfb181d003e49a82b50a961c8c0738417243a18d431e86730ce2003c1939349227607e48f791af1f8a11045d0932a81cf21ec193921d0ce60edc26082b52692067c5d080e6a43b48741db800f0a964a5c22a521da52221ec90e81f9001e0dcc1cf91ef08a948761db800f0a9648cc3a6840726764ce40c1811f023a139c96d921ca6770ca499cc3b7001e48cc203854b09dd48761d98b8907ae487299ac50d0a2e115a948c32710f548ce3398454883f151425b43b7926a4a440c6811d023e062c00782b5266a107c31e887b06e64c5460992332672151409f83b7243a114a99cc18b246a018c0fc441f926a4a440c6811d023e062c007841ea66b24d4948818d023a047c0c5800f0ce6107e22a83b300ca21ec1b993151826107c91a532f80ca0f62995c017001a028a6f0c5d30b0d17ce1cf91ef03f1107e014841f1711082e10585f2997b32f47308de11d194c861a3833d05853aee0d68eba982b0ddc11a8c150471003e948800f0ce621ec98cd34926173eac0fc5291864a4a42678ccf124894b2e286851708a14a8e1b99238a4e315145eb52339f9e07e260dc3fb212d2f9e9268332876f0edc2c185790d8612d2007cbe700be003c43d832518363b3633a81f898370ddc192839f06924eba5f3c00f10f62f9c1928fd497cf2f9c00742b186ee072c60d82b1058132f665e90a507c6434275dc1b1046937861f08e70997b0fbc1fd9088935307e433b92bd235d003e15a854b001e0ca44d4872306e646ac89e8cbd254607e48f79322935717d4005428988fa0a224d4c54b056a1c8c1b9800f0652378475d934901ca053c26b80e68d0f08541098ecc801f48cc6f082b50a9626a43918373269244f41a38389001e475c34381232546303c0fc857700be46ba4d4c54b0e460dcc9a4913d1d76)))) (q (q (ReplayFast.packedGroup 6 0x49c37886ef0b5a08442d28587076610346be892f0ce23622108d3531a75049e06a86f10a2e0d642868505035a049c33185af1a0e348c68b83b30b4a1c9a093c0d500b207ac3778d131aea36dc32d83b30b4a522c6dd40f381e6198432e8d1281e7145c28285f5087616ac37886ef024e109c0798bb70b0e0ecc46741279a52355c36c8d6281e7145c28285f5087615842b38033084e47e43da880b0fa2180c09385af042236046a08dd701e61b742558db084231a5434b8b32824f344c077847081c3035402c81e903d61bc437781ad17ca2f445ec83b30ba603842c340d581aa01640f58be503d22f4437781270db21a745f8412780b207ac06a8be503d22f44070c5a71a7d03561e1805903d603549a8805903d6035402783c31aae00cc070805903d6344c075821081c3013c39e91f701c2370c2dd922e81c3013c0798495078903561f785b1009e01640f482b7057e33fc6948d4105de07140df80d5024e499206ac033100620148cf82ff1b9201dc21180c901c20354604925f18610afe15b805903d20afc17184bd1b6216340b18c990da6375c2f5c4af01e516361f7804f251a193c64d8dda897b1bbc60542ef8dde404215fc2b71ac60afc0a9816f02c6317c3b68c82857f0adc6b18d0307de16c4027922f0f861f043a3880500f23bf4137802f181a356c62f82bf08d10ade02c81e9056e1b6469442b780b207a41f785b1009e3abc15b40f38dde1bb407942b78b62499436c81278c9e334a079c5d10d81016602c877301e6334466b82ef19b626d4401919f01e61dcc5e38cd707f601641778cdb05c6338c4dd8cf305ae31540218181056e049c0808c79009e201417f815d05a90bbe1778ce3137633cc20a86cb19ed105637786ed0bd50bbe1d986f10a2e0d642868505035a1b4467b87270b4e1b5c67942cb88d203f2079c4bd1002453c02c8415179a1dcc4dd8bf10d961b5c5fa8be101e60b3417782cb177d03ce37786ed01e620cc5ec933717d912f620a8bd500b210545e687730b6612f45f886d717c21bbc37686cb17ea2fe42c683e117b217ae2e784ab0d81163637786ed24ca096c3278bed0e420c7c41944bd9376016220ac773082a16341f7804d0979163602c89bb082a453c400877505fe1dc48cf87731d6e163420083fb1a9d16362d985db0b1a340c3318d4e8b1b16cc2ed804d0066372403b84651a1635bc40e80d50b1a366220ac04d0ee6105420083ef1a161ecc4098d991ade16362278c3a882b0164377890f00b21dcc2c68415100a0bfc2f5804d00b21dcc2c6880110261ecc6af8c35089e4b7c6a545eb806603ac8ef44159d6e013440985b303b20b3448b85db0cc6367436585eb00660eac0eb827304e2090402688130b6607640d591df0e7e0bfc8cf8dc9082a4b822f5c6ef0dda359c4198d5e882b1bb434c86950d261fac20a85eb108631345c18325168916362d9804d03b20b3437786ed1376347c36586d71a46343c36180f30b1a341a4ddc6ef121d16362c686cb1a46172468d89bb1a151d462ed875123bd245e32f8a10921f0ae480848298b9635d23b9c82900b207bc5f28ce7009a344c6c880ef121e1dcc6dd844f1aea4ae40198d568ee71bb42dc82451026196c9798773072a1f4423a854b0e46371a487c05903de344c6738d910de20d5c28b86ef0a1a0d3428281ad04be310499a84531f8a090c2e585871aae16942d381c71b6e22746df842716361a5c582482980b207bc5f286b11aad1ff60b78c688793054c75643a1859a2c2202cc05903f108469a8807680b331fc02c83450a1a0d341a98513035a16846bf82110bba170c2ef82f90792243c25a8c9b07421ff441486ef068a0d4c0be8c0e921f0d141a686ed19360e844878b51169e1aac6ef490f8dda0c2c5b686ad1bbd20a690289ff0616281a3fecb21168e0c2459243c9835a16846bf8c9b0ffa3622108c1ad0b4235fc1088c7f00b21bc437785870792352c019882907ea35ba414cd070dde1bb441486c10d8612bc0a08d7102f221ca414ccdb009a3614972877505fe01dc0778d6e87930d341a983c900660f8c5b082f910520d4c1a682f90dda245c64a85e512661ab44874c95993633ea48bc2d3122e1aac58448299a4633dc2df88290bca32549938dd49053179c487830d1052377c12286731ba92d861e483e30dde0d141a686ed0d821b0c24a84af02820b345848ce302f221f42f2892919f52c26925922a87931bbc3768cd70b7e0f246b386c10d86125425782cd1aa6457c95392e28793335c2df834d06a61a9c97282d305f21dd43e086ed122e013c35583c907d2353a108cb6118fe01640d68be50b4235fc5ec8b0904222f52584cbc70b7e016c5e68357069a1bb41a985c30b820be45fa826117da48ec16982450eea2c243e09340842335fc5ec8bc70dde1bb48938bf50422354c25786c0842316fc02d86ef0dda1b0410886c2a24f2f645e382d3255e2f641ee8bdc9aff1bc437783b31afd351e1d987269a871b646ce4d3f8db22fc2677c5c503f131fe63f8d2899a7326c6a3402d805a038c03b4c7f83f22f4463f8d2d07c6334c67f8cef0b8234fa677ccff19a633bc69fd3271a7d33be64a86731a8d325637886ed0c9a08fc03f4c7f8de21bbc0d683b316c234dc2d08d7e96c317540fc46b187ea364216ac3fb224d001e8fb800680b3) (ReplayFast.packedGroup 6 0x1b4c89047b591fe1ed2199c851004e0974053892f0e160ccc2ab8da886671bb48b680d106662132428c25d10a1217e1f08e9e804f097401388518afe15c430c4027804e097445f885b2205009e45f8027014e1c6c5f8482f8afe15c430c8535109a2382013c0a70e3622e490e825d019215fc2b880a70c320e2c013801510a20f6c89e832b039e04a4002885b20de3d2484d882f1d05216e44385fd118921462bc85710bce2d840a7484d91b6254447285ff12711fee8fa835a84bb029c12e8da907161d661ba917d119d0976053892f04b21bb42bc85710766250c27285e7029e1094488425986ea4dd20d2c09f2369029e45f80a70af215fc326823f0ae20ecc1da81a517061504299877308a617d412e800b22da1864107825901e201641d98d07194a340c3fd8cd084b301641d98cdf26c6353c6b780050b7e00f42cd8b84834b15e42bf864d25b22142053c5790afe193411f892f0c4615c41d983b50b06185c5c1854108a6097412c80c1014e21341ed84df0d8222fc42d886d034a1d6442f485b8ae215fc30b88c50766229c2fd8465218e01fc7fd484d829e216c426886490b715fc2b88617109a216c0d2845d0bb243ca488c603181921365b0845f08d624da053c5d50ae215e42f384e509be2134053485792221ab43578948814f005401180a701ca259442d484d8afe15c430b8015248a3054072886510d2217c426885710ba06944c84c1180b208d25c1c5790afe193445c92d9170530361d990a3219e0f8487d4c0ba892511a604c53b1195301e02c8357068a08d2497c985125d2fc65c188b897af15fc2b88d210c3210fa5e8c36515312e0e0cf8850803b15241d9801d076a008c905845096c30ecc5b0944d07c22db61f78e5e96c30ecc843872721892d3e15a8c36968f23148b988908bd70ecc1da85490bd52d16295869922d12cbe2ea86e4964b4f3441d4b21874e0cac4674b1b83fe09b45974b0986324c724dac37313692c169af942088632a642fd88390f9210c2508c695137927fe195818c937b0d948b849bb8ac6256247fc69511fd26d6143831905890bde1438319070e0bda4a1c89b033221ca47fc69711fd24ae1648181058521f643e819b12551dd68e985528813250c20487750ab926161d9840a92cb231446d896510a222fc3328465117d259640c9143201d250e20485790ae20ecc20585e691c303448b64409925e0ecc20448db91b624dc30088e091b717ec2fe88da925f1ecc0a74927a35e07d248bc37526fd243e1c49210920f0e5c80d46f98b6e1be2467d21d11712076990913c90270dd44c247fd84263b423f5d01f07c640aa3d9c5a50f651f0601e92028f6b250c34c89068f670ecc3d98e611ce20f7473f47b387661ecc1f483f521111ece1d9909707c6430a3bac6730ed91dce29983328edb15045eb47598d5602d23a8c5410a351be602d8245260e204a2d2c5a507661be2393c3fb18f51be637c8e5d07ca397a37cc3f107be39ba2d2c3f90b491ac629893d3250d1a4e1d994748c5f1a5499c46038aae15548b6448b8eb21f6c24545eb8c7211422d3c6ed0a8645b22d2c3b307fe0fb4843458d890e0f022b3c4010b1e00cc8fc921900ed0b9e1738f6480ef012406b840100ed12f61b785fd0a461be2238c59513790f2622d92d284fb0f7413e8cb886b317b46d3861685df00f41df42ed809a03bc3e642e3809a1f3216bc5b301de198c3a842bf8ca6181215bc6cb0dae368420a8d8c84df145c933416f809e00bc0b7807884231bbc37685d105da1b0a0f4c6cd1a3d071e8fb89ac834b21a42fd885a82fb05f41f483e31a9d05f65ee83dd17a904ae5ec8d7d1a0e35e4026865501d64c22093c55f126a25f206ac12b034a25940cc89a480b301640f580d501c203cc3588be481e70fec1f98bdc81c32f546ab84011a9d035607080d51ade06b402c82110b4e03840f481eb1b22350c69840e181aa01640d680f30b4e08446a581ad00b203cc2d3821101aa049c6bc81eb1aea341c33180e101de07a469686f1081a05f421184290c3e08bc608417d8b1e00cc8fc87b50f721f443a3847700f6152c0a9817909de35c2093c05903d603540d680f30b4e08446ba8d070cc61bc428b86ef0a0a17d421d840d1a96109c4938b87244a19da079c0e100b207a40f581ad01e6049c0e382110b12070c0be826f0cba176c4018805233e0bfc15b8d291a06320c077937884df344c6ab8c8d01de00cc213804b28c105f6108858900ce05f415f85eb04de34dc6948d4118b61974603426f85c603bc330826f08e20b5c21382ff0c5e355a137c7d50fa61d1c402807b04de1ff2171d3571a250b5e238807b084e05bc62f42bf80ce05f428b85f50a0a10ec2fa83450a1a0d34282839f0ab2063492e867d259e2ba20bec17d0822053a0bec4ad02fa49aa0e3c1270bea03cc07080d500b207a40f58d2d1aea341c9aa80ef038d0ade019930e838f201417f92d0824f049c07980e100b207a415b85a50392071c69d8d5b1a2e37349aa80ef100620148cf82ff05ae4de403d8c6d0792324215bc12701aa01640f481ad2716084637886ef07663782093c0d500b207ac37886ef035a35d46db83b30ba60842079c0e101aa01640f481eb0de21bbc0d685ab01e6049c6ba8db7076608462d28586824f01640f581e901aa03842d581ad01e6)) (q (ReplayFast.packedGroup 6 0xd5c1a2850d069a1414376826f04c208d40f4817d17da36bc6cc8dcb10a20ffc33088d510a62b820bec0590b720bb465b8ce317c205f46d545b980b2001466f8d95042a091432a85b885db016432d82ed178e2f0c5f48245042a16e656688cd10a50bb602c83ff01de0bb46758cbf048a16e4026935926950bb632d85170a0a1dc46bf85e1087644b4176477180b223544788215048a32820f4c0590dda343c6688d0b194a346c5e68d170b7201341ff80310bd216549ae8c2d00c2282c42b82571a4607a43b886cd0d5a347c498859f1afd1dc60d581d9121a2d443b886a90ff107a6377831b1a6607a242bc059194a00c40268d0f0a1a144c25c8c7d18ce0594166943b00f1189602c8357069a10543a682610c4a33446858ca51a4631f45e6803101da20b2312c353069a1d3418088570c4a337c5e3814f07ea335a312c85b0c4a36846ea8bf501e200c4649485b8e9a32245df814f07ea320a312c1a90c4a2fb46cc80ef006220b2312c5bd00ae0b6c0ec87770dda091447588e9161a35fc35485890bc215a43128b0a90af0d4c1a6830100b2330c0028ca1199631d4122865b05b623a458588538bc235fa3e6c2150f990bb602c8d4f19ae356c5ea8cab1abe05f610a82ec825720bc095817d029d214602c8cc3042a372a137c6750ab21c7a095ccdb0de235bc5ec8d07009a03b4095859d0cea4afc30c8d7d041e4d32095cd6f17b203b46838059195e1bc41ab83450dda08d46bc8661042a04ac33985c10c9a2624060826e909b0fbc0a7482f829e35ac5fc83f51b4920ae2b586c08473000411c8235010246c2400c38b19f91ed61b880931055180e3018a428f671bb439047758002026497a476d9dfe37dc0aa8e0c826b000409a808a8eb3004493f471380023b84323470d8e1a1c4c76484271d8d1c4e215842d212d1c368748ed10852429a33ed2d31545180e0d08a388be7066c4e0449b8936421a00ac6ab0be5000600080150eda22e200ac54b002a36a22d3c6950a5232f2212c4670eea175a1d9c5430e1d0cce282850d0ab5009e1c78712802b009c00a837507160e7c195867c804f0ecc01388b91812169c19988bf084a1fc48a087588b4f009c45c8333002a169c07e809f0c05109601388b90e1a10923b9c37103291d6646585d711151c36013852511711c2e38f91128aff0e1c2bf46938a76175a2f5c38923110ed68979009048a41521d9c015274619f2199c67d002a0dd48d58027117217ac00a83750cfa4c5400083b5076611442a2885718121a4c46583330e06210c8a180e7168d1a4e889867c8b4b1dd49fb457f86321d3a2b8c7ed09924e7221cc6972671005621c869300290ede1b983b7125500561d98015000215fc2b885a48cfb009c46745a58c322f9a21cc01500020ecc5f380150cfa17d4013814f00161ecc00a85a5087245b42a284e68cfb00041d99322842706e474140238432084c81a40158b4e005401192e68c07229c23088be8b4f009c5f845a580020ecc965457980b2001410a8d0a89eb0d5c608440987ce100472e402780021db200ec3f5029d000600088b9004e14cc00e87730ce249da013c8a7003a000445c84090e3a0ecc27a8579004e10342c1cc0b029d009e27a8409000222e400e871d004e0e9a2bcc01d000222e4204871d074e15e40138b608af3007400088b908121c741d38579004f19bc0f780268af30ecc60e44f58afe15c400a80230156187c07e85710b061a74072886910a6217404986010d2a3b52204c89b09ea000445c84090c46250c27085a510624504465837f0af116961b188ad26e623122bcc7050a7a22ca27ac63900390f8683b839720790cce1c2838311d9000600084f5003a18f41f083330a76188c2bc88490fba10962a98425098226122bcca370e0910962a985a5029d0f8600e83e108b61a4c0a743e18002229a1dbc34722750cce199869300390cce00e85eb000224ec499845b003a0ecc5b0867321460ccc86740a786e62c22013c37526f6365a003ce6d10be39f2000c01d004e001c3398b61004e000421f801d0bd6152c46586930a76029c43e4007804e0ecc86790a3000e0cce1f18e8a800f009c81e801d033e000433e91030336108c8518007000a085412640078766433c0f5900100b616fc91787c30e8e01ec74540018846007432783b30ce219bc85190cf21f630342c785b124ca46444008001000d09762c7803d2321009e013843f0a9e4874053c01d0bd6232c044854b0c46029c1db88ad11160e1438288430eae4524448800f801e444a053cda922d6231445688911b664522013c01d0ce217d42f588c50a964a1c1db88cf10620e9c465832122824fdc44a401d804e029c497801d04ba1bb4199860307c222fc6458773118a22b44538873022617ec7ad43e184ba1dcc272814f117e117445343338af215c41d985070752250c27285e7084a053a12ec57f0ae217d430b85330016169a00ec01d014e22e412e87250e161c2438680270ae20ecc2c1875906662f5c34e80c9119e22fc0a9885b08ce02d489e87b521be48fc75143338dda20ba00ec0a70afe15c430c861727a2007212ecb211b51009e053892f04ba009c42883331b5215e42b883b30a86250c27285e7029e156c299884d218e426c1f090f290cb219443691230d9e41ea436c6cb0db24212432d083226a) (q (ReplayFast.packedGroup 6 0xe241c3838b06f2221444688c7112622240ff828506ce0d4443783070c321e2c12e46198dd21e7a12ec111054d096e34b888c83af15cc2c288730dda0d1489e869f10f2075c1d2871f0c9e1c3c01a83db0b0206bc0d68cc719e6347c10a8dcd2592096c2118dbf1ac616cc12e41d790e60d141d28879227a15cc2c288730d3e160438e8619110622044a681d70cc21c3c68f48838ae6161434f870f1b9922062b985850d3e06b42fe88ad198e085468f4879a27a15cc2c288730d3e16044458d1f1bb621e438e861911be37343308d9c90f344f42b9858510e61a7c44588e30dda239c6ed803511a2237438f85230a7617943f681f310620c7c8a0932511a521d675e81931e5121ce439887911020e9c1b98573002600942c281ad06a248f434f88751116221c4418f13042a3caa441c883042a05a4714488382d2392a43ac1ad20ae3f8443a8f60910321e41d24875842a21d243cc1b1036621e41ad8879073e004c00d802506a20c7c91e814723ce21ba439c00b22f622e44398879873a4b6a439c35106e62204012801302420e9c181835d063e22344398883110e21e429886fb050a20dc3c78d4910fd21ce4398537259121ce08885730b0a1a7c4398f56910306bc0d681f5074e0c0c1b9835d0ae6161434f831f1102232c0cd85810ae606bc0d68ea920ae44ac7f0900b0062079c30c866f226122064808881114e252c48981110a620a145ca48cb8336221a462c3f3232122fe7988f5705423c3a1a8c1af035a0d4245cc0130042032405180e4916706c40d983751d7626ac1ad48ad92061a5c4a648a792021a5c4a5489b97f622d243bc11910ed05de44d816d02ea05dc6fb489b9136394c0b58dfe913705cc0b48f2e87330e6444d815d02d23c0a44dc3991bfe055470a439982da05d40b08df080d70dd400981b1035a00840358eba866f20e441e877d0f5a088419b8398912b351448d4891912222547a083f51e6922561f183e91e6d22466fd8df907ba37f2387c8730e1e2412439c69710e5222e468869711c5221e43b8697110521d6468811110e921f6094818290e71a644a0470f8d2a23f235cc6b90e1d21b60e081f090d3076c8e0462f9362261c4c485fb13151546267862e89eb01641ab84f5046619c42a84017802e0034052486186be49c242fc2692401217629383b90869216e32591a690af0e2489e46b38d721acc2bc4853879a107a428c5430e360e2c388470f8a8e1c3a417c6970622315a016c3f5005920a6018804d18d60762345c5c30d1615e2024c04901a605cc03947f9810200fc00047f787f24df22e5c5ed0b9615e2099c139027a1dd2000c00102651dc60008bde8837000420d46cb800249b2354c0012531191e0008fa28c87000488046338002190a318c0010c8d189600086308c17000464340c38002030a05bc001016d17e60008bfe8833000420c4551800215422e4c0010c1516e600086328b5f0004a2a45a980024f922c3c001248115e6000858680530004014450d87ea32e221ec04b02c601ca0e3c1c70e7910ee4af8a07032e268220acd510a1d0bbe23c82ed8a5248d2070c0e105da2b442fd8ad485db18042fe8b3681c32ce456b85ff168500d601a882f01c20d141a686ed05da178449442ed8002016437886ef25b6161c2e381f0856f167430b425b8b3a19d430c403581c201640fd402d806a4864016421194f617f453e41e98be6290a095c3250c4103860a7812b01c2344c0708d0b07e6340a0ebc5791b29038609580e11aae36440a783f517c905f63388af681c3038441780590de205f40028d4f007a166c0eb8d990b5a19640f4821104b6097440184232376187c0dd85a317163672108d3650dde0adc8ed8d9c83d301640028d4f007a083c3fb91bb10060bbc12d41d79a9e016400286f10dda19c45ee83fb0422083c30e8af71a0a108c11f8d9d10c21ec48a781d703d108461fd867100b2001401e86f10dda09343fb84230ec60d6430b914f047e168c0eb8d9d03d31b2c21e417d81ee2f54079c401029d0386095805906ae145c1a285050dda08d421d80f31956355c6ad81a90b2a08540708ae315ca2b7c46b85f903ea2f5410880311ace1fdc2d786a9290903ce2828517087604ac02c817d01e616a417684150a1a00146ce81e9056e4d92286c001082a197c02c86f10dde109c1f98b8703d2249433b8cc70b0e17243658cca882b000402c8357068a08d437886ef1976364410a84270cc22b7c57588d907ba19dc414858685db00042828517087601641ab8345046a1bc437785ab0b0e0bb465d8d91042a109c46c42ed835e16bc2d9841519be109c49240f3825605f42828517087601641ab8345046a0bb407985af0b66105421e842715be08546658211194110f66d0821119bd10561f99365271210546d042ed80b20d5c1a28235025632ec6c88215084e28f2079c0f305d90bbe1fd8bdc85db197c2c9805903d200142138059232200ec9cc8c5083d3197c2c9803d042a4c020bec0591b2a32fc6db8663007a166c1f9817d03d210f493241e98b5e16cc05a821119d505f60008db700b21bc437785a91b9a05f42d585b30b0e06bc675417d80b232fc2cd803d24ca200c8cf91bb05de1a640dd412b83da20bc3788357069a1bb409581e902f909be1fc814e83d31714227867304be19320bec62500b2) (ReplayFast.packedGroup 6 0x191a34fc69f075a2464490891d09a2191a248d25709210b3e16785e687570eac1d8939b0d36483a34fc69f11560eb43fcc4d1029d1d16268892c8d3f230c34f88aa8d531e9c40f4491875a230c1d583af113e229422e86a8875b1d141ca87f90c9e124440c88c911620eb426288aa9033137c40bc7210ab912462a187f90e8a0eac1d883af118622ac294869f0a1e1a54260883710724fbc3ed87c9114a12442fd819308691fe645e88c30a821d14455869f098213142ae85591162140c1e68c730ce6103a1d6c37f07620eb43fc48138d5633a49df47f98d564efc29e8ce88eeb0a1c18e899c8e8b230c298889907560ec4455869526e2191c41b84c109aa1f6c4388491021a04640c68327111d1bee90786fa8e271a54907470f8e3a365a361d37311551ace1e692f718e51ac6639870924f5191e1d583b10d2a14a432346a98bf61ac234fc3ab07621a54294920f0a1d1a1e38d855c8c8f12243ed883726e113ce1b99228891f123c27984928c870b6c41446338a92313a318c1c30bc207ea312c201067e0a3411a9179008200a21f7c3ef216a0f8c86e43ef87f60fbc84a42b3871a0aca2e5c30b061a0c244fb45c980c2282a011c687004516e61e4814e824700fc6e781228b5f0d8494745a98a464e149fb4585870e1d149ef81db069e1a9c6e282608af7205c40c9141228632c20e9c541135d014e121805303a50bae20082ea8027004c441423f802608fa2bcc0130ff104ce00981328ae7004c2e544fd80261aca11cc013047113d600987748833004c3894001802600021dac0131afd0d4600986a885f3004c6a3425d8026191a126c0130c85075e009863283ab004c31841b1802618920d7c01309e9030e00980c2835b004c20c41478026172209bc0130b71048600985ae81ff004c2d4406b802615e2014c0130051015e02b92b4804b1ccc27e4021807203fa00dc3852295004e00d81d503ae22e4035820f1752108c96d832b064a0ed41ed85730b0a1a7c0098025024206b412e870f1e22093479f401b85f206bc0d6801b123e21bc45d81f10652242418188fb050a225200dc1af036206b40eb8375046a04dc64281d706ea04dc460888d102606b41078351019215ec0d78013003600942c2831f064a1b0c0a381210736008482c8fbf1fca3cac7ba8e4b007220b2460c1ad03ae06c41ba8235035e0d341d2867503e922ee0d781ad152221ba45cc1b1035a4be40eb48b583fe32d2459d447181643ec1fd8e8a915f148c9ce939a915b0ddc96147bf86220d943df91e3066a4e1a44dc311137918de0e18636912f0bcc178835a82df0a34a01411b87c605ba07fc0ff0235224e3008d149113148c34b91ff0fd9221619086c485d703b403d40b380660fe405942e585d60b940854883831e16a4919402380463ae23dac52f0f69163608c8b44807700ec2c6472787e61c9a42cc38d24251a2e1368858836706cc345425f8692097a306c60d177908761b3821c852f0db414b486b861234f2124c24f04910ac608f82b08deb0d9c37a486784ee4572323c38f0c8d218e1b88d4890b30dbc61342ad80b20ab2305c19f235917e61948c3289eb0e3c305425f86ae17e211fc5470d661c420f9c28f0d1d01fe2a28d10804307cc44281af036201fc11f833d06ea4f14010423f90b2004c0128889269e0e2427a888280ff07cc442823f026e075403f8888847f06bc0d8833d06ea008412f80c103a9008647781a1004223da0f9c1f31109075611f81d483e707cc42cc89b047f008444b41f386ea3aec11f81f30cea52220f9c3751d7608fc2fa800b10ce0e941c381f31125096e270855c83e7502c46085730b0a1a7c463825b03e508fe1ba8ebb0bea002c4338137047e4a1c418914110c60aac42c486384e622ea42cc86310b221aa433c1b103661bb41c5835a847f01ac4338273129901fe11f81af002606c40d685eb11060dd44878035046649141ed8423089e06bc0d688ad00fe32841268cd6915b32bc1268d4a8b030e2c92441378b0215cc0d881ad046604dc75d48a989ca4762453d2590d4121be4378896914713942ae488d9166075a42ccc4d10b10c16182828522c9220e1c488b2909f137c8ec42f98042068445a402190de0be41b185810ae61614460884f0a624ea429988a90d3a4dc434a883b0e6e008430f92bb036606b48a48195111a043497e40219146004c0108883110a02ac30080931da9220e0d881ad227208dc446808922910be643788c105f2150c2bd85730036161444188bb115e229c272869d11520f642f3814f0d2a176486d90b107ba43da453c8bb0b0215cc2c285590d3a22a42998695098a185c45185fb2221222e2ec911e910f11740a748838e2e15ec2c29147283e30da437c19910dd213e0ce884e90d30c6c43442f9910616142bd86c1035e06cc443830306220be419e8c131119221e46088c7115e1aac43c88a89107220c18588929107220c4a98947122a1abc43c894491070dfc44193bf115d220e421914311824dc445448818a8650b243fc6a724f508ee1bb823a90f314a434a84c518ad21de26f855c90e70a1408a4247849e091c7f146198a761c121dac57b0ae606bc0d685e703e9097612e887710fd0976089811111f9075e0eb832525b507ce2c2838b070e15ec36181af0d5a44d41da839b0ce607ca0ebc70f03ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c426b893c9043329c1c5854b126e188c4eb89d508c220846cf81e88f4f0dbc36140038336273400189ec8d27152c38f9102886714843ee87a70865000e001819b13b214ec29089d508c2259434949ed8336270a001c0030336289c2a581e913b2275c4e389ed139d289e00192cf0a9607a49a4854d93ae27148ac89ce8007066c00189cf13ae27644e3854d26e1000e0cd92cf033e083c327854b2692188409289cf138a275c4ec92850d2a04649cd853b26723d4441b883b252e1f6c39b8f43091e000c8a44a138c022ec2508c1b10cf1283e0ff826d1a11281e56193931489091e2d28a4a8487090c1238ee5048a3b8a4fad2fb0e3d279e2fd85ff13cd27962fd85ff148d26c650983b9144924c649884b4935f49a495f49a1870a270a121d0371ffa090c77c44d989b2135c507491b88c2118c4b3477b831e1dea469c38311a515ce54e85728c7f198448d42a98c7e0aa2157c377055d26461bb93f8916b09b445a44f3870e13ca178c2f122cd21a610085648b2f0e34434403b8b2e00ea49fcfd504020e249198375127d09263748248866f0d8419b48c58b1e231216bc40105ad262e1f48c00931317ec8a8498784d227924c2c1131651259642487dd250a154a3d4c30b27ee1ea442fc36110bd1a7e1b2869e90430dbc136882092bf03fc8b745a58a761692210cafd0bf62bfa105c421041518d67e791af0c6a11522b9d2690ae5078e10081e292b7179430a494d8a8a3f3c4a6841e92a7171425a49518cea07ea4a7c04b02ae29c24a6cfcf2605252e1ba82aa9293138c0c646438b7a190a4a3c6210d1d25163778147180d0b6e16d8b0a8d73236435c49438b0e08ca48ec5e100d518fe1c5863e8c4b0dd4a064615865607e20efc2010c2a3da40ef891d0185078e0f18625026a0d6a488c20106ea2442312c28f03ca18924a0c699156124fe15682329277058c7c749398b3a35321a7c34f0216161a49bc54718a524ce0df826692630f1c25b492d9f9e24b20b7c14302dd24be8d78912925b33bc489c1f9122607c2495c1f903e2168495f45cd83ea17348d749298fda2ac2492c3f9127924860e181f4922346544888234923f017c0fc491d839601aa32cc56b262d1946328891b21e6196487e491b8caa197c87a45ef8bde2e22429c5230a42286a35cc4e310a50fde20183f71cbd191632286b8923306c41ea89ae922b4a0405649138b42179a488c0412489243e9b7910a921b111c9944909a21641dc367910c920b063c67242818502258c08889949207256c4ae48fd862a489a47bc5bd0b36190a2e5c8f70b9623f2480c145028600a247fc4e30bca36e247ec315062227d247dc695166523de2e589fd06262c7a478d273165a1a5459448ef92f225cc2878980855f0d3c15748ed88f612fa475c695091923a6a26872716da421a1f7c74b083d001e1f780068d1f11ec34748e78e9612fa0eec329037e077246cc13f11b1239631e8e2487a7138c1e948e38716469246fc54b26d6049c195854b26d6237c1c5917e91bf067c46f898091c3318c80948df9306152c9b5812706ea4c544b893f71086450c9b8897891bb4a2446dc54b0e15200631186a71001236609d802891af1a649fb86ad06124d7a439c4f705d90c1e183887291ab1cbc2b448d38d5a49449fb48d1889e19da460ca1f173a289a335c4d10d321b9221bc8b712f6230446893ad12f610dc3358ab704f22902468c19d150d233e5bf86ad169123361c694268cd722dc46583752356230421b88b7119625ec9d6866a918f2eac3568b5e91771c5c31c92770cf63ad492685e50b9119ae5298273156d10de55c88cb086e0e2445b897b0cd644ec4638fd314822994555883b011a1cdc8a448b98ade468a335c8cb086e4e8c45b44379182232c21b8533272e10dc46588c1116e22944bd8533115222ec8a2866a88cb13949f74437918222dc46584370e3a119445c83751eb21b1444d9058917322e44bd4465886e230454988ca886f232c460897b086e2adc4668465154110de21b862306e22a849cf8ab6919b0dc455d8a5327f62a82465ca87033a25ea464c30b0c35231e34b8695167518162f0945687570eac30248c191822ad2461c7ef102b49d440a48c1833e25ea45ec719285122ee9b88aaa9137226c55d48b994a62a840488a408147028c8da48a78dde470a3d1c8a711e90eae40583ab0f4515a61d58568916f22ac4e848b19f920522335ca53156e2aec54a82730c4e19aa455c19712f5229638d8536913f1674167421da2861b9c10e91fc91371ab453b489989aa1a5483e9370912b14a4508488f8d2e226a446c52d18ad21c63f7915b0b5d1e8634d852927f918960a386248d874dcc2a6d18127ed0ec638d86a4875f0e3c35e8710875b1af42bf43ab87560eb429283b1075e2324374853b0d850eae46183ad034222643d0854d0716066c438913b07551cc639887ee8f4322341d6852507620ebc361c7a11076230c1b886c2911b1b9c461463f8c7e08fa441c38f0d6a1c52437c0932809207e23d8bc4875b0eb445b4745879a105c63847118a921c42359c7030e0a1a9c31186b28757223c1d588aa8e231c4438a86390e491a7e9c98269232d0eae29483aa89231aac248464789d61572248c3130dc50eb645583ad0982191c46143ad89221a7ca0a894f075a157438e893f0e8a) (ReplayFast.packedGroup 6 0x20ce8a493c10b191aa65488824840b081462243058cda1aa418247e38fb616345ba470583b61d5443483230e091f1e827839720fd1c1605e80b910da00a20e4c20103911a3e2e39237235d077608c81dc8b5f16345564585a576452222ec13b027e2c221d8c7ad062216ba182c45d185d0a76188861a8443047408f802883bb1a6418241c983ba257a043c203010d070e08e80288363274c11081b1139a07240e1871d139e505426f814f0772255422f90a2838727344e783b10386275c2fd89550f8e215c14e43b18386276438d89d70bf647841d8454d86122eb2154c53d0d564e548cd937283930724a0a84c113ae0aa445b92170606273c3559294839307244e6429d8a4e2714047869b053a460c8a441c98392070a1d1c53d0d561f8c9ca41c9886e0e8c0e443b18c3a02a44ab8ed88393072493b851d086e27644e789d710a21a542fd86a70de620dc399921f278d072621b81c303920e8e29e89cf0a4e1aac4eb85fb0d2a1bcc41891410fc21e9439593951386271c096858483931c6c4ec41c3a4aa259a0d8c22113a607241d889cd07461c742ae853f0ab61c3c1c383472766140c07e940b0c42049491b80ff280612bc256868f18e206c40e185e10b990ec64e9822103920ec41d189cc87631c7491b92770a021c3c1a3838701fa052c07f810b281604921d1c71d281615321d0c58d27824b02154cca713b107264ea89cd03920e8c4e992d9055217ec4eb42a993ae270c37e83850c4e273c1b886950af60aa4437814e86b30f34926884e83930e8c11089d30392096496c8a1d145e28c4512852d0bf61a541b88ccd106e20e43ed87c90552053c4d884d10e0a064c24742a98a7e12541ed84df079a213c926850124d22a741ac927b12621a7441990030742437a0e4c1c9143228bc516871b0d4a15749a184c111d5072630e81c9143a277c50d8a150e36262415485fd0d2a44ac0a7859f1115072630e81c907120ec489e89fa8393279c29f80c91396214438d898905520ea49ba83a70aba053c281833f06e64bbc255845d024a188491b940308a63d247c990ff017600a40e48005129e3a0a4e5c9e7146227a44f9826d0a5a28944f489f30d2a07fc66a43a38746273496c89d513ae274457589c2874708844e983a304b227621d1c9d30442272c50c8a17143a277c50d838b10a21c6c3f785310d4e157441b8a1509821f6c1d189e1832621724e5c9d7139628bc4f489e701260dc43f788390efa501496c89f293971c6c2ae84c10d4a4aec475c8eb144627844f789e7274e0dc4a0e48eb90a21a9c38d838b07471a5430e89cb26e20c0c41d83a30e6e0dcc8a4862101c244aa42ec47911d51c161dc84d119b22172110c9c9044235da20ac37f082908864e689d30442283450089d906fe275c29689cf0d2a143c418883722821f6c9df89d115fe137c260814f0772122424784f7021a4c9438289c70c4605bca218b0895ff28044ec89d706fe273c287883122824efc4e888370e661f6c34a8aff072e48dc61e814f09a20ee4371848f0d5a04344e3816f161303fc07e4aff987a053c26883b9203d280638b9305279e18e48a38eb5249a19ec05f91c8851b1804146939293831ab4500454d8a9a2702506ca0d13ae270457ec6012726024c146cbbb107108864e9828d04412bae1b8853d24352b5e3d58a918fb216324eeca9d09011f5e9df87d715ad0a366bb89d5051a27224c4c84f09be140428186b10ab90a364eb89cd051a1c841b28a9910721cd441b8733106245042fd855d098227644e7837f277e1a544e88819029e176433683970dc90a362a18365153220f43d688310f0217ec29693ed138609c41be861b111e0c0c18589c7246e002c07e80ff138a0a341bb88ad037e25645d08c5903fa4b1c548486f88ba176433242219aee27344ea89c913ae279c437852d131220e43be89c1138609dc0498221066e07f41858859138d21be4ea89e710de27741b78093280a1df441c87ee90df14b44c488390efa0d944f3886f1381283696c89c2930f2bac4c38a0c95d709c413689dc95cb06fc192913d0c564d6c9904ae38b92115a570c4c1165d2b7e18f921693f727a451889fb22b2289256bc4c51af51f1e3e389c29413426487383f91d0127de504811913ed255e047809312ad2b564e3811926922712568c4df1b7122f61bb88bc95271abc4444a91871e1c545da830094e304440898b32921700fc4854707870a1c1a519ca5704ee28ca51bc12f12e124f61c78b4e917b06fc623475b837e31ba218c72b08611a4e3578a7e88631e945254003800610c20e2c1c503f5161618f85848977178430f4003a59e066c3ad819b13ae066c0018693117a275449e89c10bfe118425e8093107612ec219493d80064fb4349c19b0d261d6e0cf89548d27066c3ad893d0c3a275c4ea84610bf61a4a49ec0030a9636f23adc0030336275c4ec893d13824e4c41891410a764c943ad89c6944f29143008ac289b3024c4b544bb897613624b2c0b9017a00a20f1c05903c512ee32580c1097522f62a388bc8eb703043ad493d87120804a194937a0fa1fb2001c0030863066c4e6400393da066c967843100052086336814e88630e2c6538821138e275c4ea83810dce0dc423093a70bf620c441b883b0f1e44f44e2828506121a5c1528d451a5e1e7c0c981ff0866)) (q (ReplayFast.packedGroup 6 0x450417d838521c1236e46d87a8939b14ec212814e91af2b1c55888d714f91e9e5358a6314da1e9c52d492992522aaa45bcaa7155216a453944bd8f52006c25e89cd116e2aac2928929956224a415a883114ea4504910871915661e944ad8a50939b14941b68a6514c629ac34d883710761f6c399873710ba064c5488a5b064248844e68719025a0e8c5364a918d2a1b0c85d8a6d06061c641d344bd80361ea454884bc9667194c8254a918a9622dc5588aaf15560ad453a911305560cac38f942501fa2a4452848b7916e2ae4a048ae190761cdc2c24a9382322a4c55c818714ed2a4e08c8069022e29f225ec52514d229ac5328a630bfa12f41b8883710721f6c3be885d0326501496c8a169467046408b4a318a722a1a50dc14122a927b62fe8b9a8d374dcc53544938d364e6c906849293c3006c25e86f715c21a6c53447a990f6006c3c98b3916524e6c41d873725761ea2469cc3f144922de95d883290371d542b2442da1e642642168eca8fc31fb453e443989ae10e23ebca1b14651ea68a48b388f27068452e41298252063c3c945d7a0de085480645b199c250222ccc1ff0535130e184828511a50bbe19193de856b13241848a92830f0c249ed4069850a01a208bc4c305dd01a618489668037149400d88dd259d006e00d8069071e2d3c46e80e716a214e42a58603165a061c46e854b0c062ccc4f68a3100d22cb400d8b29102a022407a8725071e06bc61185e3089e1032034c8dd01ce2d442a58603168601a415a8b290846193c59c836f0d5e14e423c869526e620c441b883b0fc21f6c39987dd093a217424486df0aa6045c2d888c4856b01a400d80e7092a0ad431c91471a1a2f8c30f867884a70d1c45b4187829e2864594406991ba152c3018b3313da039c5a88b2d16722ca425e8815106e1f6c4f0401b80d20c7446e8b3301ce14e45a88b3b13da006c1c287a5108a21248cc87dd0aa61aac0a78539092a152c59c84e708f2166424e812d07ba061c08687d680d3237459980e7166e210c8a18b43167627b42a586030f5228a4594401b91ba2cec5a4801b16722ccc4f680e70f4a21148cc86ab11ba2d4429c8479093a0f0ca3a401b863a28c459989ed070a237407385390a96180c0ff8b2d1436175c313881b0036211c96980af0f0603d41298099026607440c1806904412d4624a922c9693039c46e8b37168f210c5a2d143165206845144b43834229ba59dc1a1151d2ce60d08a84966f06847664b33a5b228c2349c6ab0d252cbe0d09450965b06845454b2983422a32518c87b11bb23745184a0786de281c55288390c023f745d94b21833e25aa586c19f12f1159607d80bd0a3313d407e420d948e4dc451f42078a32083205cc329050e076c3aa88a1236e00a405c82070ac92bb60608b0c940f281c552442188422bb258fc22119b92c363258eb494534dc454249ad811e023451e48ed809e481c4d642bd91da1a7211ec2bd047927064e08a28961713d421f496187d2434248dc5df0bc601aa231c91b08c62582575c0e7142e066c57589d913ae0e149df83711086450c9b989ce8ba317449584aff9392273c20a89d695d74b3c1c5913d259d1166376854908b12b8655784bd147d199e3338c490dbd2a062f2840e81cf039c46e8a809293138c4a480fd01f62a6e2bc818a9523022440a4a819462039a51dc19b13ad276e1b989da94634d240cd89d7138e0dc44e786c325f62762511c19b13a920560ff826d102a12f22dcc19b13a1039e0d08a870342288c2a780e7150a2a0c0018c3f0b722a041dc90a281cf039c0014a2fa61619ea516c0810051288e5118a2583422a1a511c54b10f619149b44a1d94761fbc54d454f8342153a487d28b26dd153e545854f150d1916144873a8a9f152c3928a8d259e2874a28854f0c8a30fc0a78a850bb21a5448790fa943b4b3c61f814f08ce15445424a1b943609c41348a4494372a2c1368a38942f29244f6c9ed11ba285a50cc523097a119c9ce48dd801e237250bc1a11499276e1928cac8d1b09dc4ed42938d1a0a4a2b4c7770ad1233e35588ce903709b440d4a158d5e267a3f8c30d1939145e6c987f0841b145c1064a0d8d5e2da2236c30b08d9206e29d86270bfe206a43ccb910d5e2d4a236c6af10f1118e236846314310eae2f483aa854b0a9415381b5021a07ec570818c92b7076c88991ab06820cac1c4895b1256098214dc5310dce0d9c0498223272620c441d879f0e6e0a6a4fdc25f04c1088e300809304464e4a240c8b909011eae09c8d9a843b08743d549ef87ee27ba22ac05f08a927ce72a81691e610fde4f983f7141127ce1f883fd07fe398a1f5ce8125ae0fac73749ef9fce39fa4f4c0650291279e7e6908293bf38cc0b48f169363054c4d841d78182075c13149cda7e60652468c13d027203fa39cc5e511a21032335c86d0e7219aa470c0b928a50926129824911c2405a435c86b0e05272e1b693ba8e7703f491b84f486630cc439d49b1899a23024b3c58d27ba21b2350c4170d4224141eb896692bf1524060895e80eb0f6c03a496789ea46ca4afc64b25d1255e0a993688407099c101822092631aac9af87a491d70b640e748b781fa03ec05d92fe911708840c1411d865204720e4c0bf005104760e4811d132121be1bf91a890db0da46c1468f865206fc0fd868f03e1) (q (ReplayFast.packedGroup 6 0x8041c688a7231207940f181470469031e0c880c684eb240425c420d84ea09ec522400380060834001887a83bf1c947e8400388b6000c4af823e8007237c291846108b6329c0ef80032746045a001c00313ae15c42318425086d077e22d81df022e24d20efc3750716216c32585eb0c1a077a22dc19b08b511860a9893488b7119c230851f08b60dd41c5848b03e624d411f809f073e0c0ca048697106e1ccc0928621139e4a1443a81190dca198c2a8448b88c2329c511446794761186471845a887310e48b9445b822e329c49a85f31476288c07e8089102a270a21cd04d106110ce2e382fc8863227423491b280ff030403f43c9867e472a1c0c9f7022226121b4c6ab0d5e2d3215ac1190772122c960425d8772053a108c19b001e084410688dd1389091e04f893e8423003c24a820d04221c6412389d68423003c106825d06d227641c485390992502415a86ab111220c44e38303228248e410886fe86d3097400789d91342355212ec00f13ad091e14a854b0c42287c2748697222d08fe007819b0006274496c89cf03e628cc4eb420d801e4b3a0f9c51f138906868a1875706e24a1c0ca85f501124cb20cfc1f304b9003e96c800e830f007c29040e7a3aa190411f400f822e003c47180e7022e021c3c987fd246e1482073c00f022e238c0c388d301fa02240cf400f841a0684007854b01ce29b41938c8081cf045c1068187010e1ff400886b9048e039c5324247822e0684948800f041a03f404f853b0a4a132421888490fba154c12384610d1e2982123d2910d1e29a2106c20d022e061c12380870ffa2aec00886b8848f083408b81a12522003c0c38525010e1ff407e8011013e1ae45508ab714ee11841958246841b045c0d09291041a29fc0348ab2841b045c0d09291041a0e141c18a4a841b045c2648539001e14949df884310921f643ee858d0aa603f404f8aaf08c22a7a007c11703424a44106800f14d60dc452d8a6d0d86298a106c11703424a440c380fd012e026c29287fd0d722a4c49441a18342285c3c98b3b01ce2d1c3d241a1822e061c07e8097013606843fe8b3b1652293435c838522e63544512419f90662ce20c3c14f030e045c9f68187022e238c0cf84d70a4a153c29c8438833f045c9e881a1149a061c0cf8a6f0702135c29281170792083407385390aa61fcc8a18a8d250e3f4c2fa86912551083696983c90342067c537811709ae1e4c1b48309050a2a3437391730d2e22246978831106e20ec35381930f3e1e3c319843303fa3b5c19e8d34833f045c49e93d10f260f240d084d7151a1a5c99c8c611461061e0a78187022e067c22d8467252245ac5628a7f041a29b2233cb3b08b7045c0cf81870a9636f429d81870a4a135c21ccb2d08ce154c5a287f2833f061c08b84392522067c5628a7f041a1a3c536420d8bb20c24142866b1565067e21c8187022e4a44292854b09ae067c38f820d074e0c9c53444399676061c26b852503422a2c4e68a4c830f053c96c811727a2061c08b93d10a2e10e40078a608873045c9e885172522135c2928439001e29b221cc45b142e14ec26183850aa610e452d451789ae285c2928b2f16760f243c98553070a10e628b80e6830f045c21c9291116e045c94885250b4a061c56345a589ae116c29d84c30aa646743f0443983422a3459783c90871148619482211321130e22d852109ae16920e4c0870391091e26182470b491ae623e86b88ffb03f491b80fe8f970d949eb44938a52124a00ac4c500291efe37e88ce84470dbc11147a98a5221723d3c52927b51e4634b87be88c7118c0d847038a56325a332c53d28350fde26083f6853b0d7c14e4585817e50022b8c8530361147e14a8aea852704241494087812e021a267c54511cd109629c85708047008c0024247825a307a108c6230682509a106cac51586152c38f92210b5229ea0cfc53b08ce10941234117822e28fc08b801b146a147c1b4811916422c94106411784222c3426782110036067c4c0896f0232045c61f897a8a47006c291455190e622ba267c4cf033e08443d4801b12ea161428f896f1302046434a9371022e124c1768831106e25ec27b91410e66329c195855113060fcc9fb86df12e21a9c1c3814105f60cfc98a458592ea25bc2c28981023221ca2c2c97f1432260210bc5852462085c4d945859fb21ff481f4523833e25ba108c7a90422130407d80fd06560a9225ec0fd01f60a9654d818c842316143d48ca70e060dbc3d48585097a0cac2918697281220dc3c78733054a502441c8735106e1ccc34b838b073e0cfc4ce8a7b042219944a4814e8a471ea4195870306de148c25e8585003629a44f08a630bfa20dc41c86950e661cd4332894914bd19962ec84670dbe200433247038f52161465387a9097a161400d86210e0629aa3c6c0fb0af203f2381cac315621c0c53e8321133a0cfc15547038d3204641b38309050a0a9c3c8878d0f1e0cac3e58825106e252472b848f0dca0fec50e42a586120a1415245858f520cac29288db097a006c3d383670b0a05041c382ab12b6060c19f810d05f61a9c3818b2528111c0e5638a590a760e1438188430eae4f2a2c2c52511ae502441d8737030e16a42c28a74830f2acc53f8119030d1e9e1958a6b14c629b43d383710d3614ec0a083870556256c418833f142e) (ReplayFast.packedGroup 6 0xc5cb41c180062eba0d1c00315f504de28b8bd081ab01942064007826e3894472836106ea08048b78869000e170449c828b046e07040f785e703b60cfc937841901fa035406187550345035640c814126d1001e09b8e2511ca0d841ba820122de001c07e945701aa10ec56881a38c4610dc32581a2800f04dc71288e506c20dd4434844f0c961c840034239932e04941408f6083c7260c0ce8a8e8347000c0d881a312de25cc187898312ee260426686970d5622320d1c0030362068c8f88a8d14ba2a0c5478db523021cb209bc8690182000c10788691c4a04dc1ba8377046208b40ed81f503e223940f18323033206c20f1d245007e0c8c0ed81e304721c841c088f10c423d8211cc2cd0c8206b41c088f10c420cdc78c8f571c0e3c447af85930b7a20a20f1d245007e0c8c0ed859f089e0e0447883371e9a3c647ab8f4304fa3c420e5c199151904de43480811c4a08041c6823903c608d431b8041026e02940e5896483c717d4308800b03c508e6712886903b6080406080171ba2491411c81c10ea616740fa4361840244748bc43498cf619e420e84ba866f049447886211e7d09d635e827484cb137c93c425f826e097c13242d7a0c6512c83942b188961c52145c59d0ea5082618e818a80d71bbc378806a840706fc1bb916f04060822098c1310c15051e1bb83291b5a0ac42fc85dd0516051a098c32b234a444c1c58349026206fc89c89510e3d04fe0018ac0826346941c5870b01ca46941c593a306f20cac09882b505ae36b409f86210192498c0018fcd060b14ec2a942d7a34a0d249d1911306560dd406486730cea4cb411a81c103d604fc9318525048504fe1958019027e21f2098c0c9086e000c0988a66856b000c52a426188924ca2120c0330b1e0b5a04ac003002a2dec0018b2b170245cc3f18836802b00542f98a64802b00540348241000618141308abf0a6245cc1598831106e1e3c399809484c3000c30282b5157e000c159826115790ad60018abf00063014298888f04d22952120c0690c0a000c91181319582000c3064069802a04c4034854304820c4415982b508ca053c2b88ab10d52109215ac2b3154e0e8455842b3862209dc37a85fd0f22064c19b42418a8609dc1b082b30a6611942ac84c114c6297c53585710d3617642fe846d106e20e41208a5a856709dc327820f14c2298c04985ff098a0acc272830514bd0ace30e86210ae24442120c7330e6a0e3c3334069802a04c413b806906222184559858d12ce1f7c19a83b082630054098824105662b0c29887ed106e1f6c2c68aae8567220438b93cf260a1d7445184c10a3a0acc0a78aa7156211e415a42b386221fb4417883d0d4e1abc3d686a310be292a120c01502620904563886104d24b6452c4241802a04c48b98831106e45043ed94230b5104c60348a6b14d222043ae8a4915fa2982034ca6b14da0dfc9df8843228615c47e9401580d204c41598015157245cc55d8a410a7220f43d6829d14a620dc3c781dd0e0a29da034c24102620acc2c88a47156201a43828a7c8b2329645588ad7053909061598131048245cc41b87db0b1a14e68b9883d0f5a0a7451f835fa7da2942120c2b3002a45cc41b87db0b5104c615980150262000c55a8ab715764f3c3ae84c109ca14e454a4131800604c455f8131002a2b0c5008ac682630acc00a8619000645cc41b87db0b5d025600187950d2e1b9c188835f17e629e444786af050a4bb441786e10fea1e7c16e8591099604c412080948c3345cc41b87db0b1a2abc5008ab2856729ac5328619002a29b451a836514c60acc2369373021a296c41e87ad27da292430d830301fa23440c146198006299c00a861914d2228c3108a6d0eba297c531857114c20ee4860461994d21c5c536460d9aaa2afa302c00314cd005600a8a6514d610545314015802a17ce55c8aab0b732b848b9453995422ae455581190a7116c607e88d122a9005629e801506fe355455845a98b1a2aca2d2c00315a6455c57c45718ae2298c34a8a6a8ae31a5c4a045539c8e034c7734551a0e603c480a43f7829e27bc1fb855114120fd485245518802306a2a7c0030c42279a2a5c00316d60c4459844559f9e11548d7453b81d603646f745398772124a292c0db01da03c46f34523962a2c0c58387a7162d148600192088a2f451433642b38a2e29aa130c63b0722076c19182b31dc2098435d860504bd003e392800e8a3f076c6b0451794c6132626284c90a1d135e26284c9a41a1ea2261cc770ded122e0018b7488cf000c59e446395e217f42fd8ae684970c24125445b87c623b203cc3db00f110962658c4a85db1aac50a424780062d7211fc5fd0bf62b6a108c479098a0bb20f9c4c50f51066e4ee84988037000c90a400f8006463c4d24003801e07cc0018463047e084403f85b88007003c0cd81f308c6109400d89c500062764123854b190216a418f845a884b003c96741f38916119c007819b03e6147c231823f048e14942a585b91342109434b8831228218643118745024a188494289cf09de04647a8448b88ce003c0cd81f3048e16c44e14467801e066c00189d888c7003c49a4247801e28ea08bc58d1345006e11f82470035003e007811688c303042a286a0822f237c08b445b801e271a212c7ed13ad079620b926083c708041c688a7026e)))) (q (q (ReplayFast.packedGroup 6 0x328a200c9ad09b225da1fdc7fd07f63cdc2008f3a87f70fec1fa8f4687330e640d8440f87ee12ec08c863687ef044440a4331861a1a5419886e2871b0e340f68db903da0fda1f5c3eb23d10e360f6838d08221de21c6c1ed081e053c0f683ea85bb0e3428f424b841e17f413c8826824f03241d08127026306cc098855283fb1ab41c186e906120a148a0879504961e7c38082dd056a07f4a09433b83fe09b419d425b84b60052430c86114d10a3e35b828f128d100e19489231742017c94d41d5872207544fd43ff9e46197479243fd90e606c21f5c3eb07fa0ffc2018e7091471aac506468f816a1a3c32a8653207522360fd93e903e12226783815d1c0d21ee0ae8e02905715bc4154875a6363eda439c12502ed21a611292b090c31a5c34c8ba4816f01ac05b485f89ca12f242cc31f07120e7c1a0885890bb19cc38f485ba086194c82247518a66105c3a840e3871a4f0a01bc03708520fd4071947690a705a40ae8f08909338240aa8e1c905f044453445dd8bba247211cc621047120a614089971ec10f8e82e906907c63942411c60f1232048240ac11308cd153e391854e843b0df40ff821d10bd204e18d93ea90133ddc728816520d9100e1fe83e71d190ff61f583ff07fa0f9473943ff88020ffc4b043eb87d64b5c20183ed21891c9e1f4846e8813066454243dd87ba23a4393840887a30f5c1e884ea900320248f347fd9bf237f41f98e008feb066454547f383321ae23f6d06120de10a476247eb83621f9e0cc8a828fc72c3c5888b01023208423f0c069173d0f7647487e107ea0f7473947e19cc60fa484547df88da16ba3eec6c5048e44ca3ebc31d1bb1142e281850a8fa7005447847bf8a064a7a332c4d50cc90bee18f82fa8f4f065c0d847a589ca205a31fc63f277d1e4e2628479102501a62c88793155e01a453d846d158501a61b184c5072a1254034831d15864dcc41b88390fb61df43d4810d032602e49f58a570fae29140ff942f140e17d428b4793833227523c4c0ff12711a6e3c48a3904e21a6a350c67904da1a82336c53b04e219b23c8c19908491e261368277066d1dee82791e5208d0fe61fc8b8f1c7d0fe63f583f907da406a35cc7bf06d22dfa347d0530cc2441a332c30d0cc9199e34a852918ad199635683830d2a1fc4198cc190662208a31fc7e70cc918c629f871d239d16e62318af28ae7105c2a091610ae6115a248c4cd0921152e26a87f08a4715ac67c45178a66227227ec4fd159a180458c44fd8bfa17ec5644421884213f42ff89ec89fb284c5cc435593ca28f42fe8aa68187289c55240bd831e02f41aa80c2899f04bc53d4355801a04d205ec4cf031e0d0c4b280bd01160aac01f84f5198a479c0d842358e3a4d3a09ac08b026a0d541a1800b0bea08d462144cf868646aa22ec41107ed107e79281691c85107634a83b08773131431b42039c9205747b941c39d0a05747ca414793e605cc0b58e02812f080c0df814727d6025c13381c285af048458541b385ae06cc1dc80948393051c07d9237030e07221dcd2370c21011604d80448367021c0d9845d1842151416b93d1030614d41dc80fb01fa02fc04d80ff0442004c23e86ff0c42107c92e87230252133c20e863109f9107e8858ea9003a43021dcc1b308ba30849e882d70e4a107c37f86210a42153c86083970a9619f41dc848a883f06cc22e8183010e088408e89330d1d0d3639286e50a9d0b5e20f845d0366060c9e88087083e06cc29a8375073e30842a2834d069648e4948810d031603ec07e84c1017e026c07f8221025211f437f86210892112c26786a724b607e42ea85170b720c247f482d7202a148c12290808b73199c2dc86328a2f119428b86df0a5e0684412441fa522107c2d74611830e2c2220fc0c903660e541ba839f07164a4412386c5074e1c7c327841f061203ec05f8b09030e181220fc20f202e41d414187890fa611d483283f51cb106ce19481b3065602521f7c63f0ca2196c331911a87ab07bc33b41b388ba15149e880fd01f61ae404d80c1017e2c24009847d07aa0604a01816f0a6a0d4c3bd84cf083a112c92d81b30cee07bc1a741b38c2208bc0d981f487ab03ec05f86b9161211f400993d1030a107c1f783d512891d5e01a89048d734f4404380fd01f6026c05f802900261ae43ab8c0707de0d3c195872503de22cc0a743ef88fa060429a83ee869f11f4a01834f067e08d23abc0fd0136021c07d80bf00521ae406093d10cb208bc19191af1f8207d23aac0030e8b0d949ea472d87ea4c32001c00318091c2e0018c028363000c0d847058006463a37fc0031f991bc60018ae88dcb000c59146c3800632a2354c00317e51a8e00189d28d43000c4f1469b80062b2a33cc00313e119b60018b1c88df000c23744dd8006137223bc00308ed11d600184748cd7000c5a5466780062d8a320c003171918ee0018aac8c6f000c510463380062d5230dc003174518660018af48c1b000c55a45f380062e9a0d3c003034d17660018aa28b5f000c53c45a980062a222c8c0031579154e001897c8a77000c5c0453980062dca292c00315a5145e0018b348977000c4fc447380062caa232c003168110ee0018a02884b000c515441980062b621d8c00315f10e860018a428703000c5774361800611ca19bc00316250c3e0018abe84fb) (ReplayFast.packedGroup 6 0x2abc8e78a9f0bfe15c4310861d225507260c38a3f023a298c0228aaf0c761a9438d8ab105662a120c3c0450c76061c12c8a85156204745318aaf22e620f43d6829d06bd061e559804504ce2a1496c8a5106ea2ac4298811d14c60aac2a68a74823b01145578ab1023a2a141b9913d064a0aac42b8379071629d45288ab30d5a3134421884722861e0c0c38a3f0a622b920c3c62706de07fc1368249116904760c3811d27a228fa08ec63b030e0e54022811d0e42150c5588aaf0bfa09dc3f7883110721e043be8199139e257c52881ff06fa50bc3458089036a07da0c3c395008a04743908ab1153e07240c38a3e83932ac40228aaf17a220f43d688390e6a17ec1b281c90c7504760228ab106ca2abc31d811d1566150c8e78a9f17a217ec41c883d0e6a1eb40c38a3f03934fb4528827124022084181831510be273a0c3c045155e2a7c5e8883b0e6e20e439a877d0bf614b41b283950c7609dc4e580931042294434f8194823b099c022c63b030e2acc0228a3f023a2a1438e940b008a28fc0c38ab30c760474542870f070e29d496c8a51156214c42a68a62808b18ec0229217043501160e4825b008a502c542425b84b618ea0e4c63b0392096e38e821a8393072410dc04515090726181863b25b229442ae84c114c6061c55881ff15660e1431d869712622aac318829b153d061e0e48a3f030e329c54241c98c7609640e4863b275a2a1410d84bd09c2096c45d8ab284b704740228a3e843718ec9d68a8525b22944194832314c629d412d80150e2e4ea45598ab10a3a1532022c187008a2aca0e4c409139d061e31d888114a209a41be820f051a1d7454f4045808a09a423e411d872a066446989cf04ce07240cc89cf072a234c31d8ab10a62298c46d85b114ea153423e4045872a234c558853106ca0dfc31d8045147e0a3454f85330332273c9d48aab002a4efc8a6884310960c2c8a18a751fa6206c07e869114a2022410d4045823a099c558853106fe06644e780fb111e298c0228402823b4f44558837f153e06744bc828d0a62061c08e886a851b06744bc8ab10a620d9451f93930c020a64049819910761d1414689cf0e6e29440ca829f0616298c05c8a7484cf2ac437e83950c762abc4698267147e1fbc41c877d0a821dfc54f89cb08fb4b645284267955e2ac4298837f04ce2944138847d14ea0114435c88f14c511f6557827106162abc558836506fe1bf41ca863b0e8a21bc2fd8aab153e14fc3bf4267872a4b644694045872a234c02281878332273a022c377008a061c0df826710d509d623e82748eff1c848e7469f8d3e06c408984088d3f13948ec8aed102d135e049828d056909562ec83a10d3e0ad210dc1ff0f5a1d7c3bf9201032a086c1818c2a84a3135c9b941f7882e0ca407a80af017e02ec12a82510442188c0e893e3030611443a681f685334e4c300809305311c4e34a8a8c8a1f1c4c28748db89c2005246bc08f1505234e2ed8978916f25dc43ac19d150521b64bb825d12f1217642e886d213e0f7c876486d87ca520c855485da1ae42441f890ca90b70f9c3a4909e8bb7067454245a5826216921edc3db0bb511be1ed846e89bb0f6c26e447787b611da23ac3db08e90efe1ed83be87770f6c1dd452987b647e203dc3db00f510161ed922e878b0f6c1e2414f880a053a037c06f029d117e22f814e89b7136c0a7446b88d6053a036c06d029d132e265814e87db0fb40a743e987d2053a1f3c3e7029d0f961f2814e87bf0f7c0a742c5898a0b12261c5290985214e7ed88749093214c424479386fe1e4a04bc323012d151e33989ae84eb151c13a419f835a067a411c70910b920262a2882287e70fcc989472781ae1c9a396c0330e5918fe1bf863e8ee3054c448428b8cde0a2a0c3c019030d01ae035877088b700cc22d43b38e2e0eca1fcc3f9029d0fc61f8814e82cf059c40444d389a6053a3d2ca6913762b72268c4d11dea034c74044d181da37aa09bc9730c9e4dac4c187a5029e1c8429b89770bf604dc1cb827704e225ac4b6800712e21ab44bc84d10ccd1e964b9936b0332255432787a48f531c142a9478b80ba50d237bc5532276157a2d3c6050b5e04fc391813107420d9c0fe86050f1616bc184828510da18ea1fac20106ea0e241ad43559f12053c1fa8e1a80e301c40a742c58b4e1ea434a8529065e1f6c9db40c386aa030a160c36f058a0b0434881b50dee49d410d468d930e1a32328c0fb0aa50fbe1f78651116e216a0c4c1890361233e71e8e410cae391245bc6510cae197482441778af205da459c3dd089e19ea457c5c5114f09841ec4891a48e06644b948738316349a435c0ff128505960b289251efd059e0b3817912751db62e985c707b90f8e1f1814e8b97060c0d885cb0ed9209e3a5882584c24a82034c6b900d2231a3f0c7e116ed20562158c288ffb3a140b48f4a883f107c3fe86531c7a05a479047fd9c8a05a479347f184c213aa3cfc01514d22df44198b7687f7053c1fd8a0b1121059e73f81671c251c0679981691cad0bb6176897a8deb183c090806b17250f8e1f1944b1c9a0fa482d46e391fa240a28fc7ed1d82109c76143dd881a0f740a744f9864e13e2198c4d5066113e695182b489e313c41c1886a89b30e0c26c44c38d2a130a19cc6f50d2e0ce226cc30d0d5a1fc427c882509e2)) (q (ReplayFast.packedGroup 6 0x3a0c1b38175121e3a1c43083b725522fba1b5c32b06d605d60ba861486d716742f3888d045e148a1b3c6550cbe3a14740892b0677151c0ed8faa85d7182c27080eb01e2176c16f8e8b0aae0bac72f825d113a21d2188c19d15150bae07280811cbe097443a82eb07ba1de403086cb08d207d2175c5c90b3a4afc0e942df81e203640758de885ab39aca418e7a853f428486681b91d110a3673c94831d0d099e5f1918683b307e40bac77907b9056e35786ab16cd05360ce86b8816745248c9886280f301e471c83f11c7901e61378fd7203901de03b8fb51c3e0b5403ac0791c3e01dc7da817500e901e670f8077009a3ea403c838d1f5901e670f804d1f52013c7d885d300963d8c03b8fb50db61b547dd91d11f7901d67d7814d084601e403b8fb501663ef43668fbb0daa3eb470f8033000a056c06480750e821f4423b864f0c420c94125415b80f2154c0768e1e829b01e470f81b1000a0a3470f8faf000a05347b1803300ee3ed40598fbd0d9a3eec36a8fad04ce032403a87430fd2056c9cc8f0a80f301dc7da80b31f7a1b347dd86d51f5a0b7c7d88faf000a01e40d8814d273201dc0c2414d9c3e00cc03b8fb501663ef436a8fad04ce05ec785848501da13748e6807480f3387c14f8fb71f5e00cc03b8fb501663ef436a8fad084607b403c8fa90e7e1cf42de919f229e0eec02b81d9090a3d8c1668f0b02f60404132814c85bf01dc1e1840a81670a7c7db8e1f00ee3ed47d780b306750a7e03b85d508b90a6603d82990e81056e242815b09b9099e16f826700ee3ed424a82eb0622387c14f8fad0db60cee9638fba86230bac03b8fb51f7a1b543668fad1f760ca431042eb80ee3ed4266829ba4ae06c2133c0771f6a133426286371c3e01dc7da84cd0996099c7d88faf000a00cc14d8fbd0daa3eb47df838d1f5203b402680750aa61d0407d87d1089e113423a864f08890a6e03b82df1c3e125414d829f03150b7e03b8fb5092a3edc36886d70dba3ef47dd8fad100e07d214fc29f1f5d0b567eb8004853f0a6c7b1804b04ce3ec42e2815300ee3ed419180b323723eea14dc2671f62095c14d82671f623ebc019800504ae054c03b8fb502f60a7c07680750e7e467c3f28fbb238e07c2133c0771f6a099c1f6429f8202011c0268fa905ea054214dc2671f623ebc01980050b8a054c03b8fb5031a03b48e281ed1f763ea43f2804d0f721d1c03a428d81da154a133cfaf0066013c0a982670f721d1c03c426780ee3ed43f28fbb0066013c0a980790e7a47dc24b8fbd1f7e10141e285b7092a4b120e3c0330b1e0b540d8873f08460a7a03bc1c700ee0f7206ac28d1a7101de0028e1f05d6071c7db807710a6099c26f84e5089e3ebc76f8567084606c40b4815d1e163d8c06a926a80ef387c1338005038e3edc14d8edf01ae3ebc01984750faa1d1c03b429b9c3e0c4413382eb09be139400281c71f6e0b7c7d4829b1f624c7c19d8faf1ec600cc1af842311890b7e70f804d038e3edc2d98267000a3ebc2c7803307b6201417f82de8623071c0fd42eb9f5e0a6c7d88e1f0066071c7db80050622200c402919f05fe4774211836702a60baa1b3ce1f06be3d8c25684e886bf05740d8433b8b5a113c7dc431186220a6c7d881c71f6e3ebc2c7800504ce113c98d8fb90b5a0f6a188ce1f000a3b7c06b86508537071c1e183dc84cf071c7db8e1f01e600120e3ce1f000a099c7d8804f07d23ebc019829b09ca071c2b085bf1f5207b47d683110a521ee43a3817300f10c46211817303610b7e0768d38838f099c7d883e91f5e00cc02780ed038e34e214dc0ed05350a9e019804f08b601e42b0873f053f467c294429b9f7e099c7d883e91f5e00cc0278d3913161cf47dc91f710463ef42dd840485331f44237428d8e521cf2133c005080e387c00e8fae84b712ac38a424b8e4a3efa124c887085908d60898250843f0a141b3833a843b2bdc786421b940a27020fbc1f71f3a057474a41f782ea058470d41c98eb24cac45841a1822607ca048cab102fa2a140488a3f0c7609645598375055629d435681a1046a485c9d68a51064a273c531857106d613c42a641a182fa2a140488a3f0c7609641ba82ab14ea2acc55781c9139e0cac8d591a514a20d1c2988c4d0a9a210c531875b0341072608e819712f102460be8a85023a25e431d81c904d62ac41b781f704362abc0488a9f0a660ea455983850c4e15ec334846b1152065c4e7421b823a25e40e4826b02fa2a1431d871d242e0c94095857120ad07de558817d150a18ec2fa85fd0c022abc54f871d275a18c46c3864683932ac40be8a85023a25e431d81c9155e065c9d689ce839317f408e897904f2193c1b7817d150a29441c485310fde02340cb88391076273c3be873722760cac10f819514c615c414f824a830f4b0c18d8bfc82fb04740ce8978823b0474531817d14ea0a140e48ab3070601145578ab1030e28fc2fe81f7150a0d9c2b88a4f06121ab43c787970e660b7c1538c9d02b6043426089ff139d05f60228aaf03922acc5588187147e17f40fb8a85023a2164528862704da0c7c2b8862120a20e9c0be904a83ef0114557811d14c6061c51f81c915662ac41bf88668393061c51f811d14c60114557863b0392294413681f70e362ac454285fd062208720fbc63b0a86061c51f811d008a) (q (ReplayFast.packedGroup 6 0x2dbc270811904222dc2231c7eb2552236c16b433b8d1619442f18887006a16842ce859f0bc20cec2ec86470c9a198432984630ff21a5482b90411a3a4094828855729062434816464d8c9a207434684e109791a360d8812514e23d5c45f88fa8c9b0c9418f832b01fa03ec09281b1010211f494080aa8c8f1a2c2f188870b4216742f0856d0ad618ac96c8259227a469432681250362107c53886610cb63d52320c6ab10f10cee2f18887154219441b8868b0bc6221c2ce85e10676191c0d882350c81191e09892370de2282c319433b8d1616742f085e30ad615bc34686c10c8e444c195891301f61de419d86368c8f1a3444386470d3e1a3c96c85468d3f1aac554468d8e36444c323468b8bc61a2c443846b12ed1a2e2f1846b0aa619a62ce85168ca30c3c2ce85170bc6221c55346378c6619843299023003a3912319c63329060fa47324633a11a007473a462d879616fc71881b91fd918567cd815d1d1517e622783dc8bb7066454345d3910e1f9a2e8c25d213116ee0dc801d219116ce74890eb003a42a22d8c1b91f19069e9f1832927e20882028c0510ec2069a2bfc57f08cf520c233457f9cfa007484a428d851a432c74381b9213d15ee2708a1a8acf00747514561a1e6007474c453581ee323c741451fa152423c1f68e668a1f007487c44ff8a5a097423c850e89e711e412e86950df513c6194801489bb136473a8e8f07be399226cc4d9214e0fb484644d984de06e486944d7803a3f5c85344cb9caa0074830412980c202ec22482210251130e2ca859b213512ee0028d01007a397a146c28d21220fa4734428d803a0a320adc15b118d125e3f688150a3d11f623e816902aa385a23ec87b1e090cf687490c713523e4a0b8c083024a06c40b881691e8a007479c417182e209bc7eb8f368413082485690f1003a3a5a104c20921463f5c736420987e209bc7454083810614cc10481b103320cf4104934908b7491c4b9433d81064d24299820903620eb42ab833d0fce116c851909508cf0fa4736433d810614cc1d69349041206c4143851d095612b418d82fd0e9e019c19e80fd01f602245b2808100524bfc0b78959021a1a4418c81ca875b13fc28083ad010614cc10481b108ce12d418d92d522c605dc07e4467810615749a486bd04ae205c929867307d50eb604193490a66082418d81b10fce136c1d6845b84ba04721d6cf8102be417a18cc7730ebe20f47e942d780f2407c818801d1c7d082604184e102820822041c0830aa64d24305408381060c640a08289063a0a1c28183d705ae2e2405d822100521f5c2fc84ab067a1d3a16bc08307ae0c64144844f0a6a13d407a408386320504144808309fe140425f86bf0d6e14d42c282d6863302b49a481df0e45020e04180a726d2020c0538289017206cc39d8222815b029c9b440838632141c28284ff0e4a1c7c1c38373270213cc1d68145028614d404184f5087e227c0e240838286051414389010b0e020c056843f1172303a18cc319063a4da2226c1b91cb50f1e245825d0a71088e111859084bf4dac0d9936883bf077c9b4936b075e0054216936926d6077c1d78015071e1c4435d86b503660f1c31c844d063a0a1c06088a12866238412f8341163d1136301830f09ae19f21e3c5910c5a1c94111c6f10c3a1a6c82741dfa6d6077c111936918c202520efc22326d2077c04a4223a6d202e49b4842d26d20cdc29c831d0a760e3c0d98711147207fc11181b5246e03f407d81f101020f1c44544458a764e9c41c877d0366272c51c442da46e10b421dc0bb01f510b6110842d026603f2216c31d03050b760a082dc8813333c048430789aa1362063c3070876031c21243078c0a103c18386ff0c3618cc2338531061a4f22183c30f060e16ba1e2c621081e049437f8f3286ff188420781251ea10d5e813902f0372392a17bce8b0372433a063c6370d2a14c425d840f27f9028e06386a2803f007c00880a2818f06c406385368467018445740c78e36276406389d113ae04741b884c315aa0942063c71d018e1bf421b89d706e2273c26182510232271c08689c505ee15fc2e889b4818f031c351421d811a0df20e4c2ab0295031e0d880c7043a052c42c81c92369087606381b10a660ea41e28533039223cc10e857303a6475c4f440c7836210b429983a9078a08cc1bf805d018e1022119c3c5036210b429983a906fe01641ab8375046602049b0442da5b210dc0a581b10a660ea44ec83c5025a10b4072894b039110b64b483a312c510263a881070291100e29980fb01fa017427a8541082e063c89443c5829606c407e923709ea063c0838751068a0aaa1ddc9ab17ed0ede4c3868d13d50dfe299857311390df60ff826d118503be07786610e590dae269836a86f31fe42ed436b84ba39821b3d13b121e4c8216fc2df06560bac15280e481b303640788de884d704c4135836b06ce0df4305436b86ce182c098832104d646ac1d381db1bba0d041b542eb81920bac272936b05d61394098837904d70e8413582b486f30bac27283671bba0dfa1b3c59104f2049a175c2eb06ce0de41bfc131074209e41358591056a0df642b832b074e1c642d3437985d60d9c0988321262a0e9c1d0834104d60ad40ed836b925623321b3c2eb275a03c406c80eb05d61384064832b074e1c6c0728de906d6) (ReplayFast.packedGroup 6 0x8662ce859f0bc2069c38f851708421c842d08005088600842b6856b0432121c1cf80e107121604269862709fa2b3a269d105054241c2253c721000a3b3c76182a1103a0382251c5e10b3e16742d080210946134c28b84a7090e0382253c5a1034e00142cf85e3094d13b636d8ece89a7178438f44a38042069c2f184a881c31c8448b80e08887110c2f085910bc600840d3859d0a2e41742518aa489534174836826f1ca1110e2f0859f0b3a16840d380210885129e15084958ba6427a221c005090e29a4150909f2072110c10a83970ece1e1c14180eb1d0d121e990913d0e41036606c8e8482af055c71844838b66407217bc2f72145110e01e810f0bae4d9c81c821521fd0fb600284bb051a4d9c1e5d05d20d206e472843678e4a13bc1b386fe854717842c885fd0d2a0e02131c69707610596018844326cd01c60388ea880f31d940244071a18206e4872406d80da0fb4137909480db39f41ef8e6c80a706e486c403b8062110c238402180f207b40d385a10b3a178c00284bb0042084c2388763229e47dc03881650bc6069c0f680790b420014029806d0042167c14684bb0b3a084c2388763229e47dc038876b0f6e06e47a08567007501c672f8fed210e01348af82cd0c5a12545f186af053d0086029806d0b42069c002807903da16742cf85e30b121d34010909b1cbe3fb484f8f371efe0854321894f21420bac25584ea8043014c1e1806d098216840d380050b3a167c2f1856b02ca01c487f833d00423d22038c1a703da014c3a6816504c601b42d084bb000a01e42ce859f0bc6162423882150ed60bfc3db807100e6054c2b383c109d612ac15184870c8d0a8e78a8f010c863d3a131c04d00963daa038c2eb00e2098c0d8416580a601b42d081a7000a01e42ce859f1d063a1c6fe82150546121c2b387c080a716840d384bb000a01e40f6859d0b3e178c2b7858902ca174c0298e831cfe11c4241876b0f6e129a029c165019609bc7fb90e908e21d8c8a788f921d6113c77980530dd60b342de90ef249e08220b2c0cb212e426c72f8fed08e208543b1876b229e0bfc47c909d089e3bb43758ea50b7a134c850825702c9032e06590971cbe0fb484340cb819609bc0dc90c2819739bc1ef8e7e80db060406583cb00d9129e2b383c080db16840d3800500f212ec2f1859d042611c43b191f7229e06c4277806d09d5084e109909a80db12540f681a70bc601b47378e3100b618b2036c4950bc6069c01a807903da01b40ab88f901b218b46b690cf0aae05747c684af09520a7c22585bd0ffe3bc21e5c59d0302178c131c51709dd055e7f681b91fe503662dd909c819706040d3859d0bc61d34065850302ae4b7427740cb8b3a22742f181810e9a00d40d880cb01b1090e25384ec8197069c0658bda82af06040d884ef0aae185206cc18103621d340d3807903da16742f085e3046615a4121826301f60f2c06c815712fe195484e4157834e178c07d80d90ace263203cc1ed034e16842ce859f0bc2178c2c48077203a40e403c90311fc638f42d9874d1ee20084790818102ba055a2b4c90d09d5055e3a68f71206a40740d489d502ae40ec34085bd11ee015c2fb856882af0f448e44021890e055c010464782ae3e5a2e9ce8704de43b206cc07101b238f22d9ce3d037240a22b3c5e30947097404844638ffa195420f42138426431a21fc5fb039510ae91b8a0a87973e4c0ae8e8285c7136c34b89368423218414641a78b3a17842f180350422164419d8aa508be25fc0d383f1084e007406886331d1e3a9c2ab80fb246e22ba0d3c2110bc2178c2d0859d0b3e069c14683cb13aa18cc21f842b07d23f0c80d82e320b510fe1948a69087e388472e82a307ca37e40c08e60887f3f5c1f48fc321120a8c0c08f348797178c2ce82110bc20cec552845f12fe069c01a85a10ade10fc0f686330afe03ec07e83cb07d205a40ae8f350af23df21e5c153154a117c2c88bd31c42397471c8e2d042a0f9402d93091cc2399c2ab85550896146c72e83e51cc2016c2df84eb22a612542518e0f07960b543e1877700ad10fe2f1859f0b3a08442f081a7051a1684319842b07d205cc82d442b9c4238e472682e3872e085415087a5103a29a20d3c2110bc2178c19d8aa508be25fc2c8859d0b3e10ac7eb82e313aa03ec05d85c909c2069c85542e38bc617842cf859d04220cec552842b1fae0b8c855874d02ba3e1a171c5e30bc2084419d8aa508be25fc07d81530bc617842cf859d0b42084419d8aa508563f5c22f897f0b22030422785c9087e135c16b8fc70b66085417191d927563fbc0b8894c887f178c10885e106762a9422f897f01fa1d342f082110b22178c2e4833b154a117c4bf80bf006a10fc130855710c2502c3fa443f9ab200fc8f3442b88be25fc2c8803517a639a47328e6d0856378c07d80810b92069c4ea84db1cc2155c13041a78b2213840d388608677178410886690b2108462f185a10b3a167c328868b042210fc99d8089067614c4231928710761cdc3b9810d0ace0b1c192832926d1159e37f85672171118e2fe866107021a54812801d1c8d0cee2ce85170423178c443833b0cfa0cec34585e30b3a08442e981b101f618cc22785c909c2135c16b865b1d41084619d868b0ca2178c443859d0b3e17f43308a3d08c61fac95482d7164e))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac0388a1b09560ebc391936b0c060c3c216867d0afe096c049889303be0f1a183c32305ef006c17b42ffa3061dca17bc2dd0866179a171cfd707ca0fc472e420b830e19d410585dc85bb006c8c342cf9fae0fc473442af8afe0bda11cc97f12ee4e9c41c877d0bf6029c2a9823912d602a430e809313963b6438d89b9131e456442b89988473029c11c89b9055e04643d0894b133d0abe0b18998847309642a940a784720b3c4bf8553242e0c9c18180a712ee14bc4b8896f055e024211cc0a706e206c44b886ad0811029e167897f0aa61c7405382390642485a167c2cf05ba0b8c4b6934912de25dc003896b22b20242171c97706e20b3c54c82dd10721df44e5894b12d50b764bb8371153220c48a0897107063172167c97706e22a644189141059e0b744bd872b12e10b7616786270c4625dc1b88a99106e1ccc2a9835905ba215c4b642dd92e225bc8fd86ad0d2e0c2437042cf8c4e188c4bb8371153220dc399852f0aa60b3c4b6934906b225bc8fd82e305ba06c2171c31305c50b3e4bd9349059e06c44b7869709210b3e9a4897b12ee17ec32786fd064225b44b78fd50d561a5c054861d0802059c4348ed4858f195c2d6847724fa0f6a157c119281d0a8e1b882348543006c1674275811a154a134c8910361097e2ec83a10d2e1ed2038c6210dfe01c212dd06b089a419a11fc74d23920f2211dc5f30c3620cc232421389be139405189d103621d7457f89d883bf0e5c1ab41a5861e069465381df0425086637f84e906fe26c41dc88c0842702442d487df0c19073612e842e834b0c3c0e681a50b5107360d2936b03be14c435481a70e1626f412f83a104d24b6415a41a593b606920d3c695012106966538c6101671b942988605034a122c335828526d64aec05941a582fa0464a0785ae831319cc14581a52319061e00d92be82cf18bc30e80b482c70dcc192913d037e4c8406e937e82371a544c040eb8cca055418340e18c66084a03cc07902e605ac6fa40799c6e05a478d40498f5e1d9408d403b809a4db447c4023806234e2010c46b08be2a9200dc59d0036145c011859f007616840d38005004217841d39103267a08541f080ea803700ec2d081a7000a008c010859d0b3e1ea4881910b042a006c9b481b305460ec200dd345003500ee01181a72079008e01081a70b4216742cf85e10bc615ac070803b0046155c03c804881d72a343d285fb047e26ec5934079a46e001401a80fb1226030407591af0426120c1f6828d07960b343b18769054220443cd80791cde05cc96640798dfa059a024c5a1034e00ec01180050aae038437e85e3006a00842ce859f009201e41e1816307da0a343b188110906059e0b380d90e121b3c14f41678bd216dc314416380f20f0c2f181a700420f2a03cc5e30b3e16740d38021006a00ec01185570b42001402485170bc201e483990690e9a030c0b38f770362057472840798bc6167c2ce81a7004200d401d80230aae168400280490a2e03842f0807901d6432c0c38571018633c40b14187a1960b1c2b840eb8a9208cc2e4844f0696096a03cc5e30b3e16740d38021006a00ec01185570b42001402485170bc201e477d8ef10e9a3b6c0af81b109c2282c2b8801717fa08ec06140798076008c2f1859f0b3a069c01080350aae168400280490a2e178403c818701a603aa0c3c74d0b3a167c7438e1302be06c4061816789c2060c5058571002e058e15781cc80f312ec1f680791cdd0126068906f213643fc01e93670ed60bfc0b190c704663bdc0248e8282c70f0c10940eb92fe021e4bb85fb1301008e070803b0b3e167401081a70b4217842f18589000a145c0118087095212ec24a93670ed60bfc07582d7042a28f42dc825d0db6425a075d09b21d21fdc741408781d6038401081a70bc2178c06583d702c6021c9f68789125a004413a41638bc6167c0d384950b42162401085e10b3a038401d80231376265a075c5e30b3a069c010803b0a2e15ac07580cb265e059c0c440eb834e178c07585c9019503ae01085e30ad62104505932f10e5008e28b871b004603ac84b90ed20da362c0b18aa510c209741bb818716ee0c2c5ab4163800a083c087876b0f6e1d9c405906d21da0a8401e90e91b16058c1e086cf0d2a43bc30387090bd243aa0b1c5fb04ba2de459f830b06ee061c5ac40eb8e360de2047c7f911a5008e28b80c90152023c0118a3c811f1c3404784ed092d00ee01085e10e4a03841c5803b034e16742cf85e322fe03ac2c8830f0bfa0e0420e87f921d903ae83790ff0db643a201dc5a1034e00842cf85e10bc600ec1b39072807716840d380eb01c200142f085910bc600842cf856b04323a1c146874d1f2e012c0b18913207200ec3bc903909560bac139876f0cf108662d085e10bc600841b340eb8b42069c010859d0b3e17842f1836721fd03862ce81a701c215ac2f1802120de426c2d080050b3e43fc01e9367206a1dac17f86db1d0603ac0dc843d067903862f08721043216742f0871f0a2e0dd4070834301ca18ba1a1c0fd01c317842ce85a10042128c2f181a70e3e167c28b821906e603841ba83430aae0014221803501524b6407d85470466134c210c655090508662ce85a100421784390937f0bc216742cf85e3034e1c7c3908517004216842b58219094e110491c82ab125d) (ReplayFast.packedGroup 6 0x119418983c4801b000c2e38071001a01240ed80468093006c2f34047801a003c2a9804706420e1c1cf93810686000c0f581e100e601dc07d80fd054a022411f823b0dfe18848128063202a391c024902c80e70ad409880710b2209b402fc6190a4a169441b87db0b1a0e02023c0710b22011c098869a808f000c038800f0e4a07ac0a9824b1c9600c403d873f233e46ec81380710b3614a40878423041e088a006c00300e2171c0078553008e017c38f838b227607b400692d9235d018e2988318801b0064006806310f9017e889804780fe011c0be86a4808f039c00181eb0262054c2e385d500e2164400785531f9e46bc34d804700be01dc04a82950e4a01c42c8869b001e088c725902f1dd6108c0188073061e1cfc3a091bb0fa206dc393873081cf000c0f581ed003604c403f81530b8e01c42c8800f01ce179c39291af0d360f4c7259019008e01dc963816520ad039e038872501cd02e61b982c8811b0e1c89f93148007000c05c816f011a04c418f8325018d023615a808d061e01c42c8800f0aa64aec1be408d865607a2001c16f01720c0c038859102fa000c34d808d26d2180c29882b506460ca42fe875503fe19ac07c8472811b0c0c0464003817205f40b7830300e21644001866d011b2a340598790800702e40b78303001e154c9e880710b22068c001867d056a09c404641a380e216440078553066e14e4222936882fb01c439240e78722039a0b7c00f25b2154a05cc0b90b3a07c40b7817d034601c429181a48347003c2a981f1034602e20d2c0711992192445c85f103aa233403f417d801e154c0f880b902fa068e11780fc82fb05bc038859103e206d4187860316360ad20b7c00f0aa607c405c8195059502e60f8800f0aa605bc9e8817d032a01c4392817d034606d403882dd26d201c42c8800f0aa60c3c3018b1b0bfa0ad483f90070f8e02d405c82d30cd5068e0d1816f02fa108c0388591080e0654392936902a60c3c30185fd1d4e42f415390e2832b01c40ca41a3801e154c0be807101fa03ec1529369032b27d41d3417d82de16840078553039e004439d416f8b4201c4007855302de05f41d3871f07160e7c1b988ea82fb05bc038800f0aa61c9496c822282df16840b780710e4a4f840be81af069905f633e80710e4a164403f830f000e17ec15a904f04e216a20b7c071252645fa09fc7d106c1044616581f480e3069403840f986e21b9c21c4071861e03e408885d900e216bc09f817d061e003c2a98831106e4504399872b0c1a05bc32286a282fb01c4187837100fe04fc2d7860503fa3572088c42300e20c3c08888370e6605f4098816f036105f6088883100e20c3c1b8807f02fa04fc2d781fd0c0905f6038807f06e6044441b873308460c3c007855302de06c41938253227505be09f85af034e152c0484111861e03e60d38fd280e303e49a481a5001e03e42a98859056a1b0c0ca860500e205bc187811103620c840be8d550c190446088825e82df1b0c0e081a30b3209f2038c071043203e41c3800f0aa606940ca8321246e146400881390f5620ac8aa81cf1a56139a038c00f0aa61614038812502de1462038cc3f00e105f60be8070832b252c07cc0f90b5105f60a08c2081f303e40d2813e81f30e5400786fd0e46154c07c8127916603ea07cc0f9061e183420a817c81f30e5437e807f0bca096c9b440f5882e151437a408d8a5a1f2c2c8407fa6d2003c2a981b30e46023403f859101ea187437885a9209e09dc1d040f5801e154c2c881b30b0a30fc07a83030dca0a2427a80f90d3624b41ab40f5801e154c0d980b325b21a6a059d0190652148203fc08d0a8a003c391830f0aa606cc03f80b30b521c2c12a40b3801e154c31e8349093d01fe007855300fe16140598289065213d407a80bb145e00a466091b6811b003c3918153048e1b14046864f221a3aac0938fd709ce4462093c47526ee01ea046c247001e154c39186c50366023430e86f1016902362c882470d8a4164886808d0cc60cec891408d848e1b1482c85910cb619843ee918d0169020ea418e10801f182c0078ca70abe04fc093836d011a0ad427c863d0c0a0c3c8b9883103fa16bc0419314811b049c1b6860b011a157c13580c903fe08741b986f7064e0c3c1a38531058204340ca8c650c75087609381ff0c16003c65386c3011a04fc374855f04d6181410e8321061e14c434b82970c42154210ec30f0b5e14c42a6408386822332007c60b0abe020c00785af064209d2007c55f001e0a5438282cd0b4d020e10e800f052a16bc187863b01061e8210ec55f0c160c841c587050b22032410e8d65056909d6640860a843b04c41d0830f04ea0df2007c3790192003c2af8605061e164409884f9043a0e821bcc3950c150d9e70e815f1cb50d660af8e50808707c40fc804327610d2e29984170a821614427875709e90d0e12d84e314350cf6443802112fd0c460c7802885df47ec167c31112fd0a3e12e88b684b715ec03841df859e1252041c60502320242038c0710642286c0a09381262a188437f83c909560a32038d36b03660c8c50d83af0e4600d40a0818326d6043403881df01061d3c1a580fb04c20aba0efc3af0e4613040a0828f0c42153c290839705de11cc245853b0d36219424985910bba006c1e38609142101c650d83af0e46)) (q (ReplayFast.packedGroup 6 0x362038c923102626440df814b00e218ac67e4229a30a0842010c021045105360b58dfc804319d401083dc80fb0d0403e84ea80430d04010883f00fb19d40108341042605fc0ec4045819a046a010c229068200840d88213008a065433a817d07ba0b8c0c182bd00fa188403b831d02990b8e3bc818103f10af61098675086e17d4005819502fa03e4260803503060af4171831d0d8a053403b42e38606084c21b819502fa15c413d81e30a7a2c1215ec18305c60c7447882bc85c71b141b48076857b0f7417182bd06950b8e1828972857b0f742e7826184f601da022c021036208a4109867505c61de491b83d9257a305c07e4021845219c433a817d068206d407c835706ba09840228a8d00422dbc34a83270b4601f415e402186ae08a40be834101f206d433a867106ba01145468261098217d40104327869a0c9c07b948321b50c9e84883e721610086296811d0d2a47b412e883710721f6c3e4848f0912043427d80210869011613084c108a2011428884bf0d4e0c5433381ca84c317d4005803504c203ea010c02102aa0c9c1998f46864f10a41934021804210a47be83e71f050d763ce834086af08a40be877086a305a40aa8e1885c70b8c1ee434da1ee216c8654229868208a40da82b799660adc1ee43279e760f9c79a42298cb218740248229064e003c45b82ef0ba2234a1a5c061114d0c9e1a080f90bea00d4005832701f50d26430882f1e990c9e05f88a6845340141ba8049068203e42fa80351296002c193877907b207d40fc801904520e6c3fd43278bea002c130890d064e469c22a892086873fbc12290a886830b8c22e433d8ef207d219dc18507310cde483905a86673d043a48f36864f185c3a985ee85c719d432c80488197032c171825b8196096c73094831ce10c464488d76851f06e4748427184e2435213dc6ab03c505360a682ec84e3147c1378e7684b7032c1f4801d211108f613d827112d904de09b8980811f22dc469825d011d082e14788d2811f1884047857121550036242800c83cb07040c8831103c907f623b929d1a3105ee7328ff103ce42da08fc085079a05ea042c17b0b8a06cc12d804900360ed419481fd02de06340c58507032a19cc08f84b311b2073c105808506a2207c1c9823c82f706cc9f181b303820a5c25b84b502f64b1c20580cb10ba0b5c07884bd0235064604a819122ed0c8e0e0804905ba254a0efc49503be3a4c00e90aa863306cc22e4213836605bc0fe809508ba19d42ce8659187a179a08dc11b11a5000e1098002861f4eb4001401f803e000a184c40300050996132800285a718c400142cb8a2e000a164d2dd00050b061d98002856b229400142a78ea2000a152c85f00050a6e43b80028533142c0014297a756000a144c7bf00050a1640b800284fb15cc00142778d0e000a13acadf000509b64c4800284d722a400142639176000a12fd1b500050966a0a800284ab206400141d383a6000a129d1610005092e9f78002848f213c001423f90a2000a11dc5370005088e8e78002843b0ccc001421984b2000a0ffc8f5000507f69d4800283d3485c00141db8752000a0eac75d0005073e8b18002838f210400141c18a7e000a0dac555000506ce2708002834f137c00141a58a82000a0d1c4e50005065638b80028313150c001417d8e3a000a0bcc71b000505be2ae800282cf156c00141658ab2000a07cc5570005025629980028097012c4ea407b9a324864011404b8006012c0d880fd24ae02541ee404b800606c40b2804b080e495a025c0030362059413280a301fa03ec07c80c100f638f4685901d2066100c7b8804b038d059600181b101fa03ec07c92570166030404a80a300f647ec8194131800600d42a08533018211843d140f9800606c407e834b036202b407d83dd089e028c07e80c100f6233c073842301920a6427540e7a4ae000a063c1b10167000c299834b236502b607e8003036214cc8ec8095800606c42998537069613ac203889d03a616740c4407f8536000a03dc64f0362027c1db407780ee01ec74480f71d3901ee647850e80ef42cc73580f3214101ce00184170a8246d428b932b15ee148c83c4071864a1c82031c2ed02cd017e8ec8002808f2a0c2fd8a8a805b49dc00140219efe3e343a48f90801f008419e8976801b00f49994003801e00340a9800300e2164409286210dfe0fdc7a98f290cc63d32007c00f12ae003600686a2801f0c940ca400d80e2003498c800d008e003c1a091aa801f003400780470aa601c4195802d1901011e006800300e2164415a805f0656444c0fd871f036a0e2c1cf835d008e04c420c85250b4a0a1413183092315017e1a182b50262017c0068003064207ec0da80710b22011e58d830e805b03043259346801b0034098807f00e21c9435280710e4a000c2c8869b208e1484059877b06522edc36c88b90d3a415a006c00f0aa606cc0388725000601c42c8800f28ae088c34d8423208e392c81e829901e5000e001802d001a031a001c047000607b40ca402d805a4d24016800d02fa02b2016c02d008f00349b4402d9296011c00181db00e601c400185c70092101c0f5800d024a103c37f86211c0e3d0c7a68f3f00c63c44027802c80e701c400181ed001a16441e28125081e1bfc3108e071ea23ca40bc86a0808f000c0f6800d084a) (q (ReplayFast.packedGroup 6 0x464133804903be19640188079179201a20bdc1a302e206cc0c0842b065205ea0dbc6a705821ae20d5c6950d5e1aac5ad418181f60f74093844f004219da0bdc17b006215fa0bdc0210afd05c607e817105960ca4234417181fa027c04a80fb034600d416585f5001605c40bd83dd0a460d2a0bdc523009105c616581a303660534215866f03a505360d181b3067a0f720a3c1b30f3d03860c3857e81a30344a41801d1c9d034672683e920b500c601c80f9006a03ec01885c50e9a17240d9834b059606c409291e6806300e40c3802f00f202bc018948307d2399c2f481871cce1be471685c703da0124726817d072e033e31088f1051900c60578187005e0324067908f1cba00c47e182d903d64ec47f5820f02e100c60648031042a11c43c287671fd61e1c14181ed066d033e0578187005e164c00e84271cee033c0be8621051a23c41cb8e4f07aa06dc71182bf007a203440787b70e5e0f0434c81bc819f03f401782dd00922a940ef85ab0b8e089499f809d1c5e0a349d881ab0d0206dc1d540af815e520c00e8e3a815f38e41f4901a80f301e41f785f901f501e601c864f023201242e282268073068c09281a301a2060406780e101f6012c0a380791c7a00142318dfd01b6053401c844f03da11c47378e310ec616fc02d872880f303ec05786610ca6197403a8df51796107c72080790b2a00e40f6844f1c5638ec71c84271a321ec43dc914f0e5e457c41a91f3043e06ea0a3c1a3009603244178dfd1be605ec6fc40e181f6012c064812501c2051c0a6882f1bfa38042c581fd058e17e470241fd884e37e20a6c65f0cc23a020a3cdf51c7a390432e882e81c307bc310814710c2036c330807881b7053472840cf8346060402580d1019e049406d81fd03de072433080e083fb068c09280db01f606041ee81a30096034422783ef01c320bc310834910c203bc79f40db819e068c0c0804b01a203240b480791e4207bc1ff80da819f068c0c0804b01a2033c114807501c207f441786211e5107f62ca803101f6032420f844f03fa013c69c873f233e46ec8f985ff0a5205a478e4229819e03840d18181009603440b482290346012c064862106921cb479f40cf8346060402580d1024a033c0b4804b10c208a607d80c90cc200142318023089e013c7a040cf8346060402580d100ea218401880fb0192107c22781fd009e34e439f919f2376033c790850d1e3907f60b48f1e804700c42388765004507260b481731e5905ee21381fc828f1c040b58e0681b71cb478e40d18346049406b80fd02f6036c0c080d1034603ec0a3847d01020cb46f2805d00520ba408381c901f21c840da87b30562146a0e4cea702d23d6a06dc181034e068c06d80fb08fa087418480810296189405541818e7203ea0bdc1a703461d6423e40e18346049206bc1a301ad036e0d1804b034e04940a3847d073a072206bc003009500be01780e0814f029c4c0405f93aa0bac4bf402f80be00bc29a856080bf00bc06b805f01b63a0c1f88e8f01f23a9a028c0af00a1036e01780d700be09bc00e90e901f2440a06bcbe9003a365202fc02f00be0b2c068823301ae3a0c6f680db00a1035e068805f046600bc00e8ef70596034c028c0fb10d900be1658e65045a426c85784d70e9a09c422484471dde096c732909b01ae42dc26b822d215e1d343bc8ff1049e08a40288f3d005e05ec8104051845a42bc2e28e652136135c0d880490ef23fc406b874d1f0a3f5c0c081e9099610ac46582d1116e01444c084ff11a509c6732909b09ae08b4857874d034a096c5718271030e00b2138ce65213608b485785c91dde035c7eb851d085626044bb897b01220dc4279425b836608a40d8422d9cca03cc84d42299f0a05747324211853e077e16a801d07d2424a0dbce3b1cea08547114177a1ba03cc73e41718cb61e12037c06f08ba032c038c5c5009101be22e828902de19d4164806f036205f426d825b0856017c08e87e706d609740b4815d02e23ce448a8f8080df0a240b78675059205f4065842b00de02142b881de80df05bc33981c1258e167c34e8685097201940be8621010a06c414a80210c9e017c2818eb5075a127c07e80bb122a4a046608177015607bc10784db13be01bc0028e27003a3f1a037c2d7019201bc0db87670ed61e1c3db827f06860914875910f0a1a3a42037c06f007a3982029c3f900a6008426e865500e104662e0804880e309c428f83df051d01b63f3843f0fe9014e03690ad00a63a5a000c0fb0002030c038802101c101c600080f9006a01c43a580c30015040e40081b080e3000405d807100224b9a038c0f9006a145405f8824800302ec05f80f9004200d400980710052000408c81030e960f740248227045208849458210845306d408183dd05ba47aa113c63701b2038431b84208233008405f8071000202ec0148013036a03e401a8119044e1fc422883dd0a224aac08581bf03de0d1c8bf85ca844f0d3c27541198042004c0da80f9006a06cc0c183fb023218ac11383ef07ba1de43a584b1021201dc38a830102b5089e0da82a1234a1c8208cc1ef01fa08b411380f9004200d41f783dd0ef21d2c084835b07361f8408c8beb14d101c60088b08800302fc00980bb01f2008401a80010052041c3a583dd00920b742e380e100e208a431b84830caa) (ReplayFast.packedGroup 6 0x134477a8051213100662588019152d007e00588d30236007c015831d25d500ae4658973130211b44b8401f8c4242c474d801d0119002e195801f0056068c012800b031205e494492a50c4215c41ba8167012a003c30e80c321fd002e029894b0056068c0b880250016012408c8523005e04e4061400b80860154195801f001600ac0d18171004a01cc007861d018641bc36990f28087007c005802b034605c4012805f00e6017c01581710346009403e804280bf252c029405580a6007c005802b034605c4012894b00e6034a029c1710056007c02986c500c617540d180db004a054c02a903b23f6017a06dc32b003e002c06d825f123e498a06dc32b003e002c01581a3004a327c069911300424cb2069c61d018602d2031c17100561b1400f80530016068c012806323ae034c6e18dc101b6003c87c40db834a0a9c20b819b04bd034e01581a302e2172409f80d280c705c401586c500a6068c01280630092171412980d38056068c01280492516007c0078659016a030c95485712211018e0b886c500a643e402ac01f001600ac0d18025001e09f416540538d26226a00fc32b0056068c0058171004a0e9c0bc81750a8e04e4000400b80c600ac0d1803500aa014c1c48171004a44ec16585f500160a9c14983f5003e1202031c06328ad02362b890f680c70e2401581a3004a012408c85c722ea46aa02ac0530056068c2b280190261014e012802b03464e8c30e8043818600ba015c45d004a00ac0218053064202342e3840b0091014e01580430baa05c4889832b097a06340c5843701ce014c069806327460152069c171047e009416f80d302b6228c1b88bb90c81034e72480df01a63afc774803f2489014e25e80250232014a021c02508160b72015c17104ee00ac44286c5031a062c17a92912692010a015c17702e20094195818b01ce00ac30e8fd525220152015c1710656062c03280e7031a040425e8437004a05ec98a9349011a0dd46b981eb01ca036c015417b82e205420bbc5c5004a0122029c3f900a60b7c4bf41718632009461f81b3052e0c8a031c17d047e018a02ac1a300aa01940a881010319015615281a300aa071a0a6ce1b016a3d9c0118202825313ac03740cd807213aa065c0ab088246fa047c4eb095a0f72042c46900721172001c0250362000c125407da57a4c443604045832a18e46764025804a17940d1845c805708dc0224025804a032c012802b00fa05bc2e48187039d01f6012845c80ef05f433d4045842e25aa015c1b308ba06cc12c8213059623fc0378085011d00960d9802b034610dc0a683c30252009414c8077008a282c2e48017019a0c3c46981e30a7a1e4c4b940458366068c0a68025053201dc016830f008901de0d291470c72173c612404583460f0c0d9802b086e130413d80770b9e0f6403088d303c63ad423c853d0f26188c31e849d233221143838a4c804b05340d18129078606cc0158437006a0694260817d032a03e403e827b005e009403b85cf0d820f643448017116e234c0f1945f08f2149c374853d0a36127420987ba804b06540be8437034a13042ea8a0b0b92061c00b804508ae22dc46981e30dbe104c23c85270dd214f40124129829a06cc01584370346075411d817d04f604a420b8095034a0b2c03b86090c1e184c1dd82f8829b06cc015843703460f7403c82eb029a05f40ca827b04224adc08d828c829b068c1574129830e04e204ec1ab114500ae07e802b013a068c04a80fb006a06cc0b885c9034a1cec20b8129031e146c0838183029a0ca42184171834600ac1ee813f8476061c0e9402b81f6068c0d98181085604fc146859f258e1a7491b80c104c608442be867f0c42068c0d9842b00f203ec07e808100620abc30885470c3e02ac06c802f005601042f485b5000a06a426188d508e104fe09f81a30366060421582af02fa1f4a09fc1b30346060421582af0d22068c0c080fb01fa020433a8c39255202aa09ece6d01e642d209cc417034a2b8c0e94133a90637e2093c4cf156d020e0418f7f0b62384a041c08307d200747be40e19e6e37f40dc8f4081b7131411c89b681a3072406d40cf834a1142041c0831c1d02be0678177015e0fa474f40cfa1f6433c4268e8a815f0f9c0bb4079815e120a034c677000100c601880cf03d2068c0d98069085601e407e80fb015e0344040839701c2077c2e186c50d8e1a0c0c481d5032a50a4146850911e207c461c81bf0155038607081b6819f068c0d98069085601e40188267009203440ef86cf25160a3204bce2d07d23faa03cc03100f2025c0d18127036a03e407d80fd006a06041ee809d026604a40c14097834606cc215803100f207a407e80fb015e034404083970272060c06781e105fa10ac05780d1072e03f40f4864f059a054c06492c7051a23c414a8097062e11043cc8423027d033e11080ce8273068c0d9842b015e00c4068839700f203f409e80fb010204e401488d10266034405781e90c9e0b340648a8d019e054c14a8c39062e4a0c3cc802f0f0e1f44141860106c101e601881a300d20c1c00d813d0272223407e80fb008228b2034c0310366068c0ec40318366068c0bf80fd01120cac0bd8031060e0c74034403182f60cac0d180fd011206cc194803100d30f743bc811100f2051a018c17b0656068c0b881b30856)))) (q (q (ReplayFast.packedGroup 6 0xbc00f83dc805f0f740068129055e05f4017805701661f9a02bc00d018d00be07d80fd001a108c0d8802f03da0f8c0b9815f02d6020c2bc8dfb02660382017c00d084606c41578675005e01e433980c900ae020c705815f02ba0f8c0f7805d0386055c3e6800480bb109c04b8e210f9a399a02bc2af0cea00bc07d80fd0af2015c006842303620c0c0b9816b03fa034202bc2af001a108c0d8817d0baa047444c81ca807b00340e08128806f047434a81ca803b007401b8e8b01ee39b201bcc8f01e6428a00ec20900ba007474f8e8b0412119c73e8e6d0032020401b84ab1d560d9c42481ed03de049471a8e29052a015c01e8bce81030074104801903620254040808b1cf9020600e84671d15007600e90fb04120abc03880190486368c046861503610076104803701020064157824300e200746b4835f011b171404a82cb082e19bc07a8ae28117090c0b34081803a04f203ac00b014500de7cd823b006d019e33180e907e500de0b780371c3a00747c540379f1600640d88075080e3e8401b86631ee900de2c78e1d006e3acc033884880eb3dd41ee8e1d1f1603bc7d285e500a1019e0b78e1d003201d47b7876d00ce08ec0d88173024a048c7bd80fb063603048d740759f163e6c1208f7480e7065c4c140458fe6086a001c259004a000c4e48a8d00ea2a0c296804514724e4c049883b023a1cdc0898772808b000c12c8081150e022c0378045151e01cc1c18a6f070a293419a8a8d004a272410080e30026047408a8a5d048e14147d9408184b2000c546806f008a2a3c039832f004a02044e4408b84b2000c0378045151e01cc1c18a6f070a29341818bc080eb0964001806f008a2a3c039832f151a00944e48075150e0206542807d8d560aa41628159183101d6132806e80e709640018a8d00e62a1c298806f008a2a3c01289c900ea20c441b91410fb6047434a84d50226123427b86b280eb09640018a29151901ce037804504b2000c54793bf10861f645468025139206845424003804a000c0cc89d6800701d412c806f004a0d9408e841500e60a5c0e08003062a21fc60c407580de0114012819913b101ce2ed89d080c72a3408e82350bb5017e1b883631519017600c84ea80a7063c04584f50269004609580090736004405f801301fe05f4005805300ab058c092405386ea002c085833b280602e428983bd019900461ba800902fa002c0d88081014a374464f803f00823f5448880430cb240142f5805500a64ab41a985a300e500261d38009067e0d1c1d2400982de002c040805f06e60dd40048621088202ac008806300ba0522031c621001601940d8405f8016020402f80ab1216018c1d24073817201962b883511111018e0058387250221240d8405fa766327c05f80ff074a0e1c016850100bd00ae093802a80bf05bc005812b064a0494085814b00bb0a6c25685710519015605e91f507e9014e05e838923ea02da028c1a5056d010e14585f880571b140ad8e1a803f04640e940158032039a006c01908ba0064037843b01f600340c28015044201842054015803201bc07e800d030a007c08680890016005401585f504d614743e98a8d05fe1bca015c01f003201bc0068015097a07bc07d800b0c421f4c20585c5089e455496c800b004a054c54584550055007e00c806f05120a5c0b7800b004a1ac412a400d803201bc07d80fd001615e402e800d04ca084c09d811f01fe18842b88019004a02440619111217212147ab400d803212f41c6806f01fa03ec2bc80890192002c0128153065207bc00f818902ca102c31087d30a3a13c42278a8d25b21f8c5458a0f00a2010c03a8f292082003481240438cb6010a028cf5d217e44540068fde805703240158031008712ec7ff910503ce3a1a018c6610cb64492015d0391666414200fc019001600941424019803205fc0d181b3004a007c01581d9023201c409f80008057009400c81a302fe00ac16e8071121e08441f186cf051900ae00580250032068c015803503660f743bc80b100ca46844d491530ad615d40a882cf05de0a9c30b8dd1049222da015c0250016007c39081b50032068c1c782a107ba46844d482570ad6093200fc299003e068c01281a508a20464057401f803205fc0d1874d1352095c9458583121100660d1802500320c1c024811905ba006c03885770b8e074c00f80310cb201e40eb82270422020c0ab80d9048a0b6a00fc1a30032009408c807103a60b740d9800b1196003c10880830416126a00cc3dd0032068c005802505de007c0d181b30ef2002c01280fd246e03ec04483d924b202ec32c83ef0d96051a00fc0190346009400582ef012a068c0d991b305961de404c92370d96044200cc02503460064018800f006a06cc00f802b0476094c0e992f10e121b2415380c5026900ae00f800b003200c401281a3001e06cc2e7823b07b201840ff84d1059e1c2409b401f801606cc00c80311196068c130800b003200c401281a3059e11ac1ee81a303661de400f4019834600d40d98e8107ba3e443bc8ff9003243e4015882d00664262015c02b012a06cc0d1800b006a0f7400c90f91b1e032426888cb04f60184413876f23ad00ae0d1800b213200ac064820a8057068c1ee81b321323a040198035003243e43bc8ff9105a3e4200ccd8f0b9e00641ec82a700c2) (ReplayFast.packedGroup 6 0x3062002c47b034e074c1ee85c1082e0b241ee88090091000e001800100ea00140cb8a36800b000445540038016052c03a86c51ee63e640d280050006108c04a8e1b001211bc3e787d5233e1d1c7c480331a32477469c8f6702ca3e7c026804f080e07ac7fa400989b613ac7ce40038002002c0a586c51ee60e547cc80031f3e198c4bf817d00ee18f47c480671d62002400b8edd0c6a4cc47b6400581e23e62001c6c50016052c7cc800d00060012006cf990bca0d52002c0010016052c362897f1ee6196c3308fa7051602d2001c0ed1c3500060118001000a003400e81b10332004407c80028023003400e81b101f603f40048010800300040d28005001a00740d8824702ce05f40cc8011951a0dc40314005834a008c008800501f6004c013844f035e006c1ee4013800a03ec0118011003a004c32c900500861b1c5e44013803a008c008800501f603f4004816f000200e4006814b0d4a06c491b801308fa242c0df862b184650dc2e692c7006e44aa009c00d00da06c2002c01301f6030407e802300221bb400e9237001a006c002814b0eb249ac0a4810701960e3c0c781051026007c3108205033d001600080130bbe006c07e80fb0046004400e81a5001a00141c7802b02ca0cec2058507024a242c2278287110601aa015c38f003600740d28001080e014401d831b0e9e1c2489b81ac800b03f4006801d0362001401f809b0c3a030c23e400581f6030400092370026177c8d780fd0176008c0088179001a00740d880ab000a101c19d810d024a4f8415d802b200a1b1c0fb85db0396047435784c914dd00ae0118011003a05e400681b1006e176c036811d098e4442002c001246e03ec05d8029031e004c00e81a50046004407e80ab0182177c8d781790dda00340d880050816014407c803b040a158c9f0891b08fe042c28d82bb08961fd401b806d0062412a009c0fb018202ec07e802300221bb400e9237002600ac016876d235d00b607d80bb01fa0074016831b17420714055402d8002007407e80fb0176004c06086ed001a06c4092803b010a479c30e823104560b9c0fd402b81f6030407e801d000248dc006814b0eb249ac0a4810701960bc4179881305ca063c00f803907f9008e00081a718790046006801d0362004407d80fd0176008c015890b01561d64424402b8002007407e80fb0176004c060802d0a0e087414c816f001a06c491b802b024a00e442482310456225c0a5402b974206fc18d85cd1f9e033a009c00103ea010400980848047007400880fb01fa0024060802d02de00340d88001080e006c9268051153a1a7401b806d22550046390800d003a00440a5802312961872011c001001a00440a59349003a00e418f83fc80230074000800d01f6008c015861d00860144008840700aa0cea015c0fd0112003400e81b100764d24362802f005500ee00e8001001a049401c833a805f06c444d809d0122226c29581130e06228c9e08772805703ec34780b50406113c330800480474b64006801d0362000491b80c900464a2c31080dd25624d24093802b02b646bc7b68173009a3de415c814c8047003400e81b100464d240938aaf158a2adc1d18ac2802303ec05d80fd001a00740d8923707de187406e822f0462026c011841b00220b0a011c12500c9007600081a5246e0254029824b04ca088c07e84f501f603040118407079e2274115802f024200ec0838109003a076c01e401d8002069401d824b003a48dc04a80fd09ea041c011889d013e0f3c029802f024246f4132805f006e04742ed81cb06a2094201ec6c10e4200f40fa81f902220e6c156403d9f9e47bc17d403b8002008c1e78095034a092c44e923700a603f427a802f024203ec20380c104460a9c22c834500b21c841558926805f1bbc23f82a68047069400080fb018248dc07e84f5013e105c11180cf012a22742068671237a21542f682911235007e1158fca80272fac0554005800a007c73f802302c2004a011c023003e384a011c005003e39fc009816d003e03ec07e85791bf9004e002800d00fd001600e801f000a384c01180131ca200340aa8dfd06360492011c30306b20072009c01d1ca200040d38e13001a05546fe80130d8a3a2409283250089004e70981551bfa4e6474380fd01f600dc0bc82b500110016002801d0f1a0342002c01f00260f7407e80010bca07bc0f68e31001a012c00084bb000a016c2df8e5f01f615e46fe80230f7a1012011c59b233e46ec67a83be803f004c01e801f00460f740f681ef01fa03ec2bc803b0b7e013c00080c91a020352011c03d005e004c02783dd03de001468081ed004500ee0b48f14804700040648d390e7e46ec7b88f7f1ed6008c03d810f00763e4c211820f25663e5201ec03d00ae00741f54057801a02b401ec173005e3ddc07d80fd0af20722017c15d003f00740b7800d009606c41f5867303a5007606b8000802739bc000800d01f603f400980d71502012a009c15d02d23e342bc8f408003000407d8061006a01bc0068013012a014c3f840138026000407d844f00de0074016802100d10076009806f001a03e4047801c8027000407d803500de004c11980f9003d004e000842b01f60184059806f01fa0034009890b0205007e000806f0e9a0072000c01f00de00bc1ee8119007a49340008166803f)) (q (ReplayFast.packedGroup 5 0xe5400b800d000200441ca801912fe000c4bb83631302021c5e8852d106e20f43ed87ad004a25bc469811b0052232c3ba897106f60c2c4648871004225b2014c00d22d213140c98ed301ba3b42012c00d000225fc001897713022f4441e87ad05660a744b5896d000e0034000897f1302000c4bb8bd1106e1e3c4b881dd0121008645e896a802f00641424011801a0004008896f011225fc001897713022f4441d873722920242008c329001a0004012897106160dec0018977072a234c6e88017003225fc00881510052078c4c088ef010e225441b823d0f8a1dbc352826d04ae003c12e91fb0ff2053c01084d8805300341ca8019004f1bf414240258002000c1ca80a906ee374400b8287063a234c5b280112486161c0968141115a25ec31f81e2803f0f34465401584da232a002c00100060e541344003804a0004001800512e500264bd82a31345001615a8001001201d44bd8005129600044b580011302003400084cd0d5625fc1b7833900fa4d244ca4009801a00044bf80e7034e00d48fd8015001a069c18f82f7269200040058281001100560d281a70286051425684af094a064401480010016252c00a8281027e002200ac00d063e0e1c1b982870b2e349410391bd05910026000800b132e18840928f52800b00141329349000226e400589d913320c4c00a4005800226fc000897b0016276415189b8800700140048001056a002c4ec899f061a000c13289b9002b26fc0068001001627644bf91fb11310026000899b002a257400f897b025e1abc54689a3061a002200fc265001a000400a86e312ba25fc8fd89a311322a32002c001004e25cc37e800b0006099401a8001001a069420b80e7003e097c24c926318c6113c002878a803f06940068001082e0254229827d1ba612841e88f0d17ee028400f4027834a003400086fd012a25fc20b80e7004e000c132803523f600ac2298dd300e212ac6e086ad12e100ae20b8095017a0a9c9948004804f0004073801908b500960008395002a0c42001c00105da000a011cd8f2651007e04a81e4803b00649f1401b80320632009c5310ee5004600c818a801b00440068013032e01d2009c001004a0c42006c011004a006c0098011001a009400e82d30f4d00760cb89fc803709d49234013833a0046000800d12e20004012827506210036000800d02fa07a40958025064a049441481a5004a00340be8167012a1e9a006c011033a0032008c1a5000200341858025002206c44b4824b03aa13044ec86ad0cce258a008c199001b004400680251391003600680908023000401281d504d10036546869501d62a3a004c331065e) (q (ReplayFast.packedGroup 4 0x20842ea84108007003c0058009139200640088a4d000600545418a8d06e2005c2ea841123f50036005800d003d0056073800b001b006400a400b801e01d400e81a70016009401a802323f600840d8802b001a270c00190328047003c005802500ea00740d391fb004206c404a8253082e003401a8022803b003c005807e800b00740028a38801b04fc00680708003235c0004027801a011a012c00d13a900862358000803f0034142401d801a083400040179772000200ad247000100460068a8a801f065c0004009833a0002002c2790001000e13980018002000c00280a700110016000800508b6003400c80270013000400780030012002c03981b0801f0004006800902f2000c007896b0c5e18740008003015225dc0498ed8801f0864004c001000a269c00080050012003c4d184c50029003e00080050ff2268a004c001001a0014546897f000625dc9d388390f9220dc3ed800f000200140048993002a00340008005151a25fc0018977274e20dc3ed81168013003400080050012257400c8a8d12fe000c4bb93a7106e1f6c00e810d1346102c0f9801e801300340008005151a25fc0018977274e20e43e488370fb60024007c9a3000a1c4c0074009800200141368008801f0034000800312ee14b44bf85fb001e0732002c005001a) (ReplayFast.packedGroup 2 0x1e002c00489c90032039c007800b0012004454189c900020034001839100321dbc3258a8d0d4e009c9d3883110761e5439b8013021a06140968015000a462400381d114de0b84181801a802b003c005800900222a344e493a710721cd41b88019002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35312 : (runProg 6 (evenMask 217) (s35312,get4 s35312 0) p35312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h60 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R (R Z7611 u64 64) u104 104),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),Z4996,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6046,Z1837,Z1837⟩,⟨Z2754,(R Z6758 u68 68),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z4102,Z7727,(R u65 Z221 65)⟩,⟨(R Z1226 u20 20),(R (R Z5258 u15 15) u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2133 u106 106),(R Z6254 u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2895 49),(R (R Z6857 u68 68) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4450,(R Z7810 u104 104),(R u65 Z434 65)⟩,⟨Z1412,Z5510,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z6454 u88 88) u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R Z7180 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z607,(R (R (R Z4782 u15 15) u79 79) u126 126),Z607,Z607⟩,⟨(R u29 Z1564 29),(R Z5745 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6592,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3536,(R Z7355 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R (R Z7647 u88 88) u98 98),(R u65 Z29 65)⟩,⟨Z1119,(R Z5037 u106 106),Z1119,Z1119⟩,⟨(R u109 Z1917 109),(R Z6098 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2786 u126 126),(R (R Z6796 u68 68) u98 98),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z292,(R (R Z4216 u15 15) u79 79),(R (R Z7746 u98 98) u104 104),Z292⟩,⟨Z1322,(R (R Z5279 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2217,Z6352,Z2217,Z2217⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6874 u68 68),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4547 u126 126),(R Z7841 u64 64),(R Z506 u78 78)⟩,⟨Z1445,Z5588,Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R Z6486 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7230 u88 88) u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4849,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1654 u88 88),(R Z5843 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R Z6624 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R Z7387 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7670 u88 88),(R u65 Z67 65)⟩,⟨Z1149,(R (R Z5216 u15 15) u79 79),Z1149,Z1149⟩,⟨(R Z1974 u104 104),Z6148,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2828,(R (R Z6823 u68 68) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4246 u15 15) u79 79) u126 126),(R (R Z7767 u64 64) u98 98),(R u103 Z336 103)⟩,⟨Z1354,(R (R Z5306 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨(R Z3046 u124 124),(R Z6982 u98 98),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z548,(R (R Z4666 u106 106) u126 126),Z548,Z548⟩,⟨(R u93 Z1486 93),(R Z5645 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6524,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3353,(R Z7257 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4922 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1737,(R Z5974 u68 68),Z1737,Z1737⟩,⟨(R u113 Z2602 113),Z6666,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3649,(R Z7514 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R Z7692 u98 98),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R (R Z5238 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,Z6198,Z2044,Z2044⟩,⟨Z2856,(R (R Z6841 u68 68) u98 98),Z2856,Z2856⟩⟩,⟨⟨Z365,Z4356,Z7789,Z365⟩,⟨Z1384,Z5469,Z1384,Z1384⟩,⟨Z2275,Z6422,Z2275,Z2275⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7087 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),Z4742,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1502 29),Z5697,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),(R Z6558 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3469,(R Z7291 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u84 Z970 84),(R Z4959 u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,(R Z6004 u68 68),Z1821,Z1821⟩,⟨(R u84 Z2667 84),(R (R Z6719 u68 68) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3716,(R Z7565 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,Z7630,(R u1 Z16 1)⟩,⟨(R u93 Z1083 93),(R Z5005 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1865 u98 98) u104 104),Z6060,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2763,(R (R Z6763 u64 64) u68 68),Z2763,Z2763⟩⟩,⟨⟨Z247,(R (R Z4198 u15 15) u79 79),(R Z7734 u98 98),Z247⟩,⟨(R u93 Z1286 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R Z6264 u104 104),Z2157,Z2157⟩,⟨(R u113 Z2933 113),(R (R Z6861 u68 68) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4470,(R Z7815 u104 104),(R u65 Z452 65)⟩,⟨(R u60 Z1417 60),Z5526,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R Z7187 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z615 u68 68),Z4809,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1581 93),(R Z5770 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z6600 u64 64),Z2522,Z2522⟩,⟨Z3550,(R Z7360 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R (R Z7652 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z1128,Z5046,Z1128,Z1128⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R Z2808 u39 39),(R (R Z6805 u64 64) u68 68),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4226 u15 15) u79 79) u106 106),(R Z7750 u98 98),(R Z297 u78 78)⟩,⟨Z1332,(R (R Z5284 u15 15) u79 79),Z1332,Z1332⟩,⟨Z2222,(R Z6362 u98 98),Z2222,Z2222⟩,⟨(R u60 Z3000 60),(R (R Z6882 u64 64) u68 68),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4568,Z7846,(R (R Z510 u78 78) u106 106)⟩,⟨(R u84 Z1453 84),(R Z5601 u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2335 45),(R Z6496 u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R Z7235 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4859,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5856,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2574 u98 98),Z6634,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3614,(R Z7489 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R Z7678 u88 88),(R u1 Z89 1)⟩,⟨Z1160,(R (R Z5222 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u103 Z2016 103),Z6158,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),(R (R Z6827 u68 68) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z353,(R (R Z4251 u15 15) u79 79),(R Z7772 u104 104),Z353⟩,⟨Z1358,Z5422,Z1358,Z1358⟩,⟨(R u60 Z2248 60),Z6394,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3050 u124 124),(R Z7009 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4692,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1490 93),Z5657,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6534 u98 98),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3373,(R Z7267 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4926 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1789,(R (R Z5982 u68 68) u88 88),Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3675,(R Z7531 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4044 u126 126),(R Z7697 u104 104),(R Z139 u68 68)⟩,⟨Z1203,(R (R Z5243 u15 15) u79 79),Z1203,Z1203⟩,⟨Z2048,Z6212,Z2048,Z2048⟩,⟨(R Z2864 u64 64),(R (R Z6845 u68 68) u98 98),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z369,Z4374,(R Z7798 u104 104),Z369⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,⟨(R (R Z2291 u106 106) u124 124),Z6430,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7116 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4749 u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5707 u126 126),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2505 49),(R (R Z6566 u64 64) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,Z7323,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z1017 84),Z4965,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,(R Z6012 u68 68),Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R Z6740 u68 68) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3729,Z7585,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7638 u88 88),(R u65 Z21 65)⟩,⟨Z1096,Z5015,Z1096,Z1096⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),Z6068,(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨Z2773,(R Z6770 u68 68),Z2773,Z2773⟩⟩,⟨⟨Z263,(R (R Z4204 u15 15) u79 79),(R Z7738 u98 98),Z263⟩,⟨(R u93 Z1299 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2161,Z6276,Z2161,Z2161⟩,⟨Z2946,(R Z6865 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z471 14),Z4492,Z7824,(R u14 Z471 14)⟩,⟨(R u60 Z1426 60),Z5536,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),(R Z6470 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7212,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4826,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5806,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),(R Z6608 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3569,(R Z7371 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R (R Z7660 u88 88) u104 104),(R u1 Z38 1)⟩,⟨Z1141,(R Z5056 u126 126),Z1141,Z1141⟩,⟨Z1947,Z6128,Z1947,Z1947⟩,⟨(R u103 Z2816 103),(R (R Z6810 u68 68) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4231 u15 15) u79 79),(R Z7756 u98 98),(R Z321 u15 15)⟩,⟨Z1342,(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),Z1342,Z1342⟩,⟨Z2229,(R Z6370 u104 104),Z2229,Z2229⟩,⟨Z3018,Z6930,Z3018,Z3018⟩⟩,⟨⟨Z532,Z4586,(R Z7850 u64 64),Z532⟩,⟨(R u29 Z1469 29),Z5612,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6504 u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3331,Z7243,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4872,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5871 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6644,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3632,(R Z7503 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3984 u15 15) u79 79),(R Z7682 u88 88),(R u1 Z99 1)⟩,⟨Z1169,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1169,Z1169⟩,⟨(R (R u103 Z2024 103) u104 104),Z6180,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2841,(R (R Z6831 u68 68) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z357,Z4318,Z7776,Z357⟩,⟨Z1368,Z5434,Z1368,Z1368⟩,⟨(R u60 Z2256 60),(R Z6404 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3060 60),Z7017,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4716 u126 126),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1494 93),Z5671,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u16 Z2453 16),(R Z6542 u98 98),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3422,Z7275,Z3422,Z3422⟩⟩,⟨⟨Z936,(R (R Z4931 u15 15) u79 79),Z936,Z936⟩,⟨(R u103 Z1798 103),(R Z5988 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2616 113),Z6690,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,(R Z7542 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4055 u15 15) u79 79),(R Z7708 u104 104),Z159⟩,⟨Z1210,(R (R Z5248 u15 15) u79 79),Z1210,Z1210⟩,⟨(R Z2053 u39 39),(R Z6230 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2868,(R Z6849 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z373 16),Z4382,(R (R Z7802 u64 64) u104 104),(R u16 Z373 16)⟩,⟨Z1400,(R Z5490 u106 106),Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z6438,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7137 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z580,(R (R Z4772 u15 15) u79 79),Z580,Z580⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5719,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2509 113),Z6576,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,(R (R Z7335 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),Z4974,(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1829,(R Z6020 u68 68),Z1829,Z1829⟩,⟨(R u113 Z2714 113),(R Z6748 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3758,(R Z7592 u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R (R Z7642 u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z1114,Z5025,Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z6082,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u126 126),(R Z6776 u68 68),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z277,(R (R Z4211 u15 15) u79 79),(R (R Z7742 u98 98) u104 104),Z277⟩,⟨Z1310,(R (R Z5273 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u60 Z2962 60),(R Z6869 u68 68),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z478 14),Z4515,(R Z7832 u64 64),(R u14 Z478 14)⟩,⟨Z1440,Z5555,Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R Z6478 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3299,Z7224,Z3299,Z3299⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4837,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1628 u64 64),Z5813,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),(R Z6616 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3583,(R Z7375 u104 104),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R (R Z7664 u88 88) u104 104),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R (R Z5211 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1970,(R Z6138 u104 104),Z1970,Z1970⟩,⟨(R u103 Z2821 103),(R (R (R Z6819 u68 68) u88 88) u98 98),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z329,(R (R Z4236 u15 15) u79 79),(R Z7760 u98 98),Z329⟩,⟨Z1348,(R (R (R Z5301 u15 15) u79 79) u126 126),Z1348,Z1348⟩,⟨Z2238,Z6378,Z2238,Z2238⟩,⟨Z3042,(R (R Z6974 u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z541,(R Z4616 u126 126),Z541,Z541⟩,⟨(R u29 Z1477 29),(R Z5623 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6514,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z7250 u98 98),Z3339,Z3339⟩⟩,⟨⟨(R Z906 u20 20),(R Z4888 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,(R Z5958 u68 68),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6658,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R Z7508 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R (R Z7687 u64 64) u88 88),(R u1 Z103 1)⟩,⟨Z1190,(R (R (R Z5233 u15 15) u79 79) u126 126),Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u104 104),Z6190,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2847,(R Z6837 u68 68),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z361 16),Z4334,(R Z7781 u64 64),(R u16 Z361 16)⟩,⟨Z1377,Z5449,Z1377,Z1377⟩,⟨(R u60 Z2261 60),Z6414,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3067 60),(R Z7030 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z568,Z4738,Z568,Z568⟩,⟨(R u93 Z1498 93),(R (R Z5691 u106 106) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6550 u98 98),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3454,Z7285,Z3454,Z3454⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4936 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1815,(R Z5996 u68 68),Z1815,Z1815⟩,⟨(R u60 Z2645 60),(R Z6706 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3708,Z7547,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4074,Z7714,(R Z165 u20 20)⟩,⟨Z1217,(R (R Z5253 u15 15) u79 79),Z1217,Z1217⟩,⟨(R u45 Z2084 45),Z6244,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6853 u68 68),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4408,(R Z7806 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1408,(R Z5501 u126 126),Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z6446 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3182 u64 64),(R Z7148 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z585,(R (R (R Z4777 u15 15) u79 79) u106 106),Z585,Z585⟩,⟨Z1553,(R (R Z5736 u106 106) u126 126),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6584,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3527,Z7351,Z3527,Z3527⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z4986,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1833,(R (R Z6028 u64 64) u68 68),Z1833,Z1833⟩,⟨Z2742,(R (R Z6754 u68 68) u98 98),Z2742,Z2742⟩,⟨Z3767,(R Z7606 u104 104),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,Z7624,(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z6050,Z1838,Z1838⟩,⟨Z2755,(R Z6759 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),(R Z4114 u126 126),(R Z7731 u64 64),(R u65 Z226 65)⟩,⟨(R Z1227 u20 20),(R (R Z5259 u15 15) u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2150,(R Z6256 u98 98),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R (R Z6858 u68 68) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4454,(R (R Z7811 u64 64) u104 104),(R u65 Z441 65)⟩,⟨Z1413,Z5511,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R (R Z6456 u88 88) u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),Z7181,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4783 u15 15) u79 79),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1566 29),(R Z5752 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6594,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,(R Z7356 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R (R Z7648 u88 88) u98 98),(R u65 Z30 65)⟩,⟨Z1120,(R Z5038 u106 106),Z1120,Z1120⟩,⟨Z1924,Z6102,Z1924,Z1924⟩,⟨Z2787,(R Z6797 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4218 u15 15) u79 79),(R (R (R Z7747 u64 64) u98 98) u104 104),(R Z294 u78 78)⟩,⟨Z1327,(R (R Z5280 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2218,(R Z6354 u88 88),Z2218,Z2218⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6875 u68 68),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4553,(R Z7842 u64 64),(R (R Z507 u78 78) u106 106)⟩,⟨(R u84 Z1447 84),Z5593,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2332 45),(R Z6488 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7232 u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4852 u106 106),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1655 u80 80),(R (R Z5845 u106 106) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,Z7390,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7673 u88 88),(R u65 Z69 65)⟩,⟨Z1154,(R (R Z5217 u15 15) u79 79),Z1154,Z1154⟩,⟨(R Z1975 u98 98),Z6150,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u103 Z2829 103),(R (R Z6824 u68 68) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4247 u15 15) u79 79) u126 126),(R Z7769 u104 104),(R u103 Z342 103)⟩,⟨Z1355,(R (R (R Z5308 u15 15) u79 79) u126 126),Z1355,Z1355⟩,⟨Z2243,Z6388,Z2243,Z2243⟩,⟨(R Z3047 u124 124),(R Z6984 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z554,(R (R Z4668 u106 106) u126 126),Z554,Z554⟩,⟨(R u93 Z1487 93),(R Z5648 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z6528,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3355,Z7262,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4923 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1765,(R Z5976 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6668,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,(R Z7522 u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R Z7694 u98 98),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5240 u15 15) u79 79) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2045,(R Z6202 u104 104),Z2045,Z2045⟩,⟨Z2859,(R (R Z6842 u68 68) u98 98),Z2859,Z2859⟩⟩,⟨⟨Z366,(R Z4362 u126 126),(R Z7790 u64 64),Z366⟩,⟨Z1385,(R Z5471 u126 126),Z1385,Z1385⟩,⟨Z2277,Z6424,Z2277,Z2277⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7099 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z573,(R Z4744 u106 106),Z573,Z573⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5700 u126 126),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2491 49),(R Z6560 u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3488,(R Z7308 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z979,Z4961,Z979,Z979⟩,⟨Z1822,(R Z6006 u68 68),Z1822,Z1822⟩,⟨(R u84 Z2670 84),(R (R Z6721 u68 68) u98 98),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3718,(R (R Z7570 u88 88) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R Z7631 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),Z5007,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z6062 u98 98),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨Z2764,(R Z6766 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4200 u15 15) u79 79),(R Z7735 u98 98),(R u14 Z255 14)⟩,⟨(R u93 Z1287 93),(R (R Z5264 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z6270,Z2158,Z2158⟩,⟨(R u113 Z2934 113),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4474,(R (R Z7816 u64 64) u104 104),Z455⟩,⟨(R u60 Z1420 60),Z5528,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3245,(R Z7203 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4811 u126 126),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5772 u106 106) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R Z6602 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3563,(R (R Z7361 u64 64) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R Z7653 u88 88),Z35⟩,⟨Z1131,(R Z5049 u126 126),Z1131,Z1131⟩,⟨Z1940,(R Z6122 u88 88),Z1940,Z1940⟩,⟨Z2809,(R (R Z6806 u68 68) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z7751 u98 98),(R Z298 u78 78)⟩,⟨Z1333,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1333,Z1333⟩,⟨Z2223,(R Z6364 u98 98),Z2223,Z2223⟩,⟨(R u60 Z3005 60),(R (R Z6883 u64 64) u68 68),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4572,(R Z7847 u64 64),(R (R Z511 u78 78) u106 106)⟩,⟨(R u84 Z1456 84),Z5603,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6498,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3319,(R (R Z7237 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4861 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5859,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6636,Z2575,Z2575⟩,⟨Z3615,(R Z7493 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R Z7679 u88 88),(R u1 Z90 1)⟩,⟨Z1161,(R (R Z5223 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u103 Z2019 103),Z6162,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2833 103),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z354,(R (R Z4252 u15 15) u79 79),(R Z7773 u104 104),Z354⟩,⟨Z1359,Z5426,Z1359,Z1359⟩,⟨(R u60 Z2250 60),Z6396,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3054 60),(R Z7010 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4702 u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1491 93),Z5658,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R Z6536 u98 98),Z2435,Z2435⟩,⟨Z3382,(R Z7268 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z926,(R (R Z4927 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1791 u39 39),(R (R Z5983 u68 68) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3677,(R Z7539 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z148,Z4046,(R Z7704 u64 64),Z148⟩,⟨Z1204,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1204,Z1204⟩,⟨Z2049,Z6214,Z2049,Z2049⟩,⟨(R Z2865 u64 64),(R (R Z6846 u68 68) u98 98),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u16 Z370 16),Z4375,(R Z7799 u104 104),(R u16 Z370 16)⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),Z6432,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7117 u64 64) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4769 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1507 29),Z5712,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R (R Z6568 u64 64) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R Z7324 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1019 84),Z4968,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,(R Z6014 u68 68),Z1826,Z1826⟩,⟨Z2705,(R Z6742 u68 68),Z2705,Z2705⟩,⟨Z3737,(R Z7588 u98 98),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7639 u88 88),(R u65 Z22 65)⟩,⟨Z1107,Z5020,Z1107,Z1107⟩,⟨Z1871,(R Z6070 u104 104),Z1871,Z1871⟩,⟨Z2776,(R (R Z6771 u68 68) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4206 u15 15) u79 79),(R Z7739 u98 98),(R u14 Z267 14)⟩,⟨Z1304,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1304,Z1304⟩,⟨Z2162,Z6278,Z2162,Z2162⟩,⟨(R u60 Z2949 60),(R Z6866 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u14 Z472 14),Z4494,Z7825,(R u14 Z472 14)⟩,⟨(R u60 Z1429 60),Z5537,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),(R Z6472 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R Z7214 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4827,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1604 u79 79),Z5807,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2528 49),(R Z6610 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,(R Z7372 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R (R Z7661 u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R (R Z5208 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R Z6130 u98 98),Z1948,Z1948⟩,⟨Z2817,(R Z6811 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4232 u15 15) u79 79),(R Z7757 u98 98),(R Z323 u39 39)⟩,⟨Z1343,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1343,Z1343⟩,⟨Z2235,(R Z6372 u104 104),Z2235,Z2235⟩,⟨Z3037,(R Z6931 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z533 u15 15),Z4588,(R Z7851 u64 64),(R Z533 u15 15)⟩,⟨(R u29 Z1470 29),(R Z5618 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6506,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3333,Z7245,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4874 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5879,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6650 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3633,(R (R Z7504 u88 88) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3992,(R Z7683 u88 88),(R u1 Z100 1)⟩,⟨Z1170,(R (R Z5229 u15 15) u79 79),Z1170,Z1170⟩,⟨(R (R u103 Z2025 103) u104 104),Z6182,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2843,(R Z6832 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z358 16),Z4322,Z7777,(R u16 Z358 16)⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨Z2257,Z6408,Z2257,Z2257⟩,⟨(R u60 Z3061 60),Z7019,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,(R Z4730 u126 126),Z565,Z565⟩,⟨(R u93 Z1495 93),Z5679,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2456 u64 64),(R Z6544 u98 98),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3427,Z7280,Z3427,Z3427⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4932 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1800,(R (R Z5990 u68 68) u98 98),Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z6694,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3694,(R Z7543 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4056 u15 15) u79 79),(R Z7709 u104 104),(R Z162 u20 20)⟩,⟨Z1211,(R (R Z5249 u15 15) u79 79),Z1211,Z1211⟩,⟨(R Z2054 u39 39),Z6238,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2871,(R Z6850 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4384,(R Z7803 u104 104),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1403,(R (R Z5492 u106 106) u126 126),Z1403,Z1403⟩,⟨(R u45 Z2298 45),Z6440,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3179 u64 64),(R Z7145 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4773 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1527 93),Z5720,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,(R Z7341 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4978,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1830,(R Z6022 u68 68),Z1830,Z1830⟩,⟨Z2731,(R Z6750 u68 68),Z2731,Z2731⟩,⟨Z3759,(R Z7597 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7643 u88 88) u98 98),(R u65 Z26 65)⟩,⟨Z1116,(R Z5027 u126 126),Z1116,Z1116⟩,⟨(R u109 Z1906 109),Z6086,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2783,(R Z6777 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z285,(R (R Z4212 u15 15) u79 79),(R (R Z7743 u98 98) u104 104),Z285⟩,⟨Z1315,(R (R (R Z5275 u15 15) u79 79) u126 126),Z1315,Z1315⟩,⟨Z2209,Z6288,Z2209,Z2209⟩,⟨Z2965,(R Z6871 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z483,(R Z4526 u106 106),Z7833,Z483⟩,⟨(R u84 Z1441 84),(R Z5557 u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2328 109),(R Z6480 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3300,(R Z7227 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4838,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1639,(R Z5816 u126 126),Z1639,Z1639⟩,⟨(R u49 Z2532 49),(R Z6618 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3585,(R (R Z7376 u64 64) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R (R Z7665 u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1146,(R (R Z5212 u15 15) u79 79),Z1146,Z1146⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6140 u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2822,(R (R Z6820 u68 68) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4238 u15 15) u79 79),(R Z7761 u98 98),(R u103 Z330 103)⟩,⟨Z1349,(R (R Z5302 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2239,Z6380,Z2239,Z2239⟩,⟨Z3043,(R Z6975 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z542,Z4620,Z542,Z542⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5632 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2385 45),Z6516,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,(R Z7251 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R Z907 u20 20),Z4890,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1734,(R Z5962 u68 68),Z1734,Z1734⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,(R Z7509 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4016,(R Z7688 u98 98),(R u1 Z104 1)⟩,⟨Z1191,(R (R Z5235 u15 15) u79 79),Z1191,Z1191⟩,⟨Z2041,Z6192,Z2041,Z2041⟩,⟨Z2850,(R (R Z6838 u64 64) u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z362 16),Z4336,Z7784,(R u16 Z362 16)⟩,⟨Z1380,Z5455,Z1380,Z1380⟩,⟨(R u60 Z2262 60),Z6416,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3068 60),(R Z7060 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z569,Z4739,Z569,Z569⟩,⟨(R u93 Z1499 93),(R Z5692 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6552 u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3455,(R Z7286 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z967 84),Z4952,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,(R (R Z5998 u68 68) u104 104),Z1818,Z1818⟩,⟨(R Z2651 u20 20),(R Z6708 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3710,Z7553,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4080,(R Z7722 u64 64),(R Z166 u20 20)⟩,⟨Z1221,(R (R Z5254 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u109 Z2121 109),(R Z6246 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6854 u68 68),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4426,(R (R Z7807 u64 64) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1409,Z5502,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z6448 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,(R Z7149 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z594,(R (R Z4778 u15 15) u79 79),Z594,Z594⟩,⟨(R u29 Z1554 29),Z5738,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6586,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3528,(R Z7352 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4990,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨Z2748,(R Z6755 u68 68),Z2748,Z2748⟩,⟨Z3769,(R Z7607 u104 104),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3799,Z7625,(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),Z5001,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1844,(R Z6054 u88 88),Z1844,Z1844⟩,⟨Z2757,(R Z6760 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4194 u15 15) u79 79),(R Z7732 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5261 u15 15) u79 79) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6258,Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R (R Z6859 u68 68) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4462 u126 126),(R Z7812 u104 104),(R u65 Z446 65)⟩,⟨Z1414,Z5512,Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z6458 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),Z7183,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4802,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1568 29),(R Z5754 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6596,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3545,(R Z7357 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R (R Z7649 u88 88) u98 98),(R u65 Z31 65)⟩,⟨Z1121,(R Z5041 u106 106),Z1121,Z1121⟩,⟨Z1925,Z6106,Z1925,Z1925⟩,⟨Z2789,(R (R Z6798 u68 68) u104 104),Z2789,Z2789⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4219 u15 15) u79 79),(R Z7748 u98 98),(R Z295 u78 78)⟩,⟨Z1329,(R (R Z5281 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2219,(R Z6356 u88 88),Z2219,Z2219⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6876 u68 68),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4554,Z7843,(R (R Z508 u78 78) u106 106)⟩,⟨(R u84 Z1450 84),Z5598,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6490 u64 64) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7233 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),Z4854,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5848 u106 106) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,(R Z7391 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3883,(R Z7674 u88 88),(R (R Z87 u68 68) u98 98)⟩,⟨Z1155,(R (R Z5218 u15 15) u79 79),Z1155,Z1155⟩,⟨(R (R Z1976 u98 98) u104 104),Z6154,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u103 Z2830 103),(R (R Z6825 u68 68) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4248 u15 15) u79 79) u126 126),(R Z7770 u104 104),(R u103 Z345 103)⟩,⟨Z1356,(R (R Z5309 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u60 Z2245 60),Z6390,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3048 u124 124),Z6987,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z558,(R Z4670 u106 106),Z558,Z558⟩,⟨(R u93 Z1488 93),(R Z5652 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6530 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3357,(R Z7265 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4924 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1787 u39 39),(R Z5978 u68 68),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),(R Z6670 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3654,(R (R Z7523 u98 98) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R Z7695 u98 98),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R (R Z5241 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2046,Z6206,Z2046,Z2046⟩,⟨(R Z2861 u64 64),(R (R Z6843 u68 68) u98 98),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4364 u126 126),(R Z7795 u64 64),(R u16 Z367 16)⟩,⟨Z1388,Z5472,Z1388,Z1388⟩,⟨Z2286,Z6426,Z2286,Z2286⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7110 u88 88) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z574,Z4746,Z574,Z574⟩,⟨(R u29 Z1504 29),Z5701,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R Z6562 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3489,(R Z7312 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z980,Z4962,Z980,Z980⟩,⟨Z1823,(R Z6008 u68 68),Z1823,Z1823⟩,⟨(R u84 Z2673 84),(R (R Z6723 u68 68) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3719,(R (R Z7577 u64 64) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R (R Z7635 u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z1091,Z5008,Z1091,Z1091⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z6064 u98 98),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2770,(R Z6768 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4202 u15 15) u79 79),(R Z7736 u98 98),(R u14 Z261 14)⟩,⟨(R u93 Z1292 93),(R (R (R Z5266 u15 15) u79 79) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨(R u113 Z2939 113),(R Z6863 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z459,Z4475,(R (R Z7817 u64 64) u104 104),Z459⟩,⟨(R u60 Z1423 60),Z5531,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2320 109),(R Z6466 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,(R Z7207 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4817,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5797 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6604 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,(R Z7362 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7657 u88 88),(R u1 Z36 1)⟩,⟨Z1138,(R Z5052 u126 126),Z1138,Z1138⟩,⟨Z1943,(R Z6124 u88 88),Z1943,Z1943⟩,⟨(R Z2810 u39 39),(R (R Z6808 u68 68) u98 98),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4228 u15 15) u79 79) u106 106),(R (R Z7753 u64 64) u98 98),(R Z299 u78 78)⟩,⟨Z1335,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1335,Z1335⟩,⟨Z2224,Z6366,Z2224,Z2224⟩,⟨(R u60 Z3006 60),(R Z6889 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z512,Z4575,(R Z7848 u64 64),Z512⟩,⟨(R Z1462 u124 124),(R Z5606 u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2337 45),Z6500,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R Z7240 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4864,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5864 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6638,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3619,(R Z7501 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R Z7680 u88 88),(R u1 Z91 1)⟩,⟨Z1165,(R (R Z5224 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u103 Z2021 103),Z6170,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2835,(R (R Z6829 u68 68) u98 98),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z355 16),Z4314,(R Z7774 u104 104),(R u16 Z355 16)⟩,⟨Z1360,Z5427,Z1360,Z1360⟩,⟨(R u60 Z2252 60),(R Z6398 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3055 60),(R Z7011 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z562,(R Z4714 u126 126),Z562,Z562⟩,⟨(R u93 Z1492 93),Z5662,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u16 Z2442 16),(R (R Z6538 u98 98) u104 104),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3385,(R Z7269 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z927,(R (R Z4928 u15 15) u79 79),Z927,Z927⟩,⟨(R u103 Z1796 103),(R (R Z5984 u68 68) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,(R Z7540 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z150,Z4048,(R Z7705 u104 104),Z150⟩,⟨Z1205,(R (R Z5246 u15 15) u79 79),Z1205,Z1205⟩,⟨Z2050,Z6216,Z2050,Z2050⟩,⟨(R Z2866 u64 64),(R (R (R Z6847 u64 64) u68 68) u98 98),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z371 16),Z4376,(R Z7800 u104 104),(R u16 Z371 16)⟩,⟨Z1395,Z5480,Z1395,Z1395⟩,⟨(R Z2293 u124 124),Z6434,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7129 u98 98) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4770 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5716,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2507 113),(R Z6570 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7330,Z3496,Z3496⟩⟩,⟨⟨(R u84 Z1024 84),Z4969,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,(R Z6016 u68 68),Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R Z6743 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,(R (R Z7589 u98 98) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R Z7640 u88 88),(R u65 Z23 65)⟩,⟨Z1108,(R Z5022 u106 106),Z1108,Z1108⟩,⟨(R u45 Z1879 45),Z6074,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,(R Z6772 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z270,(R (R Z4208 u15 15) u79 79),(R (R Z7740 u64 64) u98 98),Z270⟩,⟨Z1307,(R (R Z5271 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨(R u60 Z2958 60),(R Z6867 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z475,Z4510,Z7827,Z475⟩,⟨(R u60 Z1432 60),(R Z5544 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2324 109),(R Z6474 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R Z7219 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4831 u106 106),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1606,(R Z5809 u126 126),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z6612 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R Z7373 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R (R Z7662 u88 88) u104 104),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R (R Z5209 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R Z6132 u98 98),Z1949,Z1949⟩,⟨(R u103 Z2819 103),(R (R Z6817 u64 64) u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R (R Z4234 u15 15) u79 79),(R (R Z7758 u64 64) u98 98),(R (R Z324 u15 15) u39 39)⟩,⟨Z1344,(R (R Z5298 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2236,Z6374,Z2236,Z2236⟩,⟨Z3038,(R Z6951 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z534 u15 15),(R Z4596 u106 106),(R Z7852 u64 64),(R Z534 u15 15)⟩,⟨(R u29 Z1473 29),Z5620,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2381 u78 78) u106 106) u126 126),Z6510,(R (R (R Z2381 u78 78) u106 106) u126 126),(R (R (R Z2381 u78 78) u106 106) u126 126)⟩,⟨Z3335,(R Z7248 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z883,(R Z4885 u106 106),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5907 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z6654,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3635,(R Z7505 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3994,(R Z7685 u88 88),(R u1 Z101 1)⟩,⟨Z1172,(R (R Z5230 u15 15) u79 79),Z1172,Z1172⟩,⟨(R (R u103 Z2026 103) u104 104),Z6184,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2844,(R Z6834 u68 68),Z2844,Z2844⟩⟩,⟨⟨Z359,Z4330,Z7778,Z359⟩,⟨Z1370,Z5439,Z1370,Z1370⟩,⟨(R u60 Z2258 60),(R Z6410 u98 98),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3062 60),Z7028,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4734 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1496 93),(R Z5688 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2467,(R Z6546 u98 98),Z2467,Z2467⟩,⟨Z3451,Z7283,Z3451,Z3451⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4933 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z5992 u68 68) u98 98),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,Z6696,Z2628,Z2628⟩,⟨Z3696,(R Z7544 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,Z4062,(R Z7710 u104 104),Z163⟩,⟨Z1215,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1215,Z1215⟩,⟨(R Z2055 u39 39),Z6240,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2877,(R Z6851 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4388,(R Z7804 u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1406,Z5494,Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3180 u64 64),(R Z7146 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4774 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1528 93),(R Z5733 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,(R (R Z7342 u64 64) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z4979,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1831,(R Z6024 u68 68),Z1831,Z1831⟩,⟨Z2734,(R (R Z6752 u68 68) u88 88),Z2734,Z2734⟩,⟨Z3762,Z7603,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R (R (R Z7644 u88 88) u98 98) u104 104),(R u65 Z27 65)⟩,⟨Z1117,Z5028,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6090,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2784 u126 126),(R (R Z6778 u64 64) u68 68),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z286,(R (R Z4214 u15 15) u79 79),(R (R Z7744 u98 98) u104 104),Z286⟩,⟨Z1316,(R (R Z5276 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2210,(R Z6290 u64 64),Z2210,Z2210⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6872 u68 68),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z488,(R Z4527 u106 106),Z7835,Z488⟩,⟨Z1442,(R Z5579 u126 126),Z1442,Z1442⟩,⟨Z2329,(R Z6482 u88 88),Z2329,Z2329⟩,⟨Z3310,(R (R Z7228 u88 88) u98 98),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4840,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1645,(R Z5838 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2549 113),(R Z6620 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3586,Z7381,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),(R (R Z5213 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6142,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u103 Z2823 103),(R (R (R Z6821 u68 68) u88 88) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z332,(R (R Z4239 u15 15) u79 79),(R (R Z7762 u64 64) u98 98),Z332⟩,⟨Z1352,(R (R Z5303 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2240,Z6382,Z2240,Z2240⟩,⟨Z3044,(R Z6979 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z546,(R Z4654 u106 106),Z546,Z546⟩,⟨(R u93 Z1484 93),(R Z5633 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z6518,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3351,(R Z7252 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z908,(R Z4899 u126 126),Z908,Z908⟩,⟨Z1735,(R Z5966 u68 68),Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z6662,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,(R Z7510 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4024 u106 106),(R (R Z7689 u98 98) u104 104),(R u65 Z125 65)⟩,⟨Z1193,(R (R Z5236 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2042,(R Z6194 u98 98),Z2042,Z2042⟩,⟨Z2852,(R (R Z6839 u68 68) u98 98),Z2852,Z2852⟩⟩,⟨⟨Z363,Z4350,(R Z7786 u64 64),Z363⟩,⟨Z1382,Z5460,Z1382,Z1382⟩,⟨Z2264,(R Z6418 u104 104),Z2264,Z2264⟩,⟨(R u60 Z3072 60),Z7066,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4740,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6554 u98 98),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3456,Z7287,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z968 84),Z4955,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1819,(R (R Z6000 u68 68) u104 104),Z1819,Z1819⟩,⟨(R u84 Z2661 84),(R Z6710 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3713,Z7559,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4084,Z7725,(R Z167 u20 20)⟩,⟨(R Z1222 u20 20),(R (R (R Z5256 u15 15) u79 79) u126 126),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2122 109),(R Z6248 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6855 u64 64) u68 68),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4442 u106 106),(R Z7808 u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1410,Z5505,Z1410,Z1410⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6450 u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨Z595,(R (R Z4779 u15 15) u79 79),Z595,Z595⟩,⟨(R u29 Z1555 29),Z5739,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3531,(R Z7353 u98 98),Z3531,Z3531⟩⟩,⟨⟨Z1042,Z4991,Z1042,Z1042⟩,⟨Z1835,Z6034,Z1835,Z1835⟩,⟨Z2749,(R (R Z6756 u68 68) u104 104),Z2749,Z2749⟩,⟨Z3773,(R Z7608 u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R Z7626 u64 64),(R u1 Z15 1)⟩,⟨(R u93 Z1082 93),Z5002,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z6058,Z1852,Z1852⟩,⟨Z2759,(R Z6761 u68 68),Z2759,Z2759⟩⟩,⟨⟨Z244,(R (R Z4196 u15 15) u79 79),(R (R Z7733 u98 98) u104 104),Z244⟩,⟨(R u93 Z1281 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z6262 u104 104),Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R (R Z6860 u68 68) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4464 u126 126),(R Z7813 u104 104),(R u65 Z447 65)⟩,⟨Z1416,Z5522,Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z6460 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z7185,Z3237,Z3237⟩⟩,⟨⟨(R Z614 u80 80),Z4804,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),Z5757,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R Z6598 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,(R Z7359 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u65 Z32 65)⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨Z1936,Z6114,Z1936,Z1936⟩,⟨Z2796,(R Z6799 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z296,(R (R Z4220 u15 15) u79 79),(R Z7749 u98 98),Z296⟩,⟨Z1330,(R (R (R Z5283 u15 15) u79 79) u126 126),Z1330,Z1330⟩,⟨Z2220,Z6358,Z2220,Z2220⟩,⟨Z2999,(R (R Z6877 u64 64) u68 68),Z2999,Z2999⟩⟩,⟨⟨(R Z509 u106 106),Z4556,Z7844,(R Z509 u106 106)⟩,⟨Z1451,Z5599,Z1451,Z1451⟩,⟨(R u45 Z2334 45),(R Z6494 u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7234 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4858,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5855 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6630,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,Z7393,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R (R Z7677 u64 64) u88 88),Z88⟩,⟨Z1158,(R (R (R Z5220 u15 15) u79 79) u126 126),Z1158,Z1158⟩,⟨(R u103 Z2015 103),Z6156,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2831,(R (R Z6826 u68 68) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4250 u15 15) u79 79),(R Z7771 u104 104),(R Z347 u79 79)⟩,⟨Z1357,(R (R (R Z5312 u15 15) u79 79) u126 126),Z1357,Z1357⟩,⟨Z2246,Z6392,Z2246,Z2246⟩,⟨(R Z3049 u124 124),(R Z6994 u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4690,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1489 93),Z5653,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R Z6532 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3359,(R Z7266 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4925 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1788 u39 39),(R Z5980 u68 68),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6672 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3672,(R Z7524 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4042 u126 126),(R (R Z7696 u64 64) u98 98),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R (R Z5242 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2047,Z6210,Z2047,Z2047⟩,⟨(R Z2862 u64 64),(R (R Z6844 u68 68) u98 98),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z368 16),Z4366,(R Z7797 u104 104),(R u16 Z368 16)⟩,⟨Z1391,(R Z5474 u106 106),Z1391,Z1391⟩,⟨(R (R Z2289 u106 106) u124 124),Z6428,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7115 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z575,Z4747,Z575,Z575⟩,⟨(R u29 Z1505 29),Z5704,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R Z6564 u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,Z7318,Z3491,Z3491⟩⟩,⟨⟨Z988,(R Z4964 u126 126),Z988,Z988⟩,⟨Z1824,(R Z6010 u68 68),Z1824,Z1824⟩,⟨(R Z2675 u124 124),(R (R Z6736 u68 68) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3722,Z7581,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R Z7636 u88 88),(R u65 Z20 65)⟩,⟨Z1095,(R Z5014 u106 106),Z1095,Z1095⟩,⟨(R (R Z1869 u68 68) u104 104),Z6066,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2772,(R (R Z6769 u68 68) u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4203 u15 15) u79 79),(R Z7737 u98 98),(R u14 Z262 14)⟩,⟨(R u93 Z1293 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2160,Z6274,Z2160,Z2160⟩,⟨Z2942,(R Z6864 u68 68),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z466 14),Z4476,Z7823,(R u14 Z466 14)⟩,⟨Z1425,(R Z5535 u106 106),Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6468 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z7210,Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4825,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5798 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z6606 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,(R Z7370 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R (R Z7659 u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1140,Z5053,Z1140,Z1140⟩,⟨Z1945,Z6126,Z1945,Z1945⟩,⟨(R Z2812 u39 39),(R Z6809 u68 68),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z300,(R (R Z4230 u15 15) u79 79),(R Z7754 u98 98),Z300⟩,⟨Z1341,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1341,Z1341⟩,⟨Z2225,Z6368,Z2225,Z2225⟩,⟨(R u60 Z3009 60),(R Z6893 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z522,Z4576,Z7849,Z522⟩,⟨(R u29 Z1468 29),Z5608,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6502 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3328,Z7241,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4867,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5868 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6640,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3620,(R (R Z7502 u88 88) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3982 u15 15) u79 79),(R (R Z7681 u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5225 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z6178,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2840,(R Z6830 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z356,Z4316,(R (R Z7775 u64 64) u104 104),Z356⟩,⟨Z1362,(R Z5429 u126 126),Z1362,Z1362⟩,⟨(R u60 Z2254 60),(R Z6402 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3056 60),(R Z7013 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4715 u126 126),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1493 93),Z5666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u16 Z2444 16),(R (R Z6540 u98 98) u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3417,(R Z7270 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z934,(R (R (R Z4930 u15 15) u79 79) u106 106),Z934,Z934⟩,⟨(R u103 Z1797 103),(R Z5986 u68 68),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),Z6683,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,(R Z7541 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4054 u15 15) u79 79),(R Z7707 u104 104),Z156⟩,⟨Z1209,(R (R Z5247 u15 15) u79 79),Z1209,Z1209⟩,⟨(R Z2052 u39 39),Z6218,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2867,(R (R Z6848 u68 68) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z372,Z4378,(R Z7801 u104 104),Z372⟩,⟨Z1396,(R Z5489 u106 106),Z1396,Z1396⟩,⟨(R (R Z2294 u106 106) u124 124),Z6436,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7132 u98 98),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z579,(R (R Z4771 u15 15) u79 79),Z579,Z579⟩,⟨(R u29 Z1509 29),(R Z5718 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R Z6572 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R Z7331 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4972 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1828,(R Z6018 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R Z6745 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3756,(R Z7590 u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7641 u88 88),(R u65 Z24 65)⟩,⟨Z1111,Z5023,Z1111,Z1111⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6078,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2781 u126 126),(R Z6774 u68 68),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z276,(R (R Z4210 u15 15) u79 79),(R (R Z7741 u98 98) u104 104),Z276⟩,⟨Z1309,(R (R Z5272 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2197,Z6282,Z2197,Z2197⟩,⟨(R u60 Z2959 60),(R (R Z6868 u64 64) u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4512,(R Z7831 u64 64),(R u14 Z477 14)⟩,⟨(R Z1434 u20 20),(R Z5549 u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3298,Z7220,Z3298,Z3298⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4836 u126 126),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u16 Z1623 16),Z5810,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2530 49),(R Z6614 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,(R Z7374 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R (R Z7663 u88 88) u104 104),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1950,Z6134,Z1950,Z1950⟩,⟨Z2820,(R (R Z6818 u68 68) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4235 u15 15) u79 79),(R Z7759 u98 98),(R (R Z325 u15 15) u39 39)⟩,⟨Z1347,(R (R Z5299 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2237,Z6376,Z2237,Z2237⟩,⟨Z3041,Z6952,Z3041,Z3041⟩⟩,⟨⟨Z536,Z4608,Z536,Z536⟩,⟨(R u29 Z1474 29),Z5621,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨Z3337,(R (R Z7249 u98 98) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4887 u106 106) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5954 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6656,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,(R Z7506 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4000,(R (R Z7686 u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z1186,(R (R Z5231 u15 15) u79 79),Z1186,Z1186⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6186 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2846,(R Z6836 u68 68),Z2846,Z2846⟩⟩,⟨⟨Z360,Z4331,Z7779,Z360⟩,⟨Z1374,(R Z5441 u126 126),Z1374,Z1374⟩,⟨(R u60 Z2259 60),(R Z6412 u98 98),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3066 60),Z7029,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z567,Z4736,Z567,Z567⟩,⟨(R u93 Z1497 93),(R Z5689 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,(R Z6548 u98 98),Z2473,Z2473⟩,⟨Z3452,Z7284,Z3452,Z3452⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4935 u15 15) u79 79) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1809 103),(R Z5994 u68 68),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2633 60),Z6704,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3707,(R (R Z7545 u64 64) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4070,(R (R Z7711 u64 64) u104 104),(R Z164 u20 20)⟩,⟨Z1216,(R (R Z5252 u15 15) u79 79),Z1216,Z1216⟩,⟨Z2056,Z6242,Z2056,Z2056⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6852 u68 68),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4402,(R Z7805 u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1407,Z5499,Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3181 u64 64),(R Z7147 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4775 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1531 93),(R Z5734 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z6582,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,(R Z7345 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z4980,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1832,(R (R Z6026 u64 64) u68 68),Z1832,Z1832⟩,⟨Z2738,(R Z6753 u68 68),Z2738,Z2738⟩,⟨Z3763,(R Z7605 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R (R Z7645 u88 88) u98 98),(R u65 Z28 65)⟩,⟨Z1118,(R Z5036 u106 106),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6094,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2785 u126 126),(R (R Z6794 u68 68) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z289,(R (R Z4215 u15 15) u79 79),(R (R Z7745 u98 98) u104 104),Z289⟩,⟨Z1321,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1321,Z1321⟩,⟨Z2212,Z6350,Z2212,Z2212⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6873 u64 64) u68 68),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z499,(R Z4546 u126 126),(R Z7836 u64 64),Z499⟩,⟨(R u84 Z1444 84),Z5587,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2330 45),(R Z6484 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7229 u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4848,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5839 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),(R Z6622 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,Z7386,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7668 u88 88),(R u65 Z66 65)⟩,⟨Z1148,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1148,Z1148⟩,⟨(R (R Z1973 u98 98) u104 104),Z6146,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u103 Z2827 103),(R (R Z6822 u68 68) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4240 u15 15) u79 79),(R Z7763 u98 98),(R u103 Z333 103)⟩,⟨Z1353,(R (R (R Z5305 u15 15) u79 79) u126 126),Z1353,Z1353⟩,⟨Z2241,Z6384,Z2241,Z2241⟩,⟨Z3045,(R Z6980 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z547,(R Z4659 u106 106),Z547,Z547⟩,⟨(R u93 Z1485 93),(R (R Z5636 u106 106) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z6520,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,(R Z7254 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z920 84),(R Z4903 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1736,(R Z5968 u68 68),Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6664,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3645,(R (R Z7511 u64 64) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R Z7690 u98 98),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z5237 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2043,(R Z6196 u98 98),Z2043,Z2043⟩,⟨Z2853,(R (R (R Z6840 u68 68) u98 98) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z364 16),Z4354,Z7788,(R u16 Z364 16)⟩,⟨Z1383,Z5464,Z1383,Z1383⟩,⟨Z2273,(R Z6420 u104 104),Z2273,Z2273⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7083 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4741,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1501 29),Z5694,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6556 u98 98),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3458,Z7290,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z969 84),Z4957,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1820,(R Z6002 u68 68),Z1820,Z1820⟩,⟨(R u84 Z2664 84),(R Z6712 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3715,Z7561,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4094 u106 106),(R Z7726 u64 64),(R u1 Z195 1)⟩,⟨(R Z1224 u20 20),(R (R Z5257 u15 15) u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2128 109),Z6252,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R (R Z6856 u68 68) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),(R Z4444 u106 106),(R Z7809 u104 104),(R u1 Z408 1)⟩,⟨Z1411,(R Z5508 u126 126),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z6452 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),Z7177,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z601,(R (R Z4780 u15 15) u79 79),Z601,Z601⟩,⟨(R u29 Z1557 29),Z5742,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6590,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3534,(R (R Z7354 u98 98) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u29 Z1044 29),Z4992,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,Z6038,Z1836,Z1836⟩,⟨Z2750,(R Z6757 u68 68),Z2750,Z2750⟩,⟨Z3774,(R Z7609 u104 104),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35312 ok35312)
