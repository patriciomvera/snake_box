import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s20020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960827142216) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 1044920335231418382) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162629) (lf 738671705970737172) (lf 59928820162629) (lf 59928820162629)) (lf 17248944320)) (node (node (lf 9731907719) (lf 918820091528314908) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688749) (lf 2097403) (lf 62125695688749) (lf 62125695688749)) (node (lf 1827019) (lf 130855172161606) (lf 1827019) (lf 1827019)) (lf 3408193)) (node (node (lf 79724190736521) (lf 8264961095818015064110) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 1130538758749208632) (lf 12953526455) (lf 12953526455)) (node (lf 7315693637) (lf 9076843020541638803512) (lf 7315693637) (lf 7315693637)) (lf 1335440)) (node (node (lf 1253401) (lf 14362001492) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669808) (lf 108860778528776) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16175194347) (lf 12885450816))) (node (node (node (lf 7158066364012550996100) (lf 94568200896536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 137998641954836) (lf 12416491657) (lf 12416491657)) (node (lf 130856783528078) (lf 7305649325995941199894) (lf 130856783528078) (lf 130856783528078)) (lf 3227913)) (node (node (lf 9597722763) (lf 8264925058224903012382) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 1098968479434702884) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820701) (lf 17181868148) (lf 6241820701) (lf 6241820701)) (lf 3293521)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548443) (lf 138005219033156) (lf 1548443) (lf 1548443)) (node (lf 7047274535) (lf 140750776565830) (lf 7047274535) (lf 7047274535)) (lf 783715955829489692)) (node (node (lf 101165338640532) (lf 1130512367248523272) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926681115943860034904130) (lf 1044909887320621064) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 141303419363561) (lf 131948912214083))) (node (node (node (lf 11074117765) (lf 918817892505059352) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 891797948437413910) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 17181212708) (lf 64327135043605) (lf 64327135043605)) (lf 3522845)) (node (node (lf 112710479126669) (lf 123155906297886) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857884217955877012) (lf 1062940781927301158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038111) (lf 828752495953510436) (lf 14967038111) (lf 14967038111)) (lf 3342703)) (node (node (lf 810733705035423876) (lf 12214501430) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 532541) (lf 138004279394384) (lf 532541) (lf 532541)) (lf 1908841) (lf 810737553727979550)) (node (node (lf 846763051944411276) (lf 698140415009931276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535120453701) (lf 76971183210508) (lf 44535120453701) (lf 44535120453701)) (lf 134706416615604) (lf 918817896531591192))) (node (node (node (lf 11208302727) (lf 8264925057125391384604) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 1269808) (lf 1433647) (lf 1433647)) (node (lf 712729) (lf 2097200) (lf 712729) (lf 712729)) (lf 3391789)) (node (node (lf 1215997190170861574) (lf 109962706092076) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9076626847213796245654) (lf 127553751547952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925351) (lf 135247849717808) (lf 1925351) (lf 1925351)) (lf 107212853870620)) (node (node (lf 100615582834823) (lf 1008916274136907848) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362592287) (lf 1130534364192292972) (lf 4362592287) (lf 4362592287)) (lf 7315497005) (lf 900815593925050414)) (node (node (lf 1400995) (lf 1130537656284774412) (lf 1400995) (lf 1400995)) (node (lf 7047094345) (lf 738668408778031118) (lf 7047094345) (lf 7047094345)) (lf 974953) (lf 94567664353324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080976070419546188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1098963530759962638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137707210) (lf 9003074038853966594068) (lf 129757137707210) (lf 129757137707210)) (lf 3162371)) (node (node (lf 84122371432581) (lf 112160655638556) (lf 84122371432581) (lf 84122371432581)) (node (lf 1369155863667154990) (lf 137999715532836) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 2056403) (lf 15838576720) (lf 2056403) (lf 2056403)) (lf 3178821)) (node (node (lf 9731948684) (lf 8265060175009817395246) (lf 9731948684) (lf 9731948684)) (node (lf 106115288703129) (lf 138001997414468) (lf 106115288703129) (lf 106115288703129)) (node (lf 6778560549) (lf 1153055657374416952) (lf 6778560549) (lf 6778560549)) (lf 734173610880778264)) (node (node (lf 1677910025) (lf 123159664394326) (lf 1677910025) (lf 1677910025)) (node (lf 106115624304824) (lf 135249057988616) (lf 106115624304824) (lf 106115624304824)) (lf 1974385) (lf 109956800512035))) (node (node (node (lf 2483101701) (lf 8264952076524132401176) (lf 2483101701) (lf 2483101701)) (node (lf 101166211170440) (lf 1071941933398343700) (lf 101166211170440) (lf 101166211170440)) (node (lf 62127843418185) (lf 82468741349398) (lf 62127843418185) (lf 62127843418185)) (lf 3178765)) (node (node (lf 1155085) (lf 8264961087021922041886) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 140748495478820) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101305037) (lf 747687702660694052) (lf 15101305037) (lf 15101305037)) (lf 3375457)) (node (node (lf 86321931657363) (lf 112162266251316) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564827) (lf 138001997496390) (lf 1564827) (lf 1564827)) (node (lf 7986798631) (lf 1108016358136594512) (lf 7986798631) (lf 7986798631)) (lf 900827138327379996)) (node (node (lf 1269787) (lf 1130531058946473992) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 1153056753664835592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140753663541480) (lf 1597524))) (node (node (node (lf 1006706695) (lf 10201235480) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 1044920335768289302) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426780905495) (lf 129753513033766) (lf 65426780905495) (lf 65426780905495)) (lf 3473695)) (node (node (lf 112711552966797) (lf 8855220876281263800364) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 1130537658029604902) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101313244) (lf 1107975676206022692) (lf 15101313244) (lf 15101313244)) (lf 3187075)) (node (node (lf 47832447000599) (lf 900825484228100160) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 138004682096720) (lf 4094009373) (lf 4094009373)) (lf 15638257865) (lf 10940039198)) (node (node (lf 10551816850382935736334) (lf 747682759690207244) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5436416071) (lf 6051207674188580175886) (lf 5436416071) (lf 5436416071)) (lf 16443539636) (lf 810733704497758236))) (node (node (node (lf 13355835527) (lf 8264952078723155656732) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 1269828) (lf 61026184060943) (lf 61026184060943)) (node (lf 5704851481) (lf 135252279214136) (lf 5704851481) (lf 5704851481)) (lf 3211569)) (node (node (lf 87420906365063) (lf 8855355984270085161004) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772813337) (lf 134150821412912) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 1108019656671526960) (lf 1990891) (lf 1990891)) (lf 98966986424372)) (node (node (lf 118208171532435) (lf 123158724870216) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 1130538762373087342) (lf 12953575607) (lf 12953575607)) (lf 132507057823949) (lf 1080971124630487086)) (node (node (lf 10773348923200854310916) (lf 10403037198) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147913) (lf 9076536752677232869390) (lf 128106595147913) (lf 128106595147913)) (lf 7852597305) (lf 918829991159496750)))) (node (node (node (node (lf 1335429) (lf 14362476630) (lf 1335429) (lf 1335429)) (node (lf 127005875298439) (lf 698140415546802196) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062970472097464460) (lf 10066722838) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3227907)) (node (node (lf 13490004101) (lf 117658213859356) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 891802896575283236) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956932425629850) (lf 2097232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3342661)) (node (node (lf 3422724115) (lf 8855446057362144362542) (lf 3422724115) (lf 3422724115)) (node (lf 516157) (lf 138004279394372) (lf 516157) (lf 516157)) (node (lf 16443613413) (lf 127550328799300) (lf 16443613413) (lf 16443613413)) (lf 89620398899224)) (node (node (lf 3825410069) (lf 10402988040) (lf 3825410069) (lf 3825410069)) (node (lf 140750441906360) (lf 1071931485487235080) (lf 140750441906360) (lf 140750441906360)) (lf 62129856913457) (lf 13423370312))) (node (node (node (lf 4630618117) (lf 7527136356769936703512) (lf 4630618117) (lf 4630618117)) (node (lf 127555698196616) (lf 738675561106538518) (lf 127555698196616) (lf 127555698196616)) (node (lf 1513271053890756684) (lf 11006410788) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 3277077)) (node (node (lf 86321394720907) (lf 8265006123018195828766) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025317) (lf 91269867536422) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 828752495148138532) (lf 1826911) (lf 1826911)) (lf 3539297)) (node (node (lf 99516339658901) (lf 8855401024664405458996) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056371) (lf 1071965573368102982) (lf 2056371) (lf 2056371)) (node (lf 15638257863) (lf 1153056760107286632) (lf 15638257863) (lf 15638257863)) (lf 107212853379100)) (node (node (lf 1302683) (lf 1098963530357309448) (lf 1302683) (lf 1302683)) (node (lf 12027736550504384708614) (lf 9395896332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880275) (lf 15033983072))) (node (node (node (lf 1543626759) (lf 123155503644696) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 1098963531296833558) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1108007568553951382) (lf 557104) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227941)) (node (node (lf 7527046286980976582794) (lf 7896017206044386557996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93696104730989123407855638) (lf 140754334040102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 1153055656032239652) (lf 843877) (lf 843877)) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 963875879145603136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559213) (lf 17181139024) (lf 12953559213) (lf 12953559213)) (lf 1080992019110461640) (lf 810742501865848876)) (node (node (lf 999886538786652302) (lf 891797947766325260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4899528713) (lf 9530015758) (lf 4899528713) (lf 4899528713)) (lf 135805928259798) (lf 900806796556959774))) (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 1269840) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 598041) (lf 15838576708) (lf 598041) (lf 598041)) (lf 3424565)) (node (node (lf 10671497359) (lf 11543412780) (lf 10671497359) (lf 10671497359)) (node (lf 3825655833) (lf 138001057873976) (lf 3825655833) (lf 3825655833)) (node (lf 1990819) (lf 101160439021624) (lf 1990819) (lf 1990819)) (lf 112161125957708)) (node (node (lf 118209782210711) (lf 13690896460) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 630578719186059272) (lf 12819292319) (lf 12819292319)) (lf 1080994218402152652) (lf 98966985932852)) (node (node (lf 11611185285) (lf 137998239137806) (lf 11611185285) (lf 11611185285)) (node (lf 127556839325832) (lf 91269397528596) (lf 127556839325832) (lf 127556839325832)) (lf 2056427) (lf 12080775220)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (node (lf 15637733541) (lf 747682760227078164) (lf 15637733541) (lf 15637733541)) (node (lf 16040648847) (lf 6125057705276382412822) (lf 16040648847) (lf 16040648847)) (lf 3514795)) (node (node (lf 13490135177) (lf 774706002963824670) (lf 13490135177) (lf 13490135177)) (node (lf 16308953267) (lf 1062939682415673380) (lf 16308953267) (lf 16308953267)) (node (lf 794717) (lf 135255768875116) (lf 794717) (lf 794717)) (lf 3293511)) (node (node (lf 29139004465171) (lf 8265006135112823734324) (lf 29139004465171) (lf 29139004465171)) (node (lf 11584834534455200006170) (lf 138004682096708) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892455) (lf 135247849717828) (lf 1892455) (lf 1892455)) (lf 10939990040)) (node (node (lf 101715094462601) (lf 137997836484616) (lf 101715094462601) (lf 101715094462601)) (node (lf 680003) (lf 1044909887320522760) (lf 680003) (lf 680003)) (lf 62129722499121) (lf 13691805772))) (node (node (node (lf 9463472261) (lf 900803493995544600) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 137998776008726) (lf 15772000427) (lf 15772000427)) (node (lf 16309182611) (lf 129753378816036) (lf 16309182611) (lf 16309182611)) (lf 3391773)) (node (node (lf 86321394720901) (lf 112160789856286) (lf 86321394720901) (lf 86321394720901)) (node (lf 6936804533563976614036) (lf 91269867634726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101321431) (lf 1071946878650023972) (lf 15101321431) (lf 15101321431)) (lf 3342697)) (node (node (lf 702645114753925252) (lf 8265006136212335362102) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150015983770) (lf 1130538759688732742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040911015) (lf 10940022812)) (node (node (lf 10478020865789331144716) (lf 140747891343368) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15503909063) (lf 17181016076) (lf 15503909063) (lf 15503909063)) (lf 958517) (lf 774702708455473176))) (node (node (node (lf 4764917767) (lf 6641602571436743295004) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 11007123492) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510272585) (lf 15838576688) (lf 6510272585) (lf 6510272585)) (lf 3227943)) (node (node (lf 25840603750411) (lf 8265006130714777223212) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968320663) (lf 108862053597232) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 5369266224) (lf 1925349) (lf 1925349)) (lf 3539325)) (node (node (lf 118207768879251) (lf 123158187999296) (lf 118207768879251) (lf 118207768879251)) (node (lf 12684992669) (lf 1130534363923857512) (lf 12684992669) (lf 12684992669)) (lf 1941613) (lf 918841537910636588)) (node (node (lf 319523) (lf 1062934733606715404) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 17181032462) (lf 44535120437257) (lf 44535120437257)) (lf 135805122822326) (lf 783720902826508332))) (node (node (node (lf 9740205143286557491204) (lf 105563585773596) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071952929991475342) (lf 15973179502) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810635) (lf 2097220) (lf 1810635) (lf 1810635)) (lf 3391803)) (node (node (lf 10671480967) (lf 123156845821996) (lf 10671480967) (lf 10671480967)) (node (lf 4362543129) (lf 138001057972280) (lf 4362543129) (lf 4362543129)) (node (lf 7852597349) (lf 1044936275599687736) (lf 7852597349) (lf 7852597349)) (lf 117657408553027)) (node (node (lf 7896026205551489900690) (lf 8855446073854818779212) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11806208975238779568176) (lf 7305586267904576503816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1067481769849749676) (lf 12215148598)) (node (node (lf 99517413499013) (lf 137998239301646) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925323) (lf 130851816718356) (lf 1925323) (lf 1925323)) (lf 208914457788476) (lf 12214992950))))) (node (node (node (node (node (lf 90117) (lf 963880281084444744) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 1130531059349127182) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388872717) (lf 8707601874500905631764) (lf 44535388872717) (lf 44535388872717)) (lf 17248813248)) (node (node (lf 110510650499207) (lf 7896125283639350624284) (lf 110510650499207) (lf 110510650499207)) (node (lf 62126769446959) (lf 747687708499165220) (lf 62126769446959) (lf 62126769446959)) (node (lf 2056415) (lf 135253218738246) (lf 2056415) (lf 2056415)) (lf 3506497)) (node (node (lf 79724123619464) (lf 100067235512366) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719513) (lf 140749837656120) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315693605) (lf 9003074058645175894072) (lf 7315693605) (lf 7315693605)) (lf 1179715)) (node (node (lf 13745439023113) (lf 1080987063388209236) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913452080) (lf 9127460872) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16175194343) (lf 918844280247222307))) (node (node (node (lf 1089541) (lf 7527055291976643887128) (lf 1089541) (lf 1089541)) (node (lf 15637880997) (lf 891797948303196180) (lf 15637880997) (lf 15637880997)) (node (lf 130856783495310) (lf 8560027923010472411158) (lf 130856783495310) (lf 130856783495310)) (lf 3260681)) (node (node (lf 11476770955) (lf 98966650126366) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 1130537657895387172) (lf 31339638464533) (lf 31339638464533)) (node (lf 761933) (lf 17181884534) (lf 761933) (lf 761933)) (lf 3342673)) (node (node (lf 29139004465157) (lf 918833285667848244) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 17181139012) (lf 2056381) (lf 2056381)) (node (lf 7449927751) (lf 1099005860212703312) (lf 7449927751) (lf 7449927751)) (lf 878297595318222876)) (node (node (lf 828746454143238280) (lf 85221278613512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926090784102505085681668) (lf 1062924286098538504) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 141303419347177) (lf 688163))) (node (node (node (lf 11074183301) (lf 112160387203096) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 1130512368188047382) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 11140464678) (lf 1761367) (lf 1761367)) (lf 3359007)) (node (node (lf 112711552868493) (lf 131951999451166) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424645268) (lf 1130533259983028262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826975) (lf 7305739405685070168100) (lf 1826975) (lf 1826975)) (lf 3482023)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 129752774836304) (lf 4094074925) (lf 4094074925)) (lf 7584161895) (lf 819744752982736926)) (node (node (lf 990895282651873428) (lf 10403020812) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4899528773) (lf 1044912086343876620) (lf 4899528773) (lf 4899528773)) (lf 16443654324) (lf 83572548075544))) (node (node (node (lf 13355786375) (lf 8855220867485170778140) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 2056240) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510256201) (lf 127555697705016) (lf 6510256201) (lf 6510256201)) (lf 3457325)) (node (node (lf 87420906365067) (lf 918828887621337132) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651826838) (lf 138004279394352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 17180524592) (lf 1990887) (lf 1990887)) (lf 94568939913260)) (node (node (lf 118207768879239) (lf 1080973869248577608) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309039) (lf 1130537662727225452) (lf 4228309039) (lf 4228309039)) (lf 110016382146554406048989228) (lf 900827139535339566)) (node (node (lf 1466531) (lf 140747891376140) (lf 1466531) (lf 1466531)) (node (lf 5436416009) (lf 7305649321597894688782) (lf 5436416009) (lf 5436416009)) (lf 7986815033) (lf 1080958478233501740)))) (node (node (node (node (lf 1106053) (lf 13691387980) (lf 1106053) (lf 1106053)) (node (lf 12282355879) (lf 1130537656418992142) (lf 12282355879) (lf 12282355879)) (node (lf 120960038027404) (lf 1153055654958497812) (lf 120960038027404) (lf 120960038027404)) (lf 3187075)) (node (node (lf 9731907717) (lf 1008892084881096732) (lf 9731907717) (lf 9731907717)) (node (lf 1369155863667154988) (lf 828752501791981604) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1728667) (lf 15972810832) (lf 1728667) (lf 1728667)) (lf 3195205)) (node (node (lf 9731948680) (lf 1008901980485746734) (lf 9731948680) (lf 9731948680)) (node (lf 12416622745) (lf 10402529348) (lf 12416622745) (lf 12416622745)) (node (lf 15906709733) (lf 108857020432452) (lf 15906709733) (lf 15906709733)) (lf 774708756306296856)) (node (node (lf 3825410071) (lf 131955757547606) (lf 3825410071) (lf 3825410071)) (node (lf 1153027620231151800) (lf 7305658325498614562824) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129856946257) (lf 1080973872671359048))) (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (node (lf 127555698213028) (lf 1130537656821645332) (lf 127555698213028) (lf 127555698213028)) (node (lf 62128917192781) (lf 91270471270436) (lf 62128917192781) (lf 62128917192781)) (lf 3244301)) (node (node (lf 24740957888523) (lf 100066161770526) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322573477) (lf 91269867372582) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101304989) (lf 7305658340891777351716) (lf 15101304989) (lf 15101304989)) (lf 3408225)) (node (node (lf 99516071190675) (lf 1008905279020630068) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056383) (lf 1044943975603830854) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 140753998102608) (lf 6912794663) (lf 6912794663)) (lf 918820090991370268)) (node (node (lf 237595) (lf 1062934733338279944) (lf 237595) (lf 237595)) (node (lf 1630279) (lf 90169349013516) (lf 1630279) (lf 1630279)) (lf 140753663525096) (lf 14362632278))) (node (node (node (lf 1543577607) (lf 8265105198911463276568) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 1130531059885998102) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116066455) (lf 130853024677926) (lf 135804116066455) (lf 135804116066455)) (lf 3522847)) (node (node (lf 6346382602072256233604) (lf 7379508371979579588652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508503) (lf 1107976778201088038) (lf 65424767508503) (lf 65424767508503)) (node (lf 140752589668572) (lf 8560181053094384680996) (lf 140752589668572) (lf 140752589668572)) (lf 3219847)) (node (node (lf 30238650327059) (lf 109964048269376) (lf 30238650327059) (lf 30238650327059)) (node (lf 499757) (lf 134150821412944) (lf 499757) (lf 499757)) (lf 16175145189) (lf 10603749406)) (node (node (lf 10551960982613777399830) (lf 85221546786828) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729796874311) (lf 90169483231246) (lf 57729796874311) (lf 57729796874311)) (lf 2023543) (lf 900805697045331996))) (node (node (node (lf 11208417415) (lf 8855247889082935050268) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 2056260) (lf 25841409253391) (lf 25841409253391)) (node (lf 696345) (lf 13288128580) (lf 696345) (lf 696345)) (lf 3244337)) (node (node (lf 96216999387271) (lf 112161729380396) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 138005084799024) (lf 3825655861) (lf 3825655861)) (node (lf 1925315) (lf 140753863868464) (lf 1925315) (lf 1925315)) (lf 100066498052150)) (node (node (lf 118209782145171) (lf 131954818023496) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575599) (lf 140753864188020) (lf 12953575599) (lf 12953575599)) (lf 132507057823917) (lf 11678277678)) (node (node (lf 10773348927598900822020) (lf 738675560569667598) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15570903238) (lf 78070694838286) (lf 15570903238) (lf 15570903238)) (lf 958521) (lf 963865987433283630)))) (node (node (node (node (lf 1597573) (lf 15033565280) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 10403086356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137707148) (lf 129752439291926) (lf 129757137707148) (lf 129757137707148)) (lf 3260675)) (node (node (lf 10268844169) (lf 8855446047466539712540) (lf 10268844169) (lf 10268844169)) (node (lf 12148170899) (lf 1130512369127571492) (lf 12148170899) (lf 12148170899)) (node (lf 1810525) (lf 134155988795496) (lf 1810525) (lf 1810525)) (lf 3162439)) (node (node (lf 10134659219) (lf 123156980039726) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 129752774836292) (lf 499755) (lf 499755)) (node (lf 15906676901) (lf 129749620490308) (lf 15906676901) (lf 15906676901)) (lf 963877532842246168)) (node (node (lf 3825410057) (lf 1130493675550572552) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 140746615554056) (lf 565315) (lf 565315)) (lf 62129856716849) (lf 112155823800387))) (node (node (node (lf 2483200005) (lf 864774696976515096) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 747682760361295894) (lf 3154485291) (lf 3154485291)) (node (lf 1513271053890756680) (lf 108862657576996) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3162391)) (node (node (lf 95117487743115) (lf 900806792530427934) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 137999849914406) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338135) (lf 90164517273636) (lf 6510338135) (lf 6510338135)) (lf 3178857)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (node (lf 1400987) (lf 1130534361642156102) (lf 1400987) (lf 1400987)) (node (lf 15638257831) (lf 1153056760509939822) (lf 15638257831) (lf 15638257831)) (lf 1008895937198424092)) (node (node (lf 1269907) (lf 1130537656016338952) (lf 1269907) (lf 1269907)) (node (lf 14430052551) (lf 129751768203276) (lf 14430052551) (lf 14430052551)) (lf 9224480056519836713138) (lf 16107462768))) (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 1130537656955863062) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798001593970114710) (lf 13288128560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 7527046286980775231620) (lf 8855247897879028072492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 138001057775664) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 91264834371622) (lf 876645) (lf 876645)) (lf 3441021)) (node (node (lf 84023517546408279848181766) (lf 1008911876090396736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953559197) (lf 1062977065811017832) (lf 12953559197) (lf 12953559197)) (lf 7449976939) (lf 819749701120606252)) (node (node (lf 999903581552459926) (lf 85221547048972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259986953) (lf 129751902421006) (lf 57729259986953) (lf 57729259986953)) (lf 135805928259766) (lf 918821195066474526))) (node (node (node (lf 1188963496369373188) (lf 7527136358968959959068) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 15570526312) (lf 131403384938639) (lf 131403384938639)) (node (lf 12765570287955020955674) (lf 15972810820) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3359031)) (node (node (lf 11745239183) (lf 8855401020266358947884) (lf 11745239183) (lf 11745239183)) (node (lf 35737953542169) (lf 891813891691561016) (lf 35737953542169) (lf 35737953542169)) (node (lf 8929278100447367282850) (lf 1107986671322300472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 112163273441356)) (node (node (lf 118209782145159) (lf 8265105227498765598796) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 81372987424776) (lf 12819226783) (lf 12819226783)) (lf 1080994218402152620) (lf 1080962877555081268)) (node (node (lf 15369347237) (lf 828747553117241358) (lf 15369347237) (lf 15369347237)) (node (lf 15570903176) (lf 9932505108) (lf 15570903176) (lf 15570903176)) (lf 208914994790492) (lf 900819990696493110)))) (node (node (node (node (lf 1204363) (lf 7379409281792660979736) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 1130494775867523092) (lf 12416508041) (lf 12416508041)) (node (lf 130856783528134) (lf 738672805482364950) (lf 130856783528134) (lf 130856783528134)) (lf 3547567)) (node (node (lf 7379382255801213173892) (lf 7895981169550786134046) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16308920467) (lf 1130533259848810532) (lf 16308920467) (lf 16308920467)) (node (lf 6510321693) (lf 17181802604) (lf 6510321693) (lf 6510321693)) (lf 3342663)) (node (node (lf 46731190509587) (lf 7527172400960118521908) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564861) (lf 134150821412932) (lf 1564861) (lf 1564861)) (node (lf 7449944167) (lf 17180524612) (lf 7449944167) (lf 7449944167)) (lf 10201096216)) (node (node (lf 101715094446217) (lf 1130504670667014152) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 1062924286098440200) (lf 1630403) (lf 1630403)) (lf 62129454063665) (lf 117653516222499))) (node (node (node (lf 10000343173) (lf 7896107267041817853976) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 1130504671606538262) (lf 11745452171) (lf 11745452171)) (node (lf 7852433477) (lf 130852890460196) (lf 7852433477) (lf 7852433477)) (lf 3440925)) (node (node (lf 95117487743109) (lf 963857187447930910) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759972) (lf 137999850012710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843423) (lf 1098968476816900132) (lf 1843423) (lf 1843423)) (lf 3244397)) (node (node (lf 810733705035423890) (lf 7896107283534492270646) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362575925) (lf 140750777180230) (lf 4362575925) (lf 4362575925)) (lf 16577781959) (lf 10469531676)) (node (node (lf 10478164998020038606868) (lf 140754333794312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14430036103) (lf 9002749775282748817420) (lf 14430036103) (lf 14430036103)) (lf 7852433461) (lf 783709907710230552))) (node (node (node (lf 4765048839) (lf 6715389547731715719196) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 16845668388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 794711) (lf 15972810800) (lf 794711) (lf 794711)) (lf 3309863)) (node (node (lf 25840603750407) (lf 7527172396562072010796) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 138001997414448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 130849266237488) (lf 1990885) (lf 1990885)) (lf 3383707)) (node (node (lf 87421443301511) (lf 918844280784126024) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564735) (lf 1130537662458789992) (lf 1564735) (lf 1564735)) (lf 7584194637) (lf 94563637493795)) (node (node (lf 417827) (lf 1071941932861472780) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 6125057700878335901710) (lf 7047028805) (lf 7047028805)) (lf 1112522164304265398) (lf 810742500590780460))) (node (node (node (lf 1188989885655097350) (lf 7527172387765978988572) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1071961176664260750) (lf 16846274670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056413) (lf 13288210502) (lf 2056413) (lf 2056413)) (lf 3473723)) (node (node (lf 11745222791) (lf 131952938975276) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 1130531062167699512) (lf 106115288719541) (lf 106115288719541)) (node (lf 7047258181) (lf 1098979471933440056) (lf 7047258181) (lf 7047258181)) (lf 123158389719136)) (node (node (lf 7896026202252887867526) (lf 123158993305676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568176) (lf 90169080578056) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1080994217999302828) (lf 12214362166)) (node (node (lf 125906229502117) (lf 891797947900542990) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663115) (lf 134150351650836) (lf 1663115) (lf 1663115)) (lf 1711431637323710524) (lf 105562780631104))))) (node (node (node (node (node (lf 155655) (lf 1080973871396290632) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 1071941932995690510) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162573) (lf 8707691946493453205524) (lf 59928820162573) (lf 59928820162573)) (lf 141303352131776)) (node (node (lf 10268778631) (lf 8265060165114212745244) (lf 10268778631) (lf 10268778631)) (node (lf 62126769446957) (lf 1130494776941264932) (lf 62126769446957) (lf 62126769446957)) (node (lf 1826971) (lf 17181491270) (lf 1826971) (lf 1826971)) (lf 3522881)) (node (node (lf 79724123619464) (lf 8265006131814288850990) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639129) (lf 140754334187576) (lf 12416639129) (lf 12416639129)) (node (lf 7852564549) (lf 1153051259327840312) (lf 7852564549) (lf 7852564549)) (lf 1597584)) (node (node (lf 1677910037) (lf 15033172052) (lf 1677910037) (lf 1677910037)) (node (lf 141300197744825) (lf 129751499767816) (lf 141300197744825) (lf 141300197744825)) (lf 16175194287) (lf 918844286085726280))) (node (node (node (lf 872488965) (lf 8264925054926368129048) (lf 872488965) (lf 872488965)) (node (lf 15637717129) (lf 85222083919892) (lf 15637717129) (lf 15637717129)) (node (lf 1071978770662473870) (lf 8781388851895389683734) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3293449)) (node (node (lf 11476787339) (lf 7379517371482252951582) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 1107975678689460260) (lf 64325255864357) (lf 64325255864357)) (node (lf 6241755165) (lf 747687701318516772) (lf 6241755165) (lf 6241755165)) (lf 3359067)) (node (node (lf 46732801187861) (lf 7896125296833490157620) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 17181925444) (lf 1564851) (lf 1564851)) (node (lf 7449927719) (lf 140753058463824) (lf 7449927719) (lf 7449927719)) (lf 810737553593761820)) (node (node (lf 101165338640520) (lf 137997836746760) (lf 101165338640520) (lf 101165338640520)) (node (lf 97926681079912863791333380) (lf 1098953083654373384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507124990184) (lf 1335380))) (node (node (node (lf 738671712145571973) (lf 963853888913047576) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26941055082509) (lf 85222218137622) (lf 26941055082509) (lf 26941055082509)) (node (lf 7986667591) (lf 11140628518) (lf 7986667591) (lf 7986667591)) (lf 3408159)) (node (node (lf 95118293049477) (lf 7527055302971760164908) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 1071947981182058534) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 891802890871013412) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 138004547862608) (lf 4094074909) (lf 4094074909)) (lf 13282160193960349040712) (lf 918823944785068062)) (node (node (lf 990895282651873420) (lf 738675560435449868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729259987013) (lf 1062926485121794060) (lf 57729259987013) (lf 57729259987013)) (lf 134706416615604) (lf 10201727000))) (node (node (node (lf 10134610055) (lf 95667980976156) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 12349300792) (lf 26941189316623) (lf 26941189316623)) (node (lf 794709) (lf 129754720993336) (lf 794709) (lf 794709)) (lf 3457327)) (node (node (lf 96216999387275) (lf 7896125292435443646508) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 129752774836272) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 140753326932016) (lf 1892547) (lf 1892547)) (lf 95668451541038)) (node (node (lf 118209782161559) (lf 13422461000) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309023) (lf 1099009161364930670) (lf 4228309023) (lf 4228309023)) (lf 132507057873101) (lf 918829992434565166)) (node (node (lf 1351717) (lf 698140415144149006) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 8781388847497343172622) (lf 57729796874249) (lf 57729796874249)) (lf 974905) (lf 11543904300)))) (node (node (node (node (lf 1138821) (lf 131951059927124) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 1107970730014720014) (lf 12282290311) (lf 12282290311)) (node (lf 129756131049612) (lf 90170020102166) (lf 129756131049612) (lf 129756131049612)) (lf 3195139)) (node (node (lf 110510650499205) (lf 1080949679992766492) (lf 110510650499205) (lf 110510650499205)) (node (lf 3691421747) (lf 90170355908644) (lf 3691421747) (lf 3691421747)) (node (lf 2056395) (lf 16375513168) (lf 2056395) (lf 2056395)) (lf 3227973)) (node (node (lf 9731932296) (lf 1080959575597416494) (lf 9731932296) (lf 9731932296)) (node (lf 12953526425) (lf 16844980292) (lf 12953526425) (lf 12953526425)) (node (lf 16443580645) (lf 1062958370958917700) (lf 16443580645) (lf 16443580645)) (lf 810737553325326360)) (node (node (lf 31337759285257) (lf 131956428636256) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922748) (lf 74771354484744) (lf 140750441922748) (lf 140750441922748)) (lf 62129856946225) (lf 13423108168))) (node (node (node (lf 1409392645) (lf 8264961083723387158552) (lf 1409392645) (lf 1409392645)) (node (lf 127554490237064) (lf 140747891441684) (lf 127554490237064) (lf 127554490237064)) (node (lf 62128917192777) (lf 11006246948) (lf 62128917192777) (lf 62128917192777)) (lf 3162383)) (node (node (lf 42334217805837) (lf 864777995511398430) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 137999849750566) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832738461) (lf 9002758795676143108132) (lf 14832738461) (lf 14832738461)) (lf 3490145)) (node (node (lf 99516339626131) (lf 1080962874132299828) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 1130531063107223622) (lf 1466539) (lf 1466539)) (node (lf 16040927463) (lf 9003074085033454960744) (lf 16040927463) (lf 16040927463)) (lf 918841536836894748)) (node (node (lf 253979) (lf 1130533257969762312) (lf 253979) (lf 253979)) (node (lf 12027736542807803314182) (lf 9395634188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7852679219) (lf 14362001475))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 1130533258909286422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1108007568553951430) (lf 135251071254566) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178789)) (node (node (lf 7526974222789667537028) (lf 7527082324569524437036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 1130538757541249062) (lf 65424633159703) (lf 65424633159703)) (node (lf 17181712606) (lf 9002902910864219226148) (lf 17181712606) (lf 17181712606)) (lf 3375485)) (node (node (lf 47832447049751) (lf 918839882737614912) (lf 47832447049751) (lf 47832447049751)) (node (lf 499741) (lf 138005084799056) (lf 499741) (lf 499741)) (lf 15638241481) (lf 783720904101576748)) (node (node (lf 10551960982613777399822) (lf 828747552983023628) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453641) (lf 91268994875406) (lf 44535120453641) (lf 44535120453641)) (lf 7986667575) (lf 85771571331100))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (node (lf 34637770711055) (lf 13288824902) (lf 34637770711055) (lf 34637770711055)) (node (lf 794697) (lf 655428) (lf 794697) (lf 794697)) (lf 3309873)) (node (node (lf 9731956871) (lf 1008900880974118956) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558553) (lf 138005219033136) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925283) (lf 140753998102576) (lf 1925283) (lf 1925283)) (lf 105564056191040)) (node (node (lf 100615985488007) (lf 1008918473160163404) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575583) (lf 140753998405750) (lf 12953575583) (lf 12953575583)) (lf 132507057627309) (lf 819754099167117364)) (node (node (lf 88255274414894044026257412) (lf 747682759824424974) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490503816) (lf 82473304375316) (lf 13490503816) (lf 13490503816)) (lf 860217) (lf 11678122030)))) (node (node (node (node (lf 1204359) (lf 16107307120) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 738675560972320788) (lf 12416508069) (lf 12416508069)) (node (lf 13624729743) (lf 134150485868566) (lf 13624729743) (lf 13624729743)) (lf 3326211)) (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (node (lf 16308936883) (lf 1044925283906158628) (lf 16308936883) (lf 16308936883)) (node (lf 6510321749) (lf 135255500439656) (lf 6510321749) (lf 6510321749)) (lf 3211591)) (node (node (lf 7748434236364146507923) (lf 8264961099116549947444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 138004547862596) (lf 516147) (lf 516147)) (node (lf 16443547813) (lf 130849266335812) (lf 16443547813) (lf 16443547813)) (lf 1008913529116033048)) (node (node (lf 84122774184073) (lf 1130494775062216712) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 9076626821371245559816) (lf 581699) (lf 581699)) (lf 62129722695761) (lf 1080976073842098252))) (node (node (node (lf 4630683653) (lf 8265006119719660945432) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 1130494776001740822) (lf 11745468587) (lf 11745468587)) (node (lf 16309215443) (lf 11006509092) (lf 16309215443) (lf 16309215443)) (lf 3277079)) (node (node (lf 112709673787531) (lf 7896107270340352737310) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702859460757) (lf 891803996086911014) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510338079) (lf 891802890870849572) (lf 6510338079) (lf 6510338079)) (lf 3211625)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1098987171132375110) (lf 2056363) (lf 2056363)) (lf 16577847527) (lf 1080953531236483100)) (node (node (lf 1269899) (lf 1107970729612066824) (lf 1269899) (lf 1269899)) (node (lf 13490512007) (lf 134149814779916) (lf 13490512007) (lf 13490512007)) (lf 2007157) (lf 16107724912))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 1130538756467507222) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510272597) (lf 655408) (lf 6510272597) (lf 6510272597)) (lf 3326245)) (node (node (lf 7527046286980976582788) (lf 98967589650476) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135802102669479) (lf 10402431024) (lf 135802102669479) (lf 135802102669479)) (node (lf 843843) (lf 1107986671322202160) (lf 843843) (lf 843843)) (lf 3473789)) (node (node (lf 87421443301523) (lf 12885590080) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 1130533264412213352) (lf 12685058221) (lf 12685058221)) (lf 16040960235) (lf 900814494413422636)) (node (node (lf 999903581552459918) (lf 137998105182220) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5436416069) (lf 130851414065166) (lf 5436416069) (lf 5436416069)) (lf 135805928128694) (lf 86871082958878))) (node (node (node (lf 9740205143286557491204) (lf 864776895999770652) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 855780147877691534) (lf 16846225512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827037) (lf 16375513156) (lf 1827037) (lf 1827037)) (lf 3424567)) (node (node (lf 10671480971) (lf 117659287601196) (lf 10671480971) (lf 10671480971)) (node (lf 4362543157) (lf 1130512370469748792) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 891813886658396216) (lf 1876069) (lf 1876069)) (lf 9664364611)) (node (node (lf 6715326495144419672198) (lf 8855401037858544992332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864796144030826654) (lf 82472499068936) (lf 864796144030826654) (lf 864796144030826654)) (lf 8855504637150434525356) (lf 12080930868)) (node (node (lf 12148056197) (lf 1130504671069667342) (lf 12148056197) (lf 12148056197)) (node (lf 1679563) (lf 101165002326036) (lf 1679563) (lf 1679563)) (lf 208914994790460) (lf 918834389206007862)))) (node (node (node (node (lf 1335435) (lf 86871619387416) (lf 1335435) (lf 1335435)) (node (lf 15637880999) (lf 828747553519894548) (lf 15637880999) (lf 15637880999)) (node (lf 122059348295822) (lf 6789140491931134230550) (lf 122059348295822) (lf 122059348295822)) (lf 3178761)) (node (node (lf 1138699) (lf 6715398556030482104350) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 1071946881670430756) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 135255903092846) (lf 6241820749) (lf 6241820749)) (lf 3178833)) (node (node (lf 29139004497941) (lf 900818887158333492) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548467) (lf 138005084799044) (lf 1548467) (lf 1548467)) (node (lf 7986815079) (lf 1062958370958999622) (lf 7986815079) (lf 7986815079)) (lf 13087473688)) (node (node (lf 828746454143238280) (lf 85221278515208) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 1098953083654275080) (lf 1663171) (lf 1663171)) (lf 132507192107241) (lf 117660831105108))) (node (node (node (lf 11074084997) (lf 8265042148516679974936) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 85222218039318) (lf 15772016811) (lf 15772016811)) (node (lf 5704818709) (lf 134151425392676) (lf 5704818709) (lf 5704818709)) (lf 3473693)) (node (node (lf 112709673787525) (lf 10603888670) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424759956) (lf 1044926383417786406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101321375) (lf 1107975676205858852) (lf 15101321375) (lf 15101321375)) (lf 3244399)) (node (node (lf 810731505810817156) (lf 109963377180726) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362575917) (lf 140754334302278) (lf 4362575917) (lf 4362575917)) (lf 16577781927) (lf 13087506460)) (node (node (lf 10478164998020038606860) (lf 698136016963354636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8486466154191170060422) (lf 76971183046668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852433461) (lf 810731505474502680))) (node (node (node (lf 9597689991) (lf 7527046286976412385308) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 11141341222) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 712777) (lf 16375513136) (lf 712777) (lf 712777)) (lf 3326247)) (node (node (lf 9961448981879698046982) (lf 900814489111822380) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361651925158) (lf 10402529328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 140750776483888) (lf 1876163) (lf 1876163)) (lf 89620399390744)) (node (node (lf 100615985504407) (lf 8855355999663247949896) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362592311) (lf 1130538761970434152) (lf 4362592311) (lf 4362592311)) (lf 7584194605) (lf 11544059948)) (node (node (lf 1351843) (lf 1130534357749841932) (lf 1351843) (lf 1351843)) (node (lf 4899512329) (lf 738668407435853838) (lf 4899512329) (lf 4899512329)) (lf 7986913385) (lf 900814493138354220))) (node (node (node (lf 1188989885655097348) (lf 900805693018800156) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1071961176664227982) (lf 16375832692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810587) (lf 127556637229126) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 11745353871) (lf 8264952088618760306734) (lf 11745353871) (lf 11745353871)) (node (lf 12416639157) (lf 1071957876786708536) (lf 12416639157) (lf 12416639157)) (node (lf 7047258149) (lf 1107986671322398776) (lf 7047258149) (lf 7047258149)) (lf 131952335257712)) (node (node (lf 7896026205551489900678) (lf 131955086458956) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1441187619047702584) (lf 101164197019656) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1957999) (lf 13087719478)) (node (node (lf 8412526040113556504708) (lf 85221681266702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772246155) (lf 135249863294996) (lf 15772246155) (lf 15772246155)) (lf 141303419248833) (lf 12886081600))))) (node (node (node (node (node (lf 155659) (lf 13422952520) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 1130534357884059662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551661581) (lf 8781713109969049321492) (lf 59928551661581) (lf 59928551661581)) (lf 141303352131776)) (node (node (lf 13490004103) (lf 8855355975473992138780) (lf 13490004103) (lf 13490004103)) (node (lf 1369155862660497452) (lf 90170355744804) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1728715) (lf 15570108496) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 79724123619464) (lf 109962840309806) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 108862053597252) (lf 12953526453) (lf 12953526453)) (node (lf 7852564517) (lf 9076897063737167347768) (lf 7852564517) (lf 7852564517)) (lf 734172511369134104)) (node (node (lf 31337759301641) (lf 16107044948) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197728441) (lf 134149546344456) (lf 141300197728441) (lf 141300197728441)) (lf 1080995317913796782) (lf 918844288233209928))) (node (node (node (lf 1409359877) (lf 95667712540696) (lf 1409359877) (lf 1409359877)) (node (lf 15637880969) (lf 1044920335634071572) (lf 15637880969) (lf 15637880969)) (node (lf 53331750395977) (lf 7305658333195195957270) (lf 53331750395977) (lf 53331750395977)) (lf 3326217)) (node (node (lf 7453250302387237781643) (lf 819741999237611550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987297813) (lf 1130538757407031332) (lf 64324987297813) (lf 64324987297813)) (node (lf 761885) (lf 6789149506826970382372) (lf 761885) (lf 761885)) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 8265060178308352278580) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564843) (lf 108862053679174) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 1099008059235991632) (lf 7986798663) (lf 7986798663)) (lf 900809546141335580)) (node (node (lf 101165338624136) (lf 1044920334828765192) (lf 101165338624136) (lf 101165338624136)) (node (lf 97926681115941660810297348) (lf 8781713103371979554824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140753663541484) (lf 688195))) (node (node (node (lf 1105927) (lf 1008889885857841176) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 137998776270870) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839052823) (lf 11140726822) (lf 5839052823) (lf 5839052823)) (lf 3440927)) (node (node (lf 112710479093893) (lf 8264925065921484406828) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 1098969578946330662) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348688) (lf 1098968476817063972) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3449251)) (node (node (lf 47830836387863) (lf 131953610063926) (lf 47830836387863) (lf 47830836387863)) (node (lf 499765) (lf 130852286480464) (lf 499765) (lf 499765)) (lf 16175145191) (lf 89620801552414)) (node (node (lf 1302559) (lf 1130493675819008012) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 82472901722126) (lf 40136939708425) (lf 40136939708425)) (lf 134706416615604) (lf 774704907478728732))) (node (node (node (lf 11208351879) (lf 7527082315773431414812) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 16845832248) (lf 61026184060967) (lf 61026184060967)) (node (lf 696393) (lf 134152767569976) (lf 696393) (lf 696393)) (lf 3178801)) (node (node (lf 9731956875) (lf 8265060173910305767468) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558581) (lf 138004682096688) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 1108016358136594480) (lf 1892515) (lf 1892515)) (lf 107214061830190)) (node (node (lf 100615985488019) (lf 117661166649416) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 1108016360619688046) (lf 4228243487) (lf 4228243487)) (lf 132507057873069) (lf 918841538044854318)) (node (node (lf 10773132750418740527108) (lf 1130485979371716622) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047028745) (lf 9002749776382260445198) (lf 7047028745) (lf 7047028745)) (lf 958569) (lf 900815592649981998)))) (node (node (node (node (lf 1204357) (lf 1179732) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 1130538755930636302) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097464460) (lf 91269531746326) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3219847)) (node (node (lf 10268778629) (lf 10469670940) (lf 10268778629) (lf 10268778629)) (node (lf 92487031301390908245950482) (lf 137999715696676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1663131) (lf 16509747280) (lf 1663131) (lf 1663131)) (lf 3293509)) (node (node (lf 1543675923) (lf 11677630510) (lf 1543675923) (lf 1543675923)) (node (lf 864792845495992472) (lf 127553751547972) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15638241445) (lf 1098987168514752580) (lf 15638241445) (lf 15638241445)) (lf 900827138058944536)) (node (node (lf 1677893641) (lf 698134917183275016) (lf 1677893641) (lf 1677893641)) (node (lf 140750441922744) (lf 74772159791112) (lf 140750441922744) (lf 140750441922744)) (lf 62129856913489) (lf 13422362691))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (node (lf 127555698213000) (lf 10403102742) (lf 127555698213000) (lf 127555698213000)) (node (lf 1513271052884082760) (lf 101166076067876) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 3244303)) (node (node (lf 9887797121270128132100) (lf 7896071241543333707806) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 1130504672680280102) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160135041180) (lf 9076545771971115532324) (lf 123160135041180) (lf 123160135041180)) (lf 3514795)) (node (node (lf 86321931657349) (lf 12080283700) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 1062958374113345606) (lf 1466523) (lf 1466523)) (node (lf 16577798375) (lf 9076897090125446414440) (lf 16577798375) (lf 16577798375)) (lf 89620667334684)) (node (node (lf 1286299) (lf 1130534357481406472) (lf 1286299) (lf 1286299)) (node (lf 98531217821732469624815622) (lf 9395798028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577896691) (lf 15033172035))) (node (node (node (lf 4764803079) (lf 8855446045267516456984) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 1130534358420930582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 999917328870719638) (lf 17181229094) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173)) (node (node (lf 7527046280383705464964) (lf 810742496564248620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 140748629696550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17181712604) (lf 9076689887159191650340) (lf 17181712604) (lf 17181712604)) (lf 3391869)) (node (node (lf 84023517546408279848181778) (lf 8265060184905422045248) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953559221) (lf 138005219033168) (lf 12953559221) (lf 12953559221)) (lf 16175145161) (lf 878297596391964716)) (node (node (lf 855771350710796430) (lf 85221546950668) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047028807) (lf 9529851918) (lf 7047028807) (lf 7047028807)) (lf 135805995245751) (lf 10470162460))) (node (node (node (lf 13356032135) (lf 8264961085922410414108) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 16845946950) (lf 61026049777679) (lf 61026049777679)) (node (lf 794649) (lf 15570108484) (lf 794649) (lf 794649)) (lf 3162419)) (node (node (lf 96217938927759) (lf 1080958476085788716) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543159) (lf 101165472186424) (lf 4362543159) (lf 4362543159)) (node (lf 1990851) (lf 891813885987291192) (lf 1990851) (lf 1990851)) (lf 112159850332195)) (node (node (lf 118208171532423) (lf 1080976068271833164) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 140754334695542) (lf 12819292335) (lf 12819292335)) (lf 130307497500845) (lf 900818892459933748)) (node (node (lf 12148121765) (lf 85221681004558) (lf 12148121765) (lf 12148121765)) (node (lf 127556839325832) (lf 90169885884436) (lf 127556839325832) (lf 127556839325832)) (lf 2056435) (lf 98965710864436)))) (node (node (node (node (lf 1335431) (lf 8264843990133075312664) (lf 1335431) (lf 1335431)) (node (lf 11208532105) (lf 1130493676355878932) (lf 11208532105) (lf 11208532105)) (node (lf 14966907023) (lf 135249997512726) (lf 14966907023) (lf 14966907023)) (lf 3350935)) (node (node (lf 13490069641) (lf 131951865233436) (lf 13490069641) (lf 13490069641)) (node (lf 12282388627) (lf 1130531060825522212) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 134156257230956) (lf 6510321741) (lf 6510321741)) (lf 3227975)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 130852286480452) (lf 516139) (lf 516139)) (node (lf 1099008067021611172) (lf 134148203872324) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 1080953530968047640)) (node (node (lf 101715094462613) (lf 85221278351368) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 74772159954952) (lf 614467) (lf 614467)) (lf 62129722695729) (lf 13691543628))) (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 85222217875478) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 127554355527716) (lf 14430134419) (lf 14430134419)) (lf 3375389)) (node (node (lf 112710479093899) (lf 109961766567966) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 1130512369261789222) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376054815) (lf 1062939679261065252) (lf 6376054815) (lf 6376054815)) (lf 3309929)) (node (node (lf 6641530511650192507012) (lf 131953475846196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056347) (lf 1107994370387132486) (lf 2056347) (lf 2056347)) (lf 16040911047) (lf 1080971123422527516)) (node (node (lf 1286173) (lf 1130538755527983112) (lf 1286173) (lf 1286173)) (node (lf 118210990497927) (lf 135249326424076) (lf 118210990497927) (lf 118210990497927)) (lf 958549) (lf 702645114417414168))) (node (node (node (lf 2617434119) (lf 6420241642551826022428) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 140747891458070) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 712789) (lf 15570108464) (lf 712789) (lf 712789)) (lf 3162407)) (node (node (lf 1171471) (lf 7527091331768779194412) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 16844881968) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 140749836845104) (lf 1892581) (lf 1892581)) (lf 3506557)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 1071984265065775208) (lf 12685058205) (lf 12685058205)) (lf 9224444023324234301610) (lf 918828892922937388)) (node (node (lf 303139) (lf 1044920335097200652) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 135249460641806) (lf 57729796874309) (lf 57729796874309)) (lf 1112522164304265398) (lf 10604380190))) (node (node (node (lf 1188989884648439812) (lf 8265006121918684200988) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 15838961772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810643) (lf 16509747268) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 11745222795) (lf 8855446056262632734764) (lf 11745222795) (lf 11745222795)) (node (lf 3825639449) (lf 101165472284728) (lf 3825639449) (lf 3825639449)) (node (lf 7315726437) (lf 9076689898154307928120) (lf 7315726437) (lf 7315726437)) (lf 13087408212)) (node (node (lf 7895918115861830975622) (lf 117661435084876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581121) (lf 6124994647185017716744) (lf 1581121) (lf 1581121)) (lf 1080994218401956012) (lf 900827140072210486)) (node (node (lf 15369412773) (lf 85221681168398) (lf 15369412773) (lf 15369412773)) (node (lf 13758980235) (lf 129752305074196) (lf 13758980235) (lf 13758980235)) (lf 208914994659388) (lf 100065222492214)))) (node (node (node (node (lf 1335443) (lf 7527046284777389129752) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 85222083821588) (lf 15637733513) (lf 15637733513)) (node (lf 130855441318030) (lf 738672806824542230) (lf 130855441318030) (lf 130855441318030)) (lf 3211529)) (node (node (lf 1006739467) (lf 783713202218582046) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 1130534359360454692) (lf 29140480991253) (lf 29140480991253)) (node (lf 761941) (lf 135256305746036) (lf 761941) (lf 761941)) (lf 3244369)) (node (node (lf 46731190542357) (lf 8855337974269622157364) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548459) (lf 135250333057092) (lf 1548459) (lf 1548459)) (node (lf 7047274567) (lf 1098987168514834502) (lf 7047274567) (lf 7047274567)) (lf 774708756574732316)) (node (node (lf 84122707067016) (lf 137997836648456) (lf 84122707067016) (lf 84122707067016)) (node (lf 46734412161093) (lf 8707754990291166740488) (lf 46734412161093) (lf 46734412161093)) (lf 141303419363565) (lf 123158389325908))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 137998776172566) (lf 15771984011) (lf 15771984011)) (node (lf 7852433429) (lf 135250937036836) (lf 7852433429) (lf 7852433429)) (lf 3490077)) (node (node (lf 95118293082253) (lf 117658348077086) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002839869819446395028) (lf 1130531060959739942) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827031) (lf 140748494602276) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 810733704834072708) (lf 112162400469046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575901) (lf 127553751547984) (lf 4362575901) (lf 4362575901)) (lf 15503777959) (lf 774708756708950046)) (node (node (lf 85837127663780156267462668) (lf 698139315498287116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 1098955282677366796) (lf 1646665) (lf 1646665)) (lf 16443654372) (lf 900803498022076440))) (node (node (node (lf 10134560903) (lf 8855211860285916020764) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 16845684774) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839069209) (lf 16509747248) (lf 5839069209) (lf 5839069209)) (lf 3375405)) (node (node (lf 1215997189164187654) (lf 8855337969871575646252) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653869361651925142) (lf 16844980272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 129749620490288) (lf 1876131) (lf 1876131)) (lf 83572547936280)) (node (node (lf 118208171548823) (lf 112163608428616) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362592303) (lf 1071986464089030764) (lf 4362592303) (lf 4362592303)) (lf 62129722466349) (lf 810743601377476654)) (node (node (lf 1368227) (lf 1098963530625744908) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 6789140487533087719438) (lf 57729259970569) (lf 57729259970569)) (lf 974965) (lf 918828891647868972))) (node (node (node (lf 84122371432583) (lf 109961632350236) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416622125) (lf 16846323828) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827027) (lf 129755660517446) (lf 1827027) (lf 1827027)) (lf 3375425)) (node (node (lf 6420178585566483398790) (lf 7896026214343152943150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107974297) (lf 1130534360702631992) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852630117) (lf 9003056044246666379320) (lf 7852630117) (lf 7852630117)) (lf 131954482741360)) (node (node (lf 7896026205551422750854) (lf 1008923970718318676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 9127362568) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13503521126143666995246) (lf 12886237248)) (node (node (lf 1368103) (lf 137998239399950) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 17181081620) (lf 1679437) (lf 1679437)) (lf 17248944352) (lf 918844284810657864))))))
set_option maxRecDepth 524288 in
private def p20020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc08a45b38bde16ca0e0c1af038107f60ee81fc8aaf17c42ab43bd87360ef20e8c1b103a1073e0d881ce9a970d346a544238a76108a6c7c06f1b1d38e602a805b17b50ab60aa802084bf0ab419c425b84b60c7c12f4e3788f210826f1c0351bc538d607981089c6711d4718c4790839355e1b78d568cbb19f432e4e2f87ea103a716c5350ba136ce0ec82670b2236ca715c3f50835378e1c984fb1bc50de66ae83789c470e5471143a787260e9a103c1d9040d383e0ec85211c1d37d60ec8e0704de37d2714c5111b19389e28f83ac89a7134c2a24e25804e063c03c40f781ee0082711c447075d37ae0ec8dea9c4314846fb465789f6146c2c88544863b1b2432b831c9c3f15542b846b98c4e1ae42a24e1d8d72189a70dc5970a893846087818502a11b066dc8072882f105c2484423873601b422583bc800f001c06f441f883e1204211462d8d9218b235ec6c50d79199e33382868d7f076470846778afe197433e86c08c6b1b6c33b83188c4718d435f86229bef07646fb4e198b5e174270bc50b0aaa16742ba4e15858e37e2709c5d7058a149e02d85271bf1111602d84448a4f149c32e469781be18bc34b4e11840a0a24333c6670cad18ce36486329c1f0b1c1034445888a37c403e4e0d87ea108203ec1d900f9158e2a985629c170acc09d4e0989ca139c0104ddf872a0b346ef8df91be337c434c4e078a460eb2702c4d11b5d37260ec804d00fb14a46e4407b80f6000403e4a07872600ac1d34197832e281a701c0a9021938062958dae9bff379c2b84dfd81e6042a365c6390c891a2e365868a9bf700ac6f24df983b214ac1034dbb83b2061c1638dbb00f537de13282049beb1a646f882048a4f19f434d8dc4888b0e542938445075d37ce6c586949be31a9c32d4def8a6a35b46f6c4e90b0d37ae13382049bd315cc6f3c4e90b7d37961c9850508760e9a6f1c43d074d3786166831c9bbf149c22483ae8c4b1a9c31242e38a76018c1de42e185c20c941714ddd80720404067403383ae00ca18ec1d906392ffe32c862f8d8a18ba007c00f001605d25fac1d9040a36e403c431d8a42015c10342c38d7e18d215fc2c3063a0afa5bdc4bf076611320bec4bb099505e60c9818f17e900560be801502f11b0e6508c41054e2ffa2e4cb73170e0a9c5bd45c387ea10722bdc5c909b6170a2bbc57b09b215da331c6c30cc503d607a80209bb70dbc16d4dd989e20082691c4d709b2161a35cc67d0d71182e30586b299f733ec69185eb19f133ee2f685e719f504f6089813c8bb3028407f40cf8142033a2eac5d509c61762109c1df0a7a084a6ebc4a901a1133e23a8479083513362678475099919d6363867483ab0dcc0ea4dd58ba6174416c844e838b06bc0e24dd386d6161a6e8c4bd0991373e0da81af019937360f08237004136be0278dae9b9734ec18681369b930b241034dc786d60e22349c0ed0215182e30586930759371629583ad872a0eb2683c5e70bda341a6e1c485083937061ca805b075d36fe190833304ad36f60ef853909e536ee1038db99a8a18726dbc5b90b6e1fba6dac0770c9f193c365c6cb0c3d19ae362866a9b6715141028db19a8a1aca350c6a70d41199e36486669b5f0e541d68dad80ee1a4c364861c9b5708d413a4da980ba10722d8c4f30bde16c424841ed83ae360c0f64da786be0dea6d2c33f06f90e961c983a49b471b243494da188fa123c20541e983ae07a26cec05d00c610726a4c52d0aa103562cf85110ae217fc25480d48d5f0e4c27d83d7074918ae31586508d5b14442df40d58bfe034625d84c880670a8c27e803303d50036068800d01a91a0e1b88d488c1f0d7c6ce4391869615842fc41d3898e0dfc35686af0d0505060d881d2827704ec0078140871f0e4418d838e8c1b0024307860c9b3f13f40f442d78a7616bc16b85d69b3b0d041bf4a07822605ea502ca07140a1242347c6a70d1d366e365864e8cab16bc2eb430f853a0c3a15bc11300860adc09e46178c2e1952053c1b5014d36661fa840a8c9707c4010461b8c96131c30d86b09b2f077c1094d95822605d26c9c0fd04f536266c484c69b230c346b441d5898606c407e81d49b0f06bc6c34d8f83be14fc109462b8d8a18aa6c2c1af1b0918c635f86308d771b1435d4d8d8b5e16fa6c5c6cb0d15198636886609b131b3c3554d87895a36161a981c49b071a3c3538652870712b41c1463b8ce21b1c31d4d8182be06926bfc2351ab535f634586cb0d6935ee2dc83470bed35e62aa85729aef08d413b4d758a5e15426b9c5e70bd6318a6b8cc670bda324a6b7c3810dad358e05485591ac535b629a85d29ab30d246ac4d6b8d9e35826b4c351071135861a28d609acf0c2431f4d6583c2078c19c4d63846a09726b0c4a70b7217da6afcd5106f9357634086398da218e26adc1ef06aa095a6acc4a70aba17e26abc2911aab08d41aa83389aa706ac25381ba9aa31b3c3404d4f86ae04c40e14d4d860a06926a5c4a70bed35260d8815d03a5351e3268d458d92195a342c61b0d09199636186649a87044c0104d4183620752367c6d10d9d34fe33f86438db6190a69ec0a904b934ee183863f869e0e2230cc35504b10e0e0d780c906b207121c0c6190c7d070e0d781c286230e0c18883809a7306ac24d833f037534de0d684b506c2072a69ac099034d) (ReplayFast.packedGroup 6 0x37aa310c66f0c41308e1528c22985f14342a84c2b87fe309628483a49847141c0f54c218a4600946d74c1f8a4a01341378c1d80ee306e6dc82049833166c1e585448c53182431480ae981b19bc2174c01874a35f42a24bff805e09140f44be9806a0a8c0f54be780ae0b1c1034be588ea11425f1c15902292f866cd86b50a8911fe23f84c897bf00dc2848bdd05461a4430b81ea97bb10f41d34bdb9bc60eba5e5c52d1cbd1f4628481e91b060e9a3dfc8030f7e051c3e84bc9897e383249dc4bf089922d60988357095a070a452c03709fa151435a8d8b1b360e940f483ff04823772209c521127510362068479082520ee295805b04ce39020e3c035038d14e613985391b2d1a9e71d857e8d2f0164711423d86060e2202ac0551c0e09a434b4197847a13ca0a4c1150041035606a821b02920eac61785eb0bca065a32ac485091e1072269c4e10ae105262698c3302920fa461b44d381aa150410d8e5a863b197472742d788021aba0cbc197083d071e21e83a2832f30fc2698c3c81c3015c70740d582920efc06a83e90a92089c0708ca70bd6179465681c7195d03860708bdf17c617ac2f28be717d216bc70940e181c2390c66185eb0bca33340e388a481c332d465884450bd62f2445240d5986e052406a80e117b62f7402b83bf17c217842f384fb17d22f9c36384d317c9038661a8149045603541df8051032e0b5c6528cab0b36038216bc149077e30d429082d71c42166c32d8d450cf21acc6e28bca85af0efc65a86870a4e20ec45241c789a6107a0cbc3bf032e17842f38caf195a14ec70c41978a4217842f388b5032e38846a286b31c9e15146648cc709ea14ec32a85af05fa17020cbc521196632f465d8e4f0a76195435982c5063903561158149077e30d416b80d517b62f745f185210b3638e45f0860b1c9d035661a814904560b5c1df8c2101aa3294655859b00aa038628f83ad1b461acc7278ca881ab30d41df809900a614840438bff058a065c00a81c701c232d46008dc50d4e1a546d18cb91966362c35984fb006a393c1d38595088232fc65b80d519752ffe29083bf040e149c6a28ccb0d662f2e7278cc49793014c65a8cbb0d4e134c65c48a580a6333c6fa8cbc85af021c1df8bcb114a2f242f085e717d20b5c5f34bcb983217842f38caf05ae32b249dce210b3636c2452c52100a617842f388a509f622d42a286b50d66362c6a2867b1c42081c6008e55183522d62c7859b197232f42698cba914b307c66482d7198d20ee16285d48cbb1acc171cda31b89082625484088293052410f8cc105c62ffc0a4820900c235c410d8c330cba062c617465d888e20ea2bfc0311c7d134e2d78e2c8413086c60e4149979630ac26982e319822ffc6068dc50d36197429580550afe392c0a482c50411206e28283a68aff20ec2bf814d041308241328c2c89a7134c72c8c328293052445a8145127505260a4814711491af61038df1075d134e5e584d317fe39122bfce4b1035134e61a8cc117fe018c72683bd0a32134c6158051185a30dc61d8c3109f61b1a269cc2318323094029826f0b1e081432c8d450d7a1acc269857e8c23184406f4e1584ca385272ec3530385307660e85ed18450b8e1718bff1982024c72e4c219832014c6108df51835398e1b881ce9cc30b1c2934e4985260452171c06317ea0b8c7244bff97fe30d272fc5a10aa118be0ef80208c2318bc3084df39be60eba240c48109912ffe6ea806317ea2ffa72ec8031866111c6064e5b986e17b46174e5980c62fd272bca9115261242725c4c303a138ee6be8e4e9b6336c47274cc180be392c5fa8e3b186a087c1138ca717be32c466180531bea0f046604e55858a065a729c45b08de20ea710c0531c41394629082049c9f13ec2a24e4d8a6e0ef2725ce3b1c9630d46b98c2f04363912725c4231c9330dc2f08c3e97ff0f8461b40e180a609941028bff01c1391e6f88df89c7f100c3574e3b80be38ec71f821f17ea39165e58c33185630b4721c0551be939066f18dc49c7f17b461b4e3d88fe121c20e4e3b85ca017c61a8e3b17ea375271dc22b1ae235ca71bc0b1004138c62fe838e9c3712f46a04e1581be2ffc1024df59b8a14ac1328de38d3619741024ddf81a212ec71b4dd587aa0f246624ccb996a166c6654db38976170a0bbc17702f60dc42618d409b3f142c2a84d7387c20f246654d718a7e0ef25fac53107791b6e06884bb1c611b4629e8dd48d9301345fa46c78a4236ca362c4f71c351a9e2918df481ab155406a46a59ae635c234fc0491c411a660268df68d0f016c6ef467d80b638520ebc1d71b3d06ee0d581ba839306b40e441cd835a07320f3c1d703cd07ae0eb81ea837b06ac0de41bf835606fa0dcc1ab03710e861c983a087470e4c1d143a987260ea20e5c1ad039508260ec82088403076410043af872a0eba102c1d90409080e0ec820287630e541d8467b87b6378a320c6870c81185633e86148c4f19f431346798d4e1a62338c6c70ce1184e368861288e71b6c23946738db619ca337c6c50d3d0a3e364828e8c131b2430444738d4a11ca18cc67b0631184e33c8318851f19bc14740098c260022308c6110011182630480088c2b18540044de98a2237a2703c0551c0d37462558dd09bf3016c6fc42e387360b8a6e2c05b1b8935a61b58d68822b)) (q (ReplayFast.packedGroup 6 0x5d2391ce1d00ed18be0268c3289ef0f9458541e586420ccc12e848f03660ca423e81b50f2a2b940ee81e5132e0084208839b0c5e1c8c1248ea313b6273c4e889c909ee09dc2c6826713ae1da4112854f131e0f1c3b14723873611f42478411066606bc19489d916be2c4c597875904ee2b041338767015a1c8a3acc5230062085c10c89ab16a60f1c02780770b223874727462f94ee0c84199825d08fa123c0da81b315ca10443ac81dd0042265c0f2879506523a8c13b862f16852b96190833304ba2b9475a8a990eb23a944ec8ead162518be3a78759091e06cc24281b5080a2d1c20d8267073618bc55c4b439d4a276254cca991d42276254cc24504922a62502ca0504d209945624a05891e121423e848b13da099c5024ae586420ccc12e848f08fa2b945a189ca8f2b0c84199825d091e11f43ca8ae51396265c5a1c40f150e092c3ac840515b9265e4e58ae5091e06cc23e81b503ba00842088ad50736101c280803115b21bcc5a18787074a025c34889970c4e3aaa5a1c3c5078e2b8411289968f2b0c84199825d091e06cc194847d036a3a9c5a1879504ea3af40ee802108220e6c76089c9137a273c4e880531bea0f141e389d7044a263a760c2491d821d3a75ec32906420ccc12e8ea70f2a09d45a1848f08fa3af4124874f08223b063ac84071d7f2ac413289f69d7b27244de89c504ca091c3a74ebb873610723cacb4306420ccc12e848f08fa103c3ca82491d751e564e985990f2a27141238ebb9d4a1d623cac41913a2274c0d981b50362077401089cf1d4a0f043ca87870b0a153c07f809707dd3ae604b854f07dd3ade6dc80769d5f0d841be4759836606d43ab875900412d0e0d981b5168600847578b129d6b123c23e840e9d5f0c84199825d03ba2a644ec8245091e11f42088ead0ead2d0e190833304ba3a9c4ec848f08fa10445898b431d5e2a625a1cac107362cbc2958b1300622d0c5a9822513560f1c6d74b4395820e6c597805b0a562c4c1e284fb168619e41d64b438a561adc60c8b429d63362c35e4ea7891e06cc23e81b503be00841cd84111d4e27645898b2f00623ac454c8217043226ac5a983df1d67147c6d74eb196263abe12287591d5b100c5a14eab809e01da753c47d091e10447538ea29d532f840eb4ea788fa123c20882470eb23a9675289cf0802274a751c39b1d4609243ac8ea5880e10145854ea3836606bc4e789d1138a140410a8217043227344c789d700560f7c02785970a3e151435b862500f206040c68139137d13de4ed89d909ee0c84199825d139606cc19481b5139209dc133874f048e27140ee8021139e0e6c4e8805b078a1b1a3a7c1b3036a1d3c3a680209d43091c4e2480d815a06f22b4c465101915962b2856909e53a7e24c8d5f0bf13a760f081df04e93a6e0b4816f004109ee11d827a9d330e742044e9786e213040b881409d2b13040af81d09d2713040af81409d23082c13c4e8f8102042a746cdb9040d3a2e049810c84fb0c14106822884f309f419382789bdb0d5c6f64e8981e6161413d4e878956353a742c5fd0999045621b811487770eec2e14e839cfa241a73dc2810466157c056824e87f70fec0534ded826207026f1c1171bc5359e1b58d66893b0d2424e85bd0c821b6473d44e389c637b2740c4a30bf1365625580d080d70b4c0358d949cff12ac0be4d878182361a73ec2330502093a73dc561094617ea1c8c4a3072139e61fa84089cef161407984209ceb024c18581a69cb30fec72c4e73841e376a2b3c56b0ace13ca738c089021908f61b4823c9cdf03cc13a4e6d8db23322709c5b91c2539ae18083889cd30a3417586749ccf07bc14982b89ccb01b40d24e5f8952132272dc0bb1cb539760f782b89cb702cc0104e5981ce029a72ac1ef0451393630084cc9c8b0a3471fc5bd0ce938ee1bd8e399aa217e2709c28d0ceb0d1c70946478cea191a70cc3591c31388e2c282769c3312ac660487d88ca21f2709c2a90ce21b4c2fb4e0f869a129c2ac85f89bd707bc15d4de38b6a0af248ec0bf03810b3e2db85b91239098e13182ce9073352c2db88389afb12ac6be4db1893e35ea6c2c2b30af535f62fe817c8d0712f43414cc586e633126a1c11d0375333e1968258999b0e2419382589997127c2db85f6999316dc6a54cc786d60e32150c4ab1cb909461508250893b0d0c24e80ad024a06fa662c0ef1c35330e186838e998302fc0e24cbf84ae08e42b8463f8a221704274857085f70da417d863e984f082c13a4b8b895636125bcc4ab03892dde6138b7900b601645bb4b79984e2e2c02b8b78984f012c026804f184d32f62848bfe99730fa472c4cb7809201ca327c18d17d2193c03d4cb580ca350a659c52b040932c66da8bfe8a731344102436380ce14e218cc521009a3944103828d06c609c433283189037148427e859b0a891af6220881a8cbf110c16286bc84db052c306426b89fa00a429080490c3e18746cd8d4503ae07ac34f8e51040e0a341a1826b04da18d432f824e97bb009c1ee8bdc83cf0a8c0f345078a0e0a9c039864f03d532be085800c995b13f45ff4cab86d2359a654c51f07a600a435cc4fd0d71329e27e851b0b222f845ff4ca5804a30ee02480768d731ae403b4c378a122f72067c509074a07a41ff8241019d105e1228286882b105420b4c338a4a) (q (ReplayFast.packedGroup 6 0x1f661228a948f0f011410f811a8e43274c1228c34863b28b44e7411b808a29841998321065226e412b8787023609dc18e8ae513850c763ec874e8237046c5308a7113720c7451387208f0f046c18e89b914e229844d38a270f0e29824d3c7210f0f29741338a788e43123c242847d091610644e88e57165632b4329868f0afe2c1a08dc321066626e412b8a7114c207943c38721140a046c3b287dd195a194c347857f1d7d1f76500826515791d96541826513d51c863c38329066609d419089b904ae06bc3ee874d0e4202b46d087648fbb29c4530878706520ccc13a831d064226e412b804503ca123c0d9847d036a102c3ee89a700422c0c3ec8245151a0f5c54a47d981161f62581c48f090a1ffa3eec78706660c7419089b904ae011424781b3035e11f40da840b134e1f7401047ff9c2e10823c3c333064226e412b8a7114c20794247848508fa27244de84210816273c3c38e170826275a3c3c48f08fa102c4e78e1707ae275a18ec78707560c8419989b904ae29c40228a6103ca123c23e831d00d6289c20587ff07960f0458747ff835e2c0c3eec09101161f2e3ff87cb015a1f72581c1b3036a00845818a59048a025c3714b038eaa2b961228a58944f079419083331372095c08d431d939236844e7852b078220ec4ed8e1713ae166c18e478786420ccc4dc825714e229840f2848f08fa1374275840b0aea16243c389cf13920f04295883b13b6385c18e89d68f0f289c2758321066626e412b81e509ba123c23e840b0aea29c402283291c461e1a516c24515191e1e27584dd0aea0eac2478485036a06c407f841b0b3e2c8c20183c10f0d289e24783ab1b8526e653881b50366123c23e840b03ba011401e8021134e270c0da81b303ba00f40108a6908060f043798787812e1e1a4d3c39b14d91e0e1998329036a06c407f841904ed18ae1d5806a80eb3804558404583ca2984022862b00ea142c247847d081601ac2aa859d0ae1192e07981068c1b0c2c11443a38a1616746a4439580ee187c6c58e050749046e6d08e1680eb123c0d981af08fa06d44eb89a7167e2cac01283cd072a013c4dc8075048a2a540ee840b07de2c3c43d87830f0e02ac0108043144e046c30f80768237362c306811b074501d64eb89a7167e2cac4dc804f079a009424781b3035e11f40da864b152a077420583ef161e21ec46d87870042010c0fc8a271236047409280750d160e8a325c04f079a009432549b988062c3a325ce05196118ae0228a730c9608740f2850b0c9614fc31583bf165e18ac4dc8b2307b22d424f1c3dd07c62c2a315c1b503660e6c32581df004229840f28ae51696168c4f18b03032601ec30f862b1b162d445918aa90806010c0e38a2c9697123c23e840b0c960794199832116952b96247847d08160794325833306422b945a5c2191687095c2bb4a1d83262872597c5a30aa12b962d189b8933b01dc6dc8c328c9726741cd864a93bf0a742bd464b891e0ccc242832908fa06d40d8840b0c9609dc4ef8420882f2c2c5468593082d2a6655c83d915611b0602686c11865192e0f2850b066606cc19081b50aaa16742ba825703ba192a4cec04514c2275c4d38b3f157a2c3c54c8b57009a009420183d900ee187c30e8d8b1a8a0e94268869913392a6602680251866196c312807707b22c3a02ac9c9158a2ad402a89ec94cb009401589ce94a3123c24284248c57187c6cd8cbd164502be31580ae9347351c619499d88322802022c04509ef13dc4d183d71339277e08680fe89ef0f7c27b49b5960e19bc54649b18c4e01ea274c4e90af11b463918e4e8cdf013c654456980ee013c536406b891e121420d4055813e0152022c04503ca179c2f08b1b1c522c7a022c1e50bce178402289b11c5226d2022c1e514c217842f385ed0056277c02286891b16368c35a865700d6393c2cd854314a215a40278a5708c201e22b4c5691669150e026807680d729840f285ed13be01146c586b50cae1a3433785e10bce150428f854300d515a6242848b166e2ad42d786d080d707945328ae500d6294420c81070ad210ca035c59f07e62db4211806a93bf17842f3861f0c4a362c35b865714ca277c2cf8b6d1c522daa4efc02b09f60e941ff8b43165e15fc4ef4a6596ce38a45b24a57809e0eba528c9d3168e329420c89fc80d72a6452b4045805619ec6f28a6500f601dc0c08045009a06bc5638e0b1431011603b804f00f606240c081b3036a077c10a806b144601145a5406b835e06c4035813b056629425a5c39b00412d0e0158dfb074a0ffc5a58b2f8a2238a470f8b66962715546de4ae5966e38a459a4ac1836606bc09c4a99831201ea518c4fb15a927660d981b509de37624d5c19300f1263e0d981b51c11138627085788ecf142c208c59d0aa107960f28a60881f100c3ef41e583ca29da039c04b030601ca0f2c321066609740f2840f1322263c534847d091e10441248766931f008c247832108fa0cbc4c7803d007610444e78a99138a26ac4eb8ea5011e089c40f89cd05720bdc46649ab83ae194c34782d713a5103e20789c2932f0f9420c8b2a881f123c23e840f049201c4190833304ba3a9408687de8f2b0f3458547698d1601da334cd9b0cd11d9e203808b0fbd0b4e169800e8ec72c5c1ec8b468eb306cc0d88181031a060c5458a3105a6) (ReplayFast.packedGroup 6 0x1ec72780490096060428e89e5141a0b64007458f824207aa18cca9d154a2a84135c5550b5e14446de41a98afe0abc01f8027035201dc03d804d031e28620d4c57f055e010401f8011004e15a405486250d6e26d4135804d035109ae31286b70c3e362c1cd8a7715562ac43048a190b36155429b86bd1c9e2b1c28e8511159616bc27941a989fa187c6cd81eb03ae0d0c31286b70c3a35140d4881b0d7239442c7823304d60c624daca8d150e2a0c27d859b0a421512157c0270ad20e6c0d981b503b20abc1ff89b5137e01dc30f861d1b1635144e186af151a2ac40ee869f004201a44fb49bf836606d4023804d0042077454149b5804e0abc2b4839b03b226d41ff861f0c4a362c35b89c30d5e206c55842af8ad20e6c0ec80270afe06bc0da80d304820abc0eb86530c4a26d603b8721809a2972157ca77036a06bc069825504820e6c0ec8a871506166c0268521054601dc54e861d0c4a351435b869f1c9e1a52013c569073615fc0388a77004600ac014802703b20aba34ac41913ed0abe5468a1f0a2609540fe82af045d15a62bf806b0e4215a4337c02b14d115a62b48eb3164d17161ff8a25161515a62e2866f0c3e15a2337ca77091e06bc242847d091606d46c58d9b14d21abc1ff80d3048209540eb8eb31cad171653b8555001601044da85c507fe02f434a8d8b144a2c1c5858a8d0b3619ba4dac0410016090405d86951b36075c52c4695936a1a547138a6c936b06d40d8804f009a012455a89fb04e603fa2e2c041007e06c42e2861f00ee01ec027804d009606045838a2315222ad452084fb0c9e0b4c57945c594ee366c2e28a1f136a2a342c484fd03d615d41538511163517166cd8d8b14ee13ec1d38eb314462a4435e81eb166a0a74090851100f617142ba86250b5e162435b8b370a3a393a390ca7715b2013c28f872100ee187c3128d8b1b361adc4df89c3146215142c4857693870ffc56e86af15a926fe53b824104aa075c543499d8482034a390c02b15a915fe022857f1386019c39089eb133a272455a8c211589267602289c300ce1c842bf89eb133a29942908045008e01dc30e8d451ca226fc1338daf15b126fe2908daf16612676022804715c2275c55e8b57004a2672390c0451386019c2bf8721137e2cac4eb8abd004a38024dfc57f13861c8402280470016274c32d862500ee01ec012802703022b044df49d38afe270c39089d30a3e29946d749d38afe270c4f7872113a629dc022806500ce2ad45208de1166e14d45008b3a93a70114033804704c203ac4e98b2b156a289c72849d3808a011c4e989d7157a00942958c1c93a70114023807113a6289c7288aab0b360fc44024a27808a011c32d862514ca01da4e9c9d31572009475b8e508e431c8459f83d3164d27be53280450afe270c0338a770b3e2cec51389ef1c022af2513c51f07a636ba512c4fb074928062aa859f0b0d27ae4f583d313df0f3459f49eb96560f9459349cb93d6381c54e49c38caa15fe022807100de15fc1164609957a2b1432b8ab08aff01142bf860900e213dc1f18b3e8c1301a4036806f008e270c4eb8a4914022af43ee86089387011c037806d00d2037424784851396108206ec9fd148a274c55c89c3004a027c13280dc9397005c53b85550a26006429b84f300d201b403780470b36272c4f689e5137a148401280770c3a18946a286b71bc2151450684f90b5e28224e5c06f138618746a28e2114b9270e65289c28aff011403489ef15c2272c56e83e5194a187c6c5857f15a9273e6c485f8938b2ae413289fc80ab01545554151899217fa003c00702a126e60b281a0932f040402247e9801600e402247d9891e12146ce47cb8d163892304c025194a027c06ec0dd0c3913561328187058e32dc6dc820083b306cc0da81df00de00820a5c509006e36d40f440dd83b218b46a282050402037426a814b0c111ae61f285210d711f1e13287e88e430f344cb46d189ee1b44585466995ba2d1c6198ab88ccf129c1a685f8882f34fc1be440f891e1214210431d8cd20a1a151c2670cce30ca0f2c0370a1226e465e411b83ca0f6c08d41e5960e0f3c587411b87862caa048c0531c290116022811b0122079410f8b3e83cb011408d81df01222c2c27d89d303ca105c2aa848f08fa102c530833303660c840da821b042e095c3908c3517fe366c35a82a300420e6c26e8b270aea0f1428f85891c9d0a8e61a8af706420cbc01d808b144a0ae415187da8123123c23e80450236077c2058a61066606cc19081af065e06d44e1821f0436085c12b87d90736008401d808b0122023c15c87cb081e0f5c18e8a1f0f8e1ee408e87da881f2c3c54a8245081d1f663ec8b0f152a2cac2018031048a14240f483c11373360c1d247d9891e121423e848b0b361f644dc857f0d4e1a4428f8617195a395a4dccb07151a147c65684fd17c11f661e583d7160d1e1e75d8020882f011408d8a61036606bc3c3821b042e26e420b89c513ae276c4e789cd006e13f41eb86570d6a366c0f58033053a26fc01d813e882f2984022811b0f0e085c4dc83210666095c247847d0816121420d821703be123c0d981af090a06d40d8839b0042022c04887cb084203fc1308417081e0f5c3ec49b993a62c2c5a38b3f186a0f6c6534417961e2a3458b84170cd232b24d3c39b0835)))) (q (q (ReplayFast.packedGroup 6 0x46c02380dd152a2c3c02ac50900a9079e3f48dcf14ee06d40d780cb0ade079a136c0c30ae108160a28a2e83cf008c2a841c7835e06d412a80ca83532c1c5588e4313ed03760d781b5019a0ffc06582410366037401081c709f601540d48c34838f2c2c0d4c59b0dfd03760d881df0caa1764130807109fa015403acb0700d62ac2038c48f090a11f42458e57150601ae02d81e680ab00dc0d44047950e2b5401b81c68067271456e4027806e14240f44025891e121402e8424804706bc0da80cb003315b4066401394ee009c00c83bf074601ac00c839b00260764530833303660ca40da802300d2106454c8763004209dc133876a804700641df8a77004e14c42858411081d006600c805514d9006600c8a6100260e6c0ec8047004a1c84534839b03b206d40d9802103ba008c01580770c3a3514619841900e1008e0118ab0804b0e6c00981d9004a013402489ec804b0ca41cd801303b20ccc13a8a61036a06cc023802103ba276400c802714ee00942ce803313ee2ac4546826500521d8403b83b30c3a35147168df70a522c7a019c1dd0736004c0ec8a61005601dc30f861d1b163514011803307fe30941d287650a7100ce009839b03b2009c53b81dd004600ac03b861d1a8a14c4530850b035e06d406982410aa2052c1d98765040a080429482c50bae2a92011c1af036a2a0c01980230295011e00c802714ee0e6c00981d914c206bc0da804700da01a403a8a05004a095411180d307fe09b401580770c3e18746c58d45074a0374268826b040a2b3a136ca3d15622c5c57785251b75037601583a509a214141028ac680eb14c4285859d076a1542012c071004a2c2c334802b1d6d01c60d781b5153a2c5c014814b00ee090430f80d31b1630aa012c1af036a164c012824101a60ffc0198c33181a1962019ca83156200a43b48c24804b0a8c541814b1561006653b8027091e12140228da1004a01a400c8dbf0ffd00965308055008a011c53b802713a2009403b861d1a8a19540338ab5186600cc59840198026298402a804500ea36840238019004e01c4199832903b201b40348275020e299403b861f044603744e489c1137a13544e640dd865e0ca416d81b101ba2ac451989ed0726100c04f86ef0fa609b43fa40dd854e037451e828913c90a9e57789f30513100c3e340dd86520cbc17282c709aa0b6c4fb84030fe901d60238019164e0764036806901b90156337862b00aa0eac53b80270a1612142aa859d0ae215cc1ff824104aa030c14485c3054e013c0a58074854f06d40d8827300ce03fa144c04f072a2a3202ac3ab14ee009c0228055006715542ce852d0065015602780770c3a368c6a28a61004e0a2402a8daf09a2148c4ed8cb10432272a02ac3ab00aa28146594289809e01dc30e8d45008a019c53c8c3314b900ce24784850066161a0e3ca77035e06d406680cb07fe090412a8a870a1206a61d28d8303d100ce07d841c80470ffc4ce401394c200cc0358027002614cc0198a77091e12140e382730839004e009803300160114020802314ee009c19981af06522ac45418ab5009e0f1c035852d038e09d407980770296187c1208d8b18560032009c04d0066008c53b8027035201ac29681c704c2004c0f38b370a5230720f3c52b1c81004e53b8033004e06a4035852d0022142c009855509e6002c022803f004616bc02680771c02187c5838a231d622cd20d4c1a9078e0f6459341a98f2a2c1a019c00b008a009c019804d0a62010401f80230022004c53b850b13c606a40f38a1500ee052c30f861d0482362c6a28c2518660ffc70b8a2883cf278c026802300ee187c30e8d8b1a8a30cc5ee804114ee13442848205153a09840e3c5550b3a161a0d4c9e3009a29dc50f8a8d031e389436085070c3a2c5c58d8d450aaa13cc2d78b1f0a521a6434a4033804e002c022804113c629740118033043a063c03d861f1b16366c0d48aef186e2a2a0d4c00b008a00fc0208321065e0ae40118a7703522a3435e81c715420ffc55485a30c7d06a653b81a903ce308c1208b1b164609ae2d18de88427142432741a98a122fa2039c0730f7a047c3e44073824a04843db40338016011401f8a12804f01c401384f714e5009e5398027006600ac5854033804e2c2c01980270ad201cc55c804d15ba10644fe8eb70d3d01ce019802715ba01c45a3851b0b222ae402686d0806715a41cd81d90afe00fc02084fb00e6009c03881af0066187c6c58d9b0b8a06a420c8c3503ae090465740338736076401f804109f601cc03b8033083206a65a3865714c100ce02489fc804f15a42bf8027055e002c01f8041035229842cd826b083200cc27d80730cae393c54e8a290a3a193c5b38afd05aa084c130867b0d1a1a4433586270c2e0a2403d81eb06ee06041874073801606c435a86b71b16366c31283a700ee01ec025818100e628441698a1c80e7163c3ac403383622a3450f84fd162e146c2a286b50d6e366c312803300f601cc577818105a628f2135c59b008200fc1cd8a7705b22a3450f89f709fa012403b861f0c4a366c35b81eb0a8a0a9c28e851b16362c7c1358b1685b3166c020803f073601c453b81af05b21abc1ff810b001a0904304861f0c4a366c35b81d70cae393c50a851d0d7a0c62304c077009227a216cc1b10d22362c31386b500ee) (ReplayFast.packedGroup 6 0xd944a2461384660d0c309469f9af215544f94485890a156c34f448592f223da188c2f3062212120aec20b060a05724f1c34513c5098e1318634943b04945fd463b868a18ec2504a19803a005c07f4a158ab2096a509c5b71255191e323868094230b9c4e8429f94220a7c48c4a1185ea0bac49c4a0d84160dbc6bb4439887216ca33ac4a713f5054e2de849f024219d20a7c3691cd500160a98005029d28161d983f09403048444549fd894235bc6d849fb85e6263c24241f183e2023c11849f783ba077c115463b824a18ea066c039019927ce26b858693df0d441c649cb894e272a4f6c35d128927ae121863493d314c4279429f85de2452126c29f04990b4e0ec832d05a527962c28e9093c735ac34089db85ea0df24ecc29705a5185608c81230c29083e10782749397272c6b044a1868a128409281ba93af129c0928e3e93a71a044e8c35d06f9191e1a684a70c721b3c0bd8d630bf10b460a684b705a2191c0e549cd8a1a170231dc63b0551272e36b8381090917ee253834d0bf605ea4e4c01d002203324e2c041007e0ae24e1c94512c317344c4478383ea1e0a41ec83d08e211ac4b0483d908e119c41e49c18b0a38324bcc56112f11f461d981c9897e1f420b6c6130391059e0b68167004125fe235897e937f10dc24849bd867a0dfa4dac6cd19951bfe15c85150579093e37f824e935714cc6cb49a79aa20dfa4cecd511a951f7608f87dc932f14ec2e945fb8c8217ea4c8c3671181263e6ae837c9293323421d8c6c9153128445448e789420cfc454c11f037522860b08e7285570cb4155825883f70d540fc81fa90370d346a9480d87ea1faa401c5ff071d1ffe14882da8bf71b642fd40198032095a3fac355026a03140e0426f98862f3c1378c5a8fd70ecc3f4c4bf08351a3625f868c8fcf14bc2e947dd869a354c3208e6c8fb3045c0d141fb8072095a0e3c1fb038d1ef611a83730f791f4e25184050bf11ae606486b88fa338f422747c786ba0bb41be45f7868217da3dfc60315011ef62c28d928f7707bc12d479583de15b412d468d8d1a113a3c3c3b307d91e0e09982b881fb130c2c280fc839319140e440fd81fa3832348c1e30d2119a66b7817a855b056c15640f9868219a41bf40f581f203d23b4c4a70bf11d9636785f881ef03ec07b476383660a4c6aa4721894e0d3439081ba8eb307e409982be8e4335bc6a546ff8cc618f2377c5bf05751b9e096813500411b462df82be8aff153c2bf46c19aba0dfa30dc54f0c351af61af836111411ae62568e2e8d5f04ac01046a7852a16ca34fc55d11cd1a5625184a711091a4614980208d1b121c20d41979aca065c19c466f86c20d74454465986be1962334c6810d9e06a2188cd5d062119661ae89008cab0e6c1f5464f8d76194231fc39d134d18ae0fd825a8c4f16fc650461b8416026411746178d0a0df2304c4b70399175e0a281c88b8b050c0d045af8ab63a022c0c5810b0613ca2c7c357038515fe04c856f83de08c22b4c4bf084101861e2806089ab013426a453986823a7a283c04d135513de28f8c18891f0f5c353441387ae104a13ec08504f9122e0758e8e890b0d146a1445f86aa37aa223c0370fa110962368e52851f014c6fb41db83b60a3a194c349065105ee1a6817a882300dc612440f8a6a28021dac0350d790eae1ac8cc087470db470d43958bc2341a03ac51300e901be0378d7087270db4749432f892e10ac2634329894a203218cc4a506fa3574406430f869a129c31c86cf0376378c6a542d9893e047c1a681ba85a7082c6ed42af817e37b20b8c1711cc50a9e1938289863609620a3c4b7028e072a0fec4c303cf03c46a041d986de309a0aec15d06e20b6a0e3c355199e0aea0d4c341199505ee25381bc810f021c210411b895a071206ec61b039903562328948810f1764034841a80eb010412a81fc80e314445894061805613ec28f806100f2187c30e8d8b1b460e9c22b8a5680c3147c01584fb08d611846f983a6808f0134728403380be044c0ca817a804714446ff40138026008c4c84025861a08a2011c023004a01744cb4025804a29c41ea8a68804b008c3f4848f036612140da8081012e1e1c53089e90652077c74e876104ca2972011c7e9036606d401980450046077c010839b043e0372011c7e9036a06bc01980450196090453b8dcf07fe071c01283bf0362008c2ec878304c201c402a8074804700cc02287e914ee071c01283bf008e06d419981b3065209d401187650dca1b9c0104023804a0efc53b87e9006601140e38dcf07fe06d40d780cb0482011c01181b3035201541cd83e9161e2c2c010859b0df900ce043802586661214194848b01aa0114031806100ba017c13a844f004a046c0ec8ae115b228dc01984471005076606a804506520184199805d04ea046c0128063090a122c02f844f03621f7401981d9010a1efa0ecca3304ca2792019c3e10065046e03184850916017c22787e70fd6021422f87ba804b03540228a770746018c01240d58fd229dc242848b038e07644c7806300c2017402f844f01aa06a408d852d14a106a60da81af019609046e783ff14ee071c02380550351076653b87e9036a06bc0658dcf0ade071c0f387d913b2026c06e839b03b208ac18585c114fa179c53940dd9b9e29dc0da81af019609041ff81c70046)) (q (ReplayFast.packedGroup 6 0xe6c27f8d4515f62afc2f88335091a0cdc241832b08f6077420c827716b214941338203027a0b242d88b5c827b2d645888ae30a2614545aa8b5b087616342d2890c80af015c33e82c718662cb410086c516b100f627f8da31a8a088410b832b0662178c20786b51b1600f416d813d0a4238840fb805717ce30cc4fa8aff0d2e106457a41f78bde120c2448a3b13ce07dc52a83a11486113c02d85db186614d452743a18be2123419b848308f607741cd85b10a26145451f8a4d14a60e8452341f7859211141018a4304ce1064527413d842e297a01ec2170442178c20786b51b1604f428c8521007a2b8209ec22109fe178c6a2853b027a38841d781f6876b112c2ed43af9b4635146198207058a17b42f78aff0a6a176c221844b075e2bd20fbc4ff1a8a30cc11081f713ea2bfc20c82e315e907de27f8d451866368c03e8a0f16d210646e28b38827b14ec10b84ff1b4604f41d68ab6827b085c1108aaf0bc6103c35a8d8b13f22b7201ec217073600f42f885ef03ba13cc559851503ee2b241da8a1b032a04f24fcc39b0be2123419b848308f607742d885130a2a2acc55d8ac307422b2229dc225042e088427f85e3081e1ad46c58d450be212342f78337090611ec0ee800115ca2bbc1cd853b0896108c2d885db0a2a0b144fc8ab31bca2b224fcce210406099c57989f91bca282a579ca2914f52bbe10b8a6f00b6297a572c22115b1202626486028bc717b456944ff8442089427f8ae315a617a457585150bc6363457644ff8d66088410b8225081e29d21d0c4ff087610041d046c584ca1064501440f881e1b145578af10a42393c2cd8af88d8b0e6c2f8848d0bde0cdc241847b03ba1b142d884f30a6e20242f18b209013195c2f18b688d8b144c28a86c50a4217a456446c58d8a17a45b1440f90122b84207826115ca2adc55984fb09ee2aea572c06b1612393c2cd8b28881f2b842078af515e213ec27b8af895c3147c2908ab6881f17c43628ae10a6a161c2c48e4f162a103c5924ae18bc62c8459c84fb09ee2d3a56ec5e315992b662f685e1160120264048b330cae2c22404c809163213ec27b8b489013195c41d8ab289f313ec27c8b1c8d5f091c0f443b18856156c35743138aba1584404405980b211241d8427186be0a0c1bf831304e1074e1b084b503a5274617789d095ab12f41b6814083db14240f64a8b8182103253bc02900ed276e2958dc0939f00dc4e746c18d8234e24ecc8ef0ac225ba0f6c1ed0751273e6c183a891070a144de423d86a208f234ac341050a157471c89bc883f0cec4ed43bd877a107a30dc3050c350186027806088730c144ec433389321a5214dc29b08710c8619980130ab20c8412e4801805230d2067c037019d1abe24c89ce89c3220c22a8880884b0cfc357417f95160c1c0bf436381e2042a0bfc4c50c0620040bf8a7701e603b41b185471caa0bec6cb43638ade05fa0e3c50d038d05fe0bf85a1045e29dc262860305f60d8a1f8c35f06ba240a0bfca8b069e2b542d1817f07122a64117417f95aa168c4008a7701da03cc0bf83f105f613841fa841b097e109256ac5a50a9e155c0bfc17f0b42131453b830b045e0d8c655860294ef042c400476586821d920bfc4c502fe180a357c98f03790c660958a7682ff20041a7830903ce043417d810b014203b40d3817f0dde0c6435747318b6e1cc2259c4b5096622fa0a3c361028d0c3e187817b065a34f2567c3611b492b2e1ba8338958b120c24684208ad312fc227453f8a7e13ca2abc46f08da20fa1dec569077908fe11f8556864b0c9418d82ba9583101c5d84ab583ba2ad255ec363045d1d66241848d08350c6625f863e85570d2418c41f986aa07e43ac82ab05712ae619f81bc956b078412c44e1845e16942708d96956315640094a77886e29da555c3290c821b641c847ff82ca1ffa54ec247048a2f12400ca9d10012aa62888de70af12a96403842710151afe13385250d7d2a863f287ed04fe1ff254ec54f07e52a661b4836b1b1d2a56183860285570d541554a9188b611944c04a8d8fba25c2274c4db09d12a2e26286028d230d5c34882bd057607743734a87895a1022539c1dd14e51b8e372827f0dc52a0e4e280d2817b02f40104a7d89be13b42bc4a7785262f8a270c4d709c105fe0d381a5025605fa43ec46d10f91abe01f86ae94e7077c1144a7185ca0df2422c46f108905260cd81990291211622d884494db04cc09580f492a3116c07bc46512a1019e095813301ed019603280670ffd29a624c85f684d309a41328c4a9003119423688008ddf07740f186ee8d7315b435c49a78682269c2fb460d83de183208dc0c102351bbe27884df0ddd29960d483411abd037625a836101b91f5623287d4906711bc4194a5d882e073206ac46d01a9294623287e090671194419484588ca2112524c0f11d2929161948d5d13792906049810a947b0dc40fe4a3786c2230250ac367028d1da61a686390d9e05ec3b480a91429079e261836d03cd28ce1058e6e946315ec5098cea945f14542e04a138b72284a062c0c5025e0702516c199028128a620c83ea845708ac11480990aa107d618581f5011e08a2168c36505a1289e28885c693b3055c4ec4a239b622612500c11d140118ee146863a85530cec1544a1f868217e24bcc40112b916c629d85b091ef) (q (ReplayFast.packedGroup 6 0xdac6d54527848e009a28ac3251a7507b601b81ec89df3984634417d879e13ac26e839b02fa13bc06884a9095615c439683ed0e6e156c6388c8908062ecc37081011c6513be1d28d950e5105f61e784dd09de14540be84ab0e62189a0bec17d0a2b148c1cd83eb0b421452291c3a50f21145625d863e874b148c1cd83d50a2a0e92291cc6d07360f2463543cf889231b41e784490a2a148c1e28c868a4711241cd8c7a8a2b0e6c63d8c9118da0f1c1df84e509ba15445e585a319162e0c62a8c89044a087c2808c35188e00dc02d89a30d5d11261e7838b0a5e0e6c29385890b42168c29183d908920f0463f8b8118a6320428082251baa00dc12385150d5d148e1c5839b18d631446398c71079a148c2a98b7f043e311402d82670cee30ca1c5c39b0715149e29383ce8a5f0e6c63c83c11909149e1df84e509ba154228ac64f0ac51106220881a8a070a441aa8e5c89ff0bfc3ff440f8506183a1e7c791079e0e6c04b83ec879f103c1e786f6881f103c63644f987363ae2207c79107360fb427c840f012a1ea43ee871c881f13bc26e85bf081e1bdc37985b7089231d227cc39b09f20fb43cf87dd0df6025438a440f8952103a27ec40518e113e623287a888a70d3431c86cf0fa605ea224c40308020f4a220cd6f0ccd10f62da81170e41103e1ce8e990816156405483d38cd2199a1e7c43b087a1c821dac4410751012602483e500ed061e0258186875f13f42a241878052061c03c43ad86a6331a0f2c40303c900c62808030874f140c35743a587160e8664383cf18f50e2e1f083c918f90b6e2aa89f30ae10b5601b83a6859b0d346af86668593120c23d880880fb013403e420384060e9215bc5210b360b22103c48d090636a2023c267008d080e3458542832716843ac40318062080a02cc5ef0a7a0b542e9404f809e0f341e38b0c809f26941e0899e807b00f402c821504320774027851514ea29fc2f48a66807b00f4537404f8be217bc1cd853e807b013c01e8059043226a410a899b0bde064c2f485bf1365064e02c8219007a013c4d482151336145416d404f809e016410c8a74809f0f4c28f804f00b208541038af1056e064c72742b780561c8a103c061040e2c741668181031a061c51082b7147d0b361e9851f009e0eb44d8869a840f016410a82070bd22bc2103c059042a0f4c28f804f0c16147c72785e903271624166405994be00f4103819300b20b2e2f389b280b30b2c02c433789f60f7c503420780b20b2c1038d450d66196c312819309f20cdc1f283df16190cde2908545066e2b5c2cd8b0c866f01340158076840f01340c9820707ca0f4c56f8e2118660ac65a48b29083227fa103c0590bde0ac453f819314c601341d086b51b1613e46198521040e0b142ee838b066d0e8627c804d1866148410382c50a8a166c5a685dd066e00ac2a1861f1b160e2e2db8a06866f17bc5908d6d16310b2e2f782b08593151470e854285630ac451742018a6e2cb20c9c059044629d203ec58d054501662078a7514ce00f4195833100b2151c297854905ba01f4191832b07420e2c49e82ef129501f60ee850f088a0e841da8b3c80b30774287844500fa299c02c803d0be217bc2798201161200ac0c983d91651064e2f782c90ba2174c0b281930e390b2655b804d16723adc6e4420186560cc4100802b078e0b2416e82cb06620cac16e83af066e153c3c8433787422b42165caed159a14ac19b854f059620ec5b443378aa21ddc17886c916de099c2d08b68859308041e385ef06460cac2e885d30886059416282c903261c3c2a7833715a10b2672389da840317bc559852b05922c842e885d308860b141008df91be2295a164cab306560cc42e582c905ba1df203ec40f14ce00f40ee89a90a1e01f4224899e80fb26544cc833506560cc4297852d05ba26dc13b807d135d112622289a1132a11244db82010a56016c2f785d10cbe174a224c9a1132a0b2429389a107822692222c5f10bde0e6c4f4440f807a150411742db8bd226ca166c3a116090b2e2f8858704c201aa101c407074904f66d18e2680b30cc419582db007a120c244822f00ae080c28c85470a5a14c4229805907422dba02ccb7706560cc416d813d00b20cd4195827715b62adc599807d8592099c4814059866a0cac13b8059146a0b2c224894280b301f4164865b0cf20164527890304ce28e209ec335065609dc19882db15a62abc51d8af515fe0b34224813c876b2c941e389ba84070774198832b05b600f4117850f00ae17c42f784f3045e0e6c198832b05b6080c3c883b5081e26dc59c83c71641103e3be82c9059a28ea1dac995156e0f1c559420387360cc419582db077e153c10183a115a22dbc1d7c2c90ef90e86191832b066f0e243004203955e28ec57a868716010806100899f07a22c22100c3c307ba268202bc5ef0fcd00f62f7832b0662085c110803d05b6015c4cb833106560b6c2418489089e17520fbc3db07c22c3209ec26711fd015e5728056807b04f401e83bf0442108c56c8056827b00f402b813d07960f5c584413d96520f145864057844a29d201ec225007a04f402b8b2c827b00f411284ff042e0b8c55f4057807a089427f8d4504422bec10b8abf15c6015c52585ef027a280c1328053051e080403e8519058a0ed45ae413d844a085c110803d15c6) (ReplayFast.packedGroup 6 0x11ee1b58d3a87470d4c2558b7903862b5402d83a288370d0471c837e88170ecc2b44409822e18e440d440786823aba1e2c0f314810ebe3218d36866b0cec33a433185f20d040a3432b8126069a16dc33f05f20b564c788a8840700ac1ec820280b7028401f805a85973504164c31b03890a2611a82891aed0ac60298c32855b155429b807880af0d046658d510a7900f61988323007a015a02dc05b1969083e02d8690840f016c536406780b6019a100c05b0dcd059e02d816683ef016c15641d780b6160207ac05b01e9065e02d8196836b016c2b3419380b63a6a0a8c05b0ac9052602d8e5a827b016c6e6407980b613ca010c05b004101c63e58bdc80972a04025832b06460e2416440598a16016202ec7dd12c901662d1857280af0ae42e0404f860e15ea025ca63009e29d402c804b0bde179c3568b4c80970164540803d066a1234191847b0b3629ac1eb804b00ae167c3c5805d08162d0a02ec071066a0cac02e807900b600e41988489020202840a4809a80bb017434f407180c6081a02bca7b02a2146c1eb859b0be207942d883af07fe1ad46cd8027048215e42888057114a2b1202bc4fb006e015a025ca8100b229ac1eb84fb0b3600f42f88335091a0c8c23d804b0816095c2bc85770a22167c038802b027a146c32b848f0d6a271c02bc05713c104f601e8a9f03ca2772038c193135d012e02d804f00b229ac1eb859b0bde04f40258193135e01c41654193807a264c01b84fb0be2146c32b85b10d6a0ffc6c58d9b05aa009c0f582410af214442dd89b280970164535804b02a300f452d404b9502013c09e83d70b3625ac2cd802b07ae13ec2f8859f14f6146c32b85b10d6a1adc1ff8d8b1b36189416a802703d601ec03b82410242012c2bc851100b6077c2468483084202840a88a2b14a600fc65a41519b1616ec16a413d807a08b202ec0390be2120c195858705b614dc2e180c300ba026c51685d880f3086c13a405994d611ec2468409009e00f403c80590a2e04f40c981510bce2d320a8c05b0326165c01e85f10bde10041eb895d02a21e142d28aa309e614d42ee8aa68327016c01e8335064609642f885ef152e2d0412384010b32236c47487570782169410084f2827b016c23d848d081200f419a832304b217c42f7851909e604f454b8b41048e10043ab413d83be14840fb8abb08021e1202cc04f00f211ec2468409007a0cd41918259032604f428e852103ee06d420088db048e2a9c02c8a84836b2d3c02c8aba832700f419a832304b2013c54b8193168104f6280847b091a102401e8335064609642cb81b5078a0f5c1ef8c35027a269401b81d70c9a19446a286bb041e101c4ea8ddd13fe0a3c10d8aba841f04f42b1821b05620a3c55d41b58b2e140401e8151186a100401e8c01006a361450b41518b2e140401b82471d5101e601e8b4515362d542cd80370a120f5c03c81511c9e1ad46cd89df03d5054628e852119320164561407980b62d5401e85f10bde145c5b180790a32148427981df158501e601e8a9b0a1200dc72786b500af362c6cd82d50b7607aa027c21d150217c419a832b009e015c29884190b4209d42c34057807a0cd41918483065611ec113815104ee096402b8079135e2d245b081b507c616643aa820f11bd01e603c803d186a2aec5a2824704ce163420d4079807a164c03c8995132626b41338247083723243a6820e80f300f41f1807915862a6c03ec2670a4a013460d8a7680f3164c246847b00f211142a5840912f201f203cc03d0eaa1d8412382671509015e113803d155a2b7c5448ae7133214941f18029183e27c40348bf500ae108c57685df15d61e34286844480af00f45448029009a120c24484511472015c0c482c51d1a01e2107c54b0889064e123840111d501f601e8ab3162a267c5478b19048e01f2027ca810326089c53785f1091a120c20d852d0b0e013c130806b14bd06d601e8a9f048e2d820a8c5a302a1019602d836f046a0a446ab8763036a0c844e2802100ca083a224c32d063e0ae205ec05b016a02f20bec05b017238da02dc52302fa016c3d84427867e27421d2c33b05e60df2134c0d704d109be1b58d7684d309a4137439d817e095a0a7c351029d016e02d839d08ca1fac22d879c8737092c1228cde87170254086413d807a30d41238ade80b7016c0be87b080b7016c1cd85a10caa016c3c8813d0f32109c64885a107150e6e02d813d0f323244213870509f21e4209ec44907fe016c2c4839b073a0e942ed8a870b3e346c6908d2509d6147c27d8e4f18021acc000813c8b6313ec01b8c008893112439e85b10e0918fe20184011765189e1b088828c1731b45608c888bd3025408544eb8736346c69083c51a491396297821b1ad113761a4824903790f3e01e83350646096202dc3a5079e05f43d887b50f3210ac27584e50b0e148c130805a879f13ac26e839d070615cc54343a5874a1e441cd83ed012e0f3c37045cb86a60e2202dc39b18f605f43d883a507da0fac04c85cb043e110c623852b00b62f6a1d0c3410b5d051e0a38d3f1d5d0e2e1c5839b0741178e24d833f03a5176e1ce859d150d172e237845b0e25098e14682628b630e7425680c10815154e6a88eae8a930c1c1c742d1851a0bac2e682d08a870c241c7453f812a069a29ec3410f8d14ee0a18d368a5f))))) (q (q (q (ReplayFast.packedGroup 6 0x13b426f857103c207741ac825701922ad42ac8137008a0dbc0ae82e50dde0e320aeceaf0d021e5c367839c826f0e1c0f1874902ba1de409b87a4873b128c50f438785ca1d241b9853484db0d641ce41e986de28ca057c4ed09be07840ee825704da2ad2017c02f015e07a2191cbd504ce2f3216ec10104ad0aa62f8802484970b9c14682a884930dac2f84175867e1b020a2c35f0ed5007e3ba801f002204fc39c851909be13c42e38a1d0f49032e0a28175019604e626f8011003e13c40ee81390da1032e0a280cb0e7105d617283230e71051612581450e720c2c1728519067e09240ba835b06c23a4c3a34249867e05d44fe835b06c23a4c3a04145828a092c39c838705ba09241d289fd0ee90e9617a87708493129c19f81dd06fa05d416684250d0209243b48554871b0bd4177876c85bb0b741c3c35b06c23a4c3a442dd894e14644d3414585ba077c12586ef06361ffc74981450e7207741c642dd85ba092c377831b06aa0e1c0ef86ef06361ffc1aa84b909ce137c00884f103ba00742e980d108ee12a42df845101a60afc0ca810c871b129c19f837f071a269a16ec7390dde0c6c0ef824b0ffe3a4c0a282dc867307840f18a7914f60ce21a1c3550685032e28c80cb0e410e362da868108120afa16ec4a70f661a5416e8342870f0114371434383c6077415dc2bb062b10f415c42dd86aa1d72125c739049613c427385d10646077c0f182e505ea0b7418a877486470cfc38083230d023abc1be874906be33143b543238d9e33243d2424b89e2139c2e88739067e078c0ee87ab0ef20c8c253835d0b9a109c21282cd02ea1a042da85b90c721dd440d811705820d543ae824b187d0c8e177877882ef03c40bb42898b0a0a2218ac31b0ddd0b5624c827586820bd42a98d7a840b147c5d9851d0aca2eaa0a9c3a5062a054a0d8c28d02a505d64ce837c82db0cfc16a4107896a126c1be84250cfe02a432181cd01ae041a0a2c36106ba1d0a077c1df03c20dcc077413786ba2992065c0cb0bba1c42065c5670bb61dc2022c1df03c2388a012c0450e020c1c5398025012e1c64238878c808b01141b687490196009438040cb808a0dac3b5875d04661dd41a183690ef20a340d6835b0e320514065813701ae05b209bc36b0ed60da43bc8719028a007c00b836d02ea077c6078265178d032e1b487790e32051400f801706da05d4608402581260092022c4df09e201141918d3b0b821d74065838d0bfe162428c804b077e13b40ef81dd15462b24575824716c629f402c83ff16b62c7429085b081970114191838d0eba34ec26f804509da17f42b980cb09be13c42e0851916c5032e26f84f10b8207742ae85e71546091c575404589be13c41e58537019601140d8834f06a60e1c10285c1026e146411385590b56148c6058563023a176439a4205861a032a0d8c045079607840f1833903ba29641238a60808b032c0f08017003e078c022830905f60d3c3858753067206c439f817504090116065853709be077c00881e1002e13c40f1859d0672011432785c1020209d43a7855515d22b1c1328a088b3b137c27883530b82155409b830d0b9104de008801f033604da065c75d071214dc1e5834f06a6157427889f7139a178427384df0022077400e85e70aa2167404b80ca8bc313c44fb89cd0a9e38c42f0873308da1c9a2f0c7750022077400e86550b4a032c2f0859c8cab004400f813703ba197c38c459d8b3a092c1248cba8b3b2eec1238bbe8a6f0f2c2ce8655071e0d4c1a785368cbf047432f453789be004400f84f103ba00946e585c10a6e15546308247188114de0ee8ceb19a214dc605465f97e6091c5f746558b3a0e3229bc2470a6d16761e581e103c6167419c859d071207740d784df0022007c2788a5914c2091c69d80251b9615542e085c98a6e2fea2cec38714e503be07782748797004c6b283cb0b390a966028c09054a300a1e5c353069e137c008801f09e219541c38dcb079617042e4465589da077c00881e109e2077400e89f7071e19544e680590196040462c8c651872312464b827517a60a94132875e87970d4c1a78011003e0e1c1138dcb0cbe1ba43a880970ede0f4c27684df03ba02a428f8573021216a420c8669048a315462b83cb18a519a66b98c348cbf137c27885c103ba1b0a2cec353069e0ddc26f81df0022007c27881dd045208b401283871b9617042e483d31c061ba42ce86dc8b93077436187248b3b13b426f81df03ba172408e8bf317e22fdc02685730b3a162435f8bf8804b077c0ee80248cab13b41c7805909e207745d98c651872147c4e68751054a325a327c011002e00740d780cb008917c60f081e306a22ad455883388bcf16e43b945e18b721ba22eec70d024a1c1a00cc351002207840ee801d00322ad22edc11d0e5d0e0e27684df07060d642b88ab48bb3157438f45a5812629ca2cbc76913a516061b08748874b36c46a883a48acf047c0908724868b0d144fd4565848e2eb22b1c55d0ee514662dc85188aab16e43a845378ea21c2c08e871e8a6b077c0f089f70b3a09da291c55d0e2d147e28e8c39048a316228ec24b049230b228cc5b70ee10c4e18987df0ab61f8a28bc4bf0766170a20bc4170395140663485e118c513e61af827f148913ce0788e4a89d7158420d448984fe369a241c50d1b19) (ReplayFast.packedGroup 6 0x27dc3428a710dd900660128383004a09040098351156a298c63080190551012602480550049012639c804901961dfa024c1dd0c0631846208013048a091c1e940478efe16040a280ef0e01010e1ab811a808318fc5d7401d8ab60b3200bc60b0c7e13f2008c4df0022005c278801d0b7e083c09c403186ae0e1a015c4990835009e028809f0c21000663b8043192a00041eb8c8e8003010c00083f3194600045c48c770086325401580311b1628946478403176e0b5c64c8061009a320c1ff833709f601b464e851b0a8a1acc35b8d450c4a01245eb80690142009c61f81dd00ea010412a80d318be08040238bfd00a63132013cd9b18ee010c64a84fb03d616ec0138c9e80db31dc0008b89005600c46c58043192a323c16b8c9900c2013464184190b3e042c402406180863254647859b18bd01360218c9518ee00040308b888063317c35a861f18ee00045c4802b0086325427d8657187632745eb8419190613dc64740279b16366c208802707fe090455440018002313410d8c69008617b464a4029852e0452000cc5f0002320c6478043192a31dc27d81e28003317c014800117ad00a663b8043192a104c6474001805230fc0188c9918be010c64a852118ee13ec20c8c9d0d8e164432b80010d6630046a283ff03c22edc2478c8e806300a461f81dd008632542908c7709f601342a286b50d66362c6a28031176e088462f8c691c4203845eb8c1700b619ec5fe404d8086026c64a404380862e240c3814b1899010e0218c69019e088c61f4043830e313463b802b031a010c32d86250a0d010e0c38c4d18ee00ac0ef8bd70086305c26a8c5e8087061c626804d18ee00ac0ef807d190601dc30e862d17ae033c61f806d00862ff403884d10d32317a021c1dd030e313402181130042027462f826501bd077e03e8c83030e313420c8c9d0c5e317a03ec187189a013463b802b1b5a061c03e40cf830e033a0c6c1ff18ed061e63b821f171207fc63b821f171200ac10e8c6918be086461f81870c3e366c1d3802718463264120818d193d061e0fc8bfd18ee087c5c4802b043a31a462f8219187e077c61d818717ae305c02d8c8f03ca2eda0fccc77043e2e2410e8c69043230fc64783d9042506361358ca2829708940148c3e819f00a4626409b8b2a323a03ecdc51899014e1f2807b031a0854634402f874e091c18e402998be31dc647802f17ae033c6418053005e2f5c0148b89019e320c292859307aa07945db80390202229464a83e90135014e20c8c9c805f00a45c4802f176e00e40298265019e320c0318c8f0826325429883e900fa052c013864d0ca218b433580df050e02742c485991932004c2858c2f055a0a6c010414b819e320c0148b8907d214c41238767193101f60678c8300522e241f48063197212fc2988c8f00a6035c64e83bd1c1a164c1fc82a30482091c64c850b0aea168c651402f8a12091404f802f0806323a014cc7703fe00a464a8c770a120134647807d0406052c64e83ff0802090470b8c98805331dc284802907be07e20ffc3d9191d033e0678c770782323a067c1ff019e2e220ffc0291c0107e615b8c8e819f033c64741e38cba13da067ce4317ae078c5db803905c604043268689019e31da0f1c1e518ed026e0fc81ff00be026c113819503c631a20ffcc83044e13bc60b41f983fe018c04d822718d207e460b82e1058e1fca0fcc19503c72f7c5fe41e1842e095462f8c4d1bba0ac45eb41cf83a2073c23a82c8838f06cc0a48320836f08d40ec4197867e19fc34086430c7234dc0c281ba82bb0e6c5de403d8bde00f201ac035076904de09981f88193142c0e340af86161e0a035c2990b65007e25f89c08033168c1c289f680271d7400c801f06a22ad40f081dd04ae015405f80c909da137c2b8876b03be004c1b68a1900d6167c134832280d7313c1328bd880ab0d4455a855903c2077412b80a9015d007e3ae81e103ba015455a861906b2007a02ac0190eba1dfc02a831b06b601ac0f081dd04ae02a42ac856d026e1bc41a084a30bf21b64342837d05ca0bd437786e8826f07840ee826d015f0f4c39c40558ab207840ee805504da04dc39c405580d61b94009835900a901ae03586e505061bf2035c1dd03c208aa02ac35f0e72156416682e50686007a022c2e50c2d004e2ac80131aca077c52f8a8104ce167c19c4019808a1dfc130875d09da137c0ef826f049214bc1e7804b077e01ac00c80550ae1006612483cf03be09bc00c859f075901ae1a8836f015d01561ff841903be07740ae806b150a0154559415d9526015458440458eba01140ae82f90e3105760ae81b703c207740cb8559026f199c36b838102f602a409b8256832f07840db81dd0c32007a0aec4ed09ce137c0ef81e109e2078c0ee8739035e0d6455a8257019215c40ae8277032e0dbe2cf8a8082bb1ce41ac8ab503c2077412b80c90ab20dbc1b9839d068205721cec7090e8a1d0c29e84a305131d9434040458eba011407782890b020e7417285a4873b0cfc0ee837d071b1da4340428983ba07841368738845709b4057813786aa007a022c1dd026e011439c833f04560b942cb83050dd508ae27384df03be0774115404583be0774022856d051101160ee81e11392095c18d8044826f0d0409b438786161bba09bc1e103ba0d6412b80c9156a)) (q (ReplayFast.packedGroup 6 0x1b5c05483811036045c424812510560a5e1aa81ef1ab61eec14b832d055909b613f835f09d5085e36783411996210200ec01d10a220dc4218853068216bc36c8685081e209c10b8361103a33143e2421789461a543e28e191041007600e88371086206442980e115561b6441087c50d0a103c1908826803b210c00e8851106e2064417885306ba12942ad87c5083633141418826803b210c40e801d105e0d9425188371032214c555855b1042106c1e98283015235fc413401d906e2064429826d042e00721a1c34310ce04844404343823a047c491420d867a10ac14281d283a30a0c42f4081817e0bf40f78d5b089208dc0308081041a3952019c1d10066040a191c0ed06450ce622d8890834719fc0d189bc866f0d8445c424f8abe0a1412743298a9615e218bc3410761093e19e8a45062e093a191c0830215009e0918119004d065e07280eb00310646313885a83170cfc0c881971d5e18dc0c583ae832334e419f819703223aba190c23503d10c7607989e484f303cc2c28279043a16a20c3c34d092e061a01cc36b01e6161413d8109021600e4069405380a6169a127c329015a093a128c34b0ac20ca405686370c7a17ec31a866304a10c6e17d8928861f07340e582e981ae0b8e0a187d085bf025c08542db8ad618aa16bcd2317950b2e443842d10f505361b2814c832f126c0cb407989c601e2164c3551ccd09b61b0826c806b141401a406586aa0192163c2db117908561af82148057156c01542c18c62002210ac27f0ac200aa0a8c35f04fe26f201dc0f103fa13cc18d832702d205bc03a83fb0382011c01d8102826b0cf424440e9804a356a058c4c102a203a405c80b101c6011c0e840e98982054409a80e9008e038c10a413586ae04d40e042bf8ab623ea10acd41064e0854165423f87fa08fa03ccd2300f108be04c854f045d077e36781de857714c422641df9c1e077a15bc5ef00920f3a158c201081500862a58020855b1444160422f861a08ba11cc32d04720b7c2e7802080d710d4035425d9b1e0ab212bc25d04ae15c20b5c3b31c6500a60b58028855b099c298822e80d7173c0354267845e099c11442a987ba111a151c82f105618ec424429b877214b43f4417982f22dcc0c88b7c8533135c2694297997e096a12bc25d0a26095a143c48d0fd6012a13bc3e707b62e5a137c46512a909b61ae88aa84d71194447426988da22ca133c50f0aa106ce0d989be84c3248443f812512c901ce03987cd0f8604743f7424d861615fa0b9c17302d60062124c54f01322812122c1ef0c3108c62db892284570b9c3fc422388ee2f920d4c7fd0352203a10dc465101d085e10b882f05ce20aa10cc4150ad1085e17682f3122d085623c80a6842711944b8420f86762842103c6b10d0a107a100c1630401080e232846f109108060ac801883ff0edc1f641b185d206c20fcc36b0b9507de422897f109507ce330833b06be08cc126861283d717f466141e585de165a0f1c28d05d6275a0f0c9330b7a2602062c3590189077e31c830e818f156c2ae88e4804f031c01341dd818e1852004c0c70011070e00685fd1771005e00b860a807f0d5c01f409f92c2000201fc4ab16f2070c01f8371013e028470d41d78b7a127c73441cf86d20c042e541c986aa07bc14882ba836b014406c86390d9e06d20e3c67f0d9a0df42f58a68836b031c1a684a7103606f42d7810f005a18a20d1c4a70c6e1b3426e8666832717f41d6418d867e1f1a0c3c6370d521b340bd87d3098d05f604981a2829b0cfc0a684b7082d059e21a86a681eb156c141841a818f059c07a40b7816e031c00c416788ca1e9a0b0c131063205766f6807502c601fc0cf415386b224720a8c43702d204b4724414582ae058403a40e9839e038e07480e3003103d63d787a701ea119c3c741418baa000207ac0f50282374439d40f5828a03d43a587a703521f7436c871b0d0a1a0c213877a82970bbc532411587661a3408a81c8829311dc20541458f0205040a286f508ae11ac37c83930dbd05160a081e70f0105063a580f581ea365439d87dd0f4d04e625584c8823716dc4d340f581ea046c26685fd0f01046e6eb84bb0e0605040d68399072e132424984ab08e604e4366811b069a1cea08dc11b0b5e1e820a0c4b1099211e423b84b70e361eb41d98b7b0fd61b6c22780f302ca37ba09cc7930e560d3408d40f581ea133208dc399072e127c23989b481eb03d4068847906ee18043d683b30fd61b6c08ac5a1145103d6068849306c20d040d68399072e12dc239867f0d9a17dc2f5837c81df025408240e18ab6199a06fc1f30a9608c2067c2f502a5032e14185e280832a740ae4017802e010205ec12900e9027e25e80590281027614e85b90af6319a04dc465117901f615f8225034d004600881c680b7004402d407980220ab203bc01107450196008806480eb00440be4071802202f2036c011088901a6008820680cf004403340618022080202cc01102cd015600881f680a700440eb404d802203d2024c0110369011e0088192806300440a8402580220522010c01100f1006600880208027181c672401180920064009803100220bf43bf87190ef2015c3d240138092137c27885c10a32006427684df03ba31746508c3d00260914123824106962ed464b85f50af2016436c80470182) (q (ReplayFast.packedGroup 6 0x62c1358187000e01444c340278376009c0de405183160da4135400789360ffc1b084b50942049422a84630c6e18e40ba86430d021aac13f82851a6e073410784c700a210bc34e862d0c66001a0c3c09b030e233c22a846311a2145c4654187813624bc1b0809b08aa118c0c3828502ea098428b8932830f118c22a809b123e145c498417f867e126c0bec6a90d561ac432186390d0a34dc0dd817d1d5d05761b086a90d62190c3428d37041e26f406ac14301a905161cc885481ab03540e18191128d04f611981ab04a104c6173836c824f0d7c43240eb8b9a21c206ac1d10739021e04380d501d6043e0388e710031026e14e809b08b600aa072c30b0522082c21c88a103ea0064072823b03b1041e15f88ea81d30bfc0a2409b8406026c09882a306dd037e1b0836f101e025408382ef0c3603a204dc09b018f1194478409b818e075404d40c784d60d2410180df0436043c1b78361096a025408382e5018e17ac6a5410f876a2542074c4651281037e6b38202816b0ad412f4087847603941fb80b5014d00ae0158203010e05fc10d40878056021c10140d58216042403f8070810f0c242628802806300c4717405b898a17fc661404580b60692015c04500560dc404380d50406037c126812681bf09b447a40d592ae01160c580d506e2080c015808702ba043c10d836708da09ac06f833f092e12d40c380450c86131c0e68d3708a6035c0a186810fa2274449e40df85fe0a441aa831903de024c06f80af04fa04f4074410f86ce12d40e2810f03690716236846510fa13e446e415d840607141018319074a09b45284087810e084a06ac08706e2062c0ae8367096a071c06a846510ea061c321830e838f11944a6415d82ba080a0e2c2af04350576098831902ba11943fd418b8732026a022c35506821aac358804503bd021e0438a90824f11b44b3411b957a16a2043c08706e209bc1b384b5021e073406b851706dd043e1a083670c86071a043c02b06e20e640438811115e043c1af88bb092a046a087c27f070a226a043c3a306be1264043810f0316049c13f89a70faa058443e8175087e09a20c5c3830435049e2328898821f021c1d1835f021d021e06083f5097e12b41ab81af098a1efc0e28491010e10d42c180311cf1043e42a82c7103903662e28d36818f1b3436b86430702072c10b881a805b030c12d402b8056262c1b8821b018e0ebc015895705060d9c25a83390936062c19f817506fe19fc34086430c72073469b8ab901b2036c087802d08ca1e6c093402b86e20ebc10d80c7076a00ac1d8833f06ce12d4232846d12c6071c32181b5839a0ba469b402b86ce12d4141802b067e032c1bf842d0cfe190c0e68d3701ae050c3e8846505061e241b481b480570a0c1b3827108ca00ac4404271896a21f41b38517101a035c2be81cd0c92190c332867f04e10ede073841c876b20cc0b080d48763119444643af87320dc41d188c3098a0eb6303828318c10e8e23288ac82c302543c340c78746031a07bc4bf0775031e26281610c0e03dc42288b50aee326c06388f3042a25d20b0c16104050e96098815c87470abc101417d8286045c172817c828b04c46f6814502f905fe184817f071d0e7642b828510c50e6e08f880e8733086c10180f114810e5e0618e8a82ff024c0bf438792ee173449f438581861e520e8c27f03a10e0e061856d08190dc6232890e86df11b4232896486db129c0d182cd13d610920dac3610c1e19fc3408643039a06d40e5436986c20b462538694855b056c08240c1895a030213bc2d104ee0ab2168c3d507c20f8c5cc423997da06245b94083811a020c00c421183020b420ffc07f03fd04f619382ff02ca0c6427f8239042204f21adc0931a990c861a48e7a85a311840fb41f381e2130c70680790b85027e2ea809f128906e631c81f3037103060608d9880ab015404482d082b703b400c415581e617a202ac1fd09e60c9c0aa815b00aa009472c42d381e6092a168c4f301e205540ad82c1804a040a151c30b1a69091609282448497024c081412b825604cc00c42458b76092a10bc1430fb1070e18282d2832708dc72c41278582049a03bc3b3099e034201cc0ed1d1d007600e8851042e00e471882e50bfa27bc1b48d7d103221242db8549054500e610b8851003a00e43e0821710a2007403b819300720c840e1403980ee064c01c407790860c547188307048a01dc415882f1032078c42442459c6217f418382d1048a2062168c4ab105620bc26582d10972213218ac3011c6109160d68821104e20ac119836704a1085e00e8217062a20dc12288428513191c20342458f7a20742c284a304ea20ac1a08235141a091441785590512274218ac8370f8a214410b8e19104e20641af89e3068220ac1aa81ef0ed21a04213837d105e0b94148831508bd085e42882170f8a210c41b882106b6128c662881d095609d4415848b06ae163c09680750389085e1b68831103e208c13f860f042e1a021b6c827104220dc136c4a304d90536173814c86a703c408442ad9a220f745d0401d90a2210c00e8853055a0db45c582a10152045c1a9855b094620841a583910daa198c73e882706d6371c17281cf1a7620bc709882a86db20841adcaab10310c863db80ad0f7101de03b881c855b1f1442188530ab6386440c80e107a6) (ReplayFast.packedGroup 6 0x42c0768019019603cc1cb829904aa0c146cb8d9f0459001600286bc84e30014500401d800a0072137c005142509b60028a3684d7001447b4269800a1212131c00513d90986002829e84bf00144c84251800a19ba127c0050cb1093600288c6848b0014412423b800a10ca119c005120108be002886e8457001448a421b800a24e210bc00512890856002896c84270014423420f800a242a106c00512e5082e0028988840f00144584203800a20d20ffc005129d07c6002892683c3001441441df800a24620eec00510590766002885083a7001442741d1800a205a0e6c00511b1072e00288ec838f001443b41c5800a22120e1c00510d106f6002888a8377001421841b9800a24220dac00510c106ce0028910835f001448241ad800a224a0d4c0051305065e00288c0832700144c64191800a25ea0a2c4ab1a9e051209bc5a90b4e0fe419440af867e0de4473404986aa0c2c0f88137015e151c14a8048831700144a282eb1269061e01580de82fb001433789e28247001444a402b824600ac002898911220bd46b086d90d0a2b3c3698671117e1a0c4a18245130100ae0918457005604a2044c089004900ae0be8d6108ae1b6434286cd035600ac66286830ce60bd419d890f12820fc46d385cd04c500ae17a817d1ac21b643428acf0055048e091893282ff3a2c52080a901ae05ec365860882fb115c4474025804a04320bac005144624d20aec467101d056e0ad839519fe1794697415b8b6a177c1ca85eb1a0105560028968829b16e449741459b2a050e002857b1426180c6504131800a28c2097c6011cfd027e002809e825300144c24127800a23e2091c457125d0466002893481f700144a940f7800a24aa077c9d90aba156c47140eb800a270a06fc00512b1037622b880e81b7001448940b7800a204a018c1af0b0a12fc5e480fb1c5612b41fa828703660ee424880b7086a00c2002c0050435036629982e0812b03ac448401f81e6007a002c20306de0554002405b80360362015c457117900161b780950056001425a810d021602a406b837106ce0734322863902f50016002846500aa22f2015c005018e001402d887d012a153c015822f1b222a641f7402b800a015443e80950bd2035c1e2810d017602cc05c80cb10f2036c015886c81b7049c259833b05ea297442a40d9861604ac16440d5820604a405ec05102b5016e02d80bc819710dc158402b88b600aa05ec0bd000a031e05f8359038204a4062809300a20ab205ec879017a0b540a240bd912e051405e84b5062d02f643680bd0056115444740bd800a22240618e3481730e2c19180248157127c722409b8aae20f2043c0ed01ed01d61b888fc80570a7401540518166064a020c0411869001610d800506de02542f4810d061a0142022c045034d014604a80450a7d002604a85e9021a028405c8201033e07fc05e400584de031c002821a800f05946a640058012001c0028087042a04a40978371032e2902002c0070012014422183990302026c4518391042a1b64342820f00ea15ec0498005113e229c07981c2800b16dc2318c15170e01ec311800480eb05640b28163113a01d4169400981360e6400488b905aa1194491408786c20e442b086cd0a72190c17280d880a3026c262845b0c0615ec0f08ca0801309bc004805101360d840d486d90d0a107c3f84009801201460608007800e09ba013c439010d001e01380ab096a001c06b8361039a190c33f80510136107c3ed40278156009c25a800701ae0d840e68643034502ae1cc87d500a3001c0c584b501ae0d840e686430cfe03cc055841f00a102ae0a88370804f001c06b809b004e051425a8361039a190c33f80ab067a3abc17a87c8804f001c0a284b501ae0d840e686430cfe026c07980270157107c42c402782a22192003c0070ffa001c3f280db000e035406584b50156126c04d87f1004e131c04d87f106c203744058aa515420aac30d822a81bb0d84522880a81ab032c055800701b6026c3f880d51542161400f8e91102205343fc40d586c2035206dc0cb0156001c3f2809b0fe20d8440a828501ab05d4092880e8197001c00440ab800e1f3a004c3990fa9001e137818b000e0024063405181362352004c26b00a2119400480d512e213e4487400988ca0cfc1b084b5035a0354487815104fe19fc34085e302ea190c0dc8d37039a02ac06d811902460ffc2c487a303ba002435182c3085e032c22c8e1081ab0cfc06f40cb867e0a34098405181361194497402786c2081a003c18b000e126402880d501de009c47784a10c6e190c69b845508c6050c47987d111bd009e19f84b502ba238c3ad832f08561aa435580dd0196190c31c80271a6d05761b084b50942049431b863902ea190c34086ab050634dc107832f118a050c0e188d681df062c003849900a203541b080ef08ca25bc17a82aa81df035419f83610c4e093c14286810bc605d431c842d024a06f44ad80a901dd035619f84b50136035446688d302fa0cba06ac4b5013605fc26380d508ca24b206ac627049e10b433f89231236190c22a8d3705c62492028c499096a014419d815d10ba217c197842b0d521ac40e986430d0a34dc10780d482bb1264028815d0762126425a84c70c4e0cbc33f84e10596190c29d87d080a3026c4358867041a2162003c0c70302)))) (q (q (ReplayFast.packedGroup 6 0x2be1f0803080ff168416b407987aa00c2032c4690061018e0c482a91851017e13b83f300610176214803080af31640318c5a809701fc34940438b6e053201fc39f006300c44a58043107e00fc43f804b05b22592025c04b007e017443f404b8c821b64021803f107221fa021c0430a86010c2bd82cf1941010e02185fd02a9010e02585ff008602bc25c8e5f12bd012e01f887f12d6156c2208807022e017a021c04312be012c11e88e0809700fc555887e8087375c0aa403f82aa375c01f81551afa25ac0aa8057008616244038e190aee012a02bc95f019201e45c580a90542010c2c4880712ca38642db857711c2015c64b834b0daa0acc33181f91d05015e1c885f30b6e2372025c57b059e325a021c55b12bd00fe4a58031900e00fc018890712ca0d7c07c403f80620554483835f04fe0d044708e1910fe278c490807303de079449e403182aa375c025803110fe2aac4af403180ae0554018895f094609d44038043124100c6032896b006200fa032c05706c2012c14280f912c9015e01f88b706e63a4c41f8e97127a015c4b2404b83aa201c47088b702aa386443f804b06c2278c490835505120b941778065127901e624f84a312b501ce17e81c8807f259c01f8461107d00fe0398155007e21fc4b380af0d060c0c45b80b312d6201c11e805111c2241c6ac855d15560d9c36683d312be190c05484a91c5e01e430440b39c620552039c94b02aa259c01f887f015e1a0c45b836102fe201a01fc0af007e073c4a5403f92ce0554255803f107e353c1828073124100fe0aa8331116e00fc49080cf12c9010e021836114ca2592021c2f9008502c6090801c804b00940e881e1024a084a012c271004a070a057c14112ce173449e4045808a0432053c011016d02762dc893681170d341c6837a80eb0bbc09a400b8016027a039c2f501390136026801c80d337f46b4823506a2139411082dc80c7162c62a405f861a0caa02ccc99019616342c58ce080a30dac1808389063e07a2026c13b02f10116022810a807b24dc08e80dc8043151c010403b80e636dc6054025823e03da005c0b7007600f405b81e701be03c40b8800b0066009402681d103ba0b9c14689d70425013619a822f036206f201ec0b703ce037c078817104c500960e1822b03c20bb41ae816d01ed002e05b8025016e002c019804d007a091400e801f03a500f605b81e7007a013405b80f102e2079c06f82630162002c028805901fa018c0da4059835a05b40d44051816e03c40b881e701be098c058800b00a206b413482cc80a302dc0788109016e013405880f101b60dcc744858504f60cb418f8a83152a09e2026c0b70162079c06f80f102e200cc131812303b2085c09382ed04fe02bc094403380662924023c15d100d00ce019815f0726393408a84cc80670e4c0a1803302be3a54034819e80673a5418c808f009900ae0ef81c70436078c07d4013893e128c10a400b8026079c0ea800b01aa162430281f319ca157409340138016079c2c481d501aa09a42bb8012801707540f380c30066002c02380df005601d400e40478016030c019833303ce0754008801d00ea07fc0ef81c701c20d1c08e86d7070206fc27980a901e20144045400b8016009602880f103fa13cc193816902de011c0fd82c08017079c0ea80c30066037c2c48605001602a405980bb09e60164127802507a6318414181b28017162406184f3052e0d54089805f001604cc0bb405f81c6029c081805f003100ce01980bf01e20144279808b8206022c0234033875611d405f8153147a03c401940758b120ccc09780750366156c141812c825f0d0419981b5038a070c141835f0ab60bcc71d40c381860d4a03ac4a7068217e422080750db2045c342840f031a08cc17e850280eb129c1a085f908821b6408e8685081e01d2096c31103e1041623b847e817b304c5c2818317ed01863fa8355017e070409680bd00c20412031c16d041d01861aa80510756070403080631c65048611c818f030a2dd2083c5d501d634ca07ac479090103b611180d0814f08dc05980a707fa095a021ce870086007206ec9370242223206ac0d5039a0a0c12640d585020a140d740cb99ce166469440c98b1204ba03cc0d700f101160808044818f16e42db88ce80f30fd425d8db300f21082062c4a91cf102e6083855d0ac225f2044c4570425016e06e88108093015405b80e50091015601e81d880930bd408c403d85f2037a012c1c5036a06b419980f48023009404480c7030e024c06280110ade183406485330aa20124085803900b602f2008c35500aa024c01280c500a217a419180b9071603cc09580110526067415e82b90dfe055c01e8253159502260498051018a0224012819d021603b4095814281130144044402580a20094065808982c608040ac80888197031404981a4804b03141bb823d01d617541c785ff0b12032c049810b01da009402d818a8197090466a8cfd051619b4350823b19e60f641eb83c1172a340465c8cf6818b0c2c0658093061a061c06280bf06b203540e041b38366156c0dc41998c0616aa065c0cb02c606640ac80248197024c08580ed0196009421b8011021a02fc1cb856904320ee415b40cb81260e5c028810d021602ec05f80ed0032004406583cf043310dc25782188197024c08680bb00a2) (ReplayFast.packedGroup 6 0x64c00f801d0322128c00f80df0682015402b837d0d021b3c2fc85590332153c07e402b8322037c02a80570682357c1d0401f816e0044301802d003e064c015857704d2037c6728285024d00ae05b809303260044043816100560b94130831900e2192c06a825d19c62e4c0658cdc805702dc008802b078a0352015ccd7061604c200fc02d097e180c05b8011003e00ac06f8191024e0e4436c8685042e01d406d402b816e161409b8e76803f02dc049800b003e0304043802b06320c2c038824b01ce046c00c89ab03e900b630180b7030203ac2ea802d0b1234ac0498ba901c6044c310807a805b03ac05b86030baa0044016857704d23262016c19301d617546768d2b00a6166c0168d3080af002c032405381d6175467681930b2616640838d791931002e0ae800a806709b40ae82628037040c0a640078112001c7428dd7029e15dc0b2805701160344029857b1b6e0c4c09040078112001c0478305137202140458033028a1334068809100a6027409f801b087203fc6ef8db700fe324a04ec0af01390246044809101a102762a08089060a034467d809180a615ea045c16506b5005e10280168113001c04980b680af0c14001808301b21542010c0570b4608fc0104083800635d2011c8151016038436a866300461f94190880f0fda127423d87f08047203c011812503ae053c3fc406f803a0e6c03780830ff2203c17880ab0047008c3f84083902a202c07086d707020d3425287e5015a0e6c0df406f9d0a02da034c3650bad0196135826d040d018e0ac82f302310166041805880bb084404481f68057048c02e817d0055017613081df01ee0944532405980e2043202bc0031795008e1a783071a7607bc19280231999003e05b880f1d0e11ac00e4003801e000c648400f8a16000c644854b001e180200bc01711d5003e007850b0a9617fc06283510171003e285854b0bfe0314007850f0c02333405c4039939e149a018c1550062033c635403798ea00c45c3400f8a1e000c1138037186a015c10e850b0a1a153427a803900b201745d183a70876194c347800f0751017601880398072344c5cb8cd3074e091c32686531a8a18943178d1508322fac1478cb70a52019468c842300c500e601c8b97019e342a02bc00318a9003e007805680b300c45d240578006142c2a58c890ab62052007c003001e1534113850b00ae156c02c40578006003c2a682270a16017408584191916163402b405d844e00c45d140599a3a030c5d140399706030c63d402f80722fd2007c54b0a9a00fc4c340038a9a01e42a6805d0006089c02c40038a9a0174001821f00b1000e007854b005a25f4287850b00ba000c2858016800731c46228815045204046288c6b18622f4429582650122000c017405d801e152c2a6881500ba024c034405d801e152c2a6802d12fa142c28680e3102a2e745cd840516e2042c050805d00d303f40ac405d8256027202ccb7f019631aa016c54b001e04b40c9400f8a9a143c2858141001e1034545802d0152016409183d30aba040c0e540598a160314007c54d00ba06440a0854d0a16003c07e801d0126042c059841901c604d42c98ba6801f003c0a0854d00ba143c285855d0b3230b447582a71c3207f402c887300d200744e587dd03da314202cc069003a386402c4069812604d202cc2f9066e022c07c8880801f05042a6805d0a1e142c286854b03ce01640c88069001e040c077400f897204e4007851500de0116049804480df007409d834318120a94118400f844e0c1c180830d021a042c09d801d014202f400780d280d305042a6805d0a1e142c2a584d909ae0a9c0348e191a7636442c3813b003a015c1a185990b26301a02cc54d00ba016406e820c80b301bc0a0854d00ba142c286854b09b2135c26d85d1099a03c464c80590aba16646e9807f19d234ec03480c681e322240e7838680df0504285854b0a9a135c26d85d10286330c049830d04ce042c03780f104e601fa0a1c05d003a00041c389cb063505062a6805d101602dc096c50b018903c605985990b16336c0788b90816704b405980cb173504b668680f1173d04ae73a830b1cca04aa090cd27015e34b201bcc35100200dc5cb4111813a2fea05fc1410286262a039c0fd0039014e0b2847708ea114417f81a500a601ae096812080a70bfc10f8483044a0c9427f401385f602fc35c82db00260d042fb85f90b6a1564035860300a500d605b815d04da0a74091833f00e60b440d18193006a1a040a8831d01b501ce0398126806b06ac55584a7058a18e4367881b02f6352c2fc824309ba18d408885ad03b61a2434e803503763362039c07302bb28f405b4073824609b403980b70022129c0ac8345023101ce0398122804b0094137813b0af62fea0acc01d1bae07620aacb8101762dfa0a9cbc102122f0a0a4c0010bca14020a1c5cd128d04d609a80e300f22e3209acb8f00623362090c12118dd04be105819701b628540ec412d821202bc636412180f2321a08fc14901a104760b580d0822f045c06480bb1a2d045e68780791a3d045625d83b682270efc11d407b877e01ea018c3dd006104261ed80308207119c01840fd88e200c2078c3d90061038e1f1803081bb117401840cf87a200c2065c3cd006103261e4803081870f1c01840bb878600c2059c3c10061)) (q (ReplayFast.packedGroup 5 0x12941ff8025000e00343f08041015a08940a940078126026400387f700a6009400c825b002e033200cc221044a07bc3f782eb021233e200bc0a300a60094153807b04b23a4c3f78351117a09d43fd400b80060ecc0244003809214c40038009000601b418580171b02002c01681a7034a11f42d08133089608040258021014a019c0b383750169005e18c802500a608940478085012601a400c807b04b6005a024c04900c211342418081061601f2040c04900c2113c0ca803187da00c203fc0630012121c14d40638092002404182ba804f0d740a54025805a002c0138025011601fa012c02500be066c0ca80631c521a92012c00b004e00b4040808b004a02040438e290291009604080870342002c013802d011602241f581170bd60092045c5a30532026400440898896056a043c099044e01aa040c02d0016009c02f807f8b46142c14c87870aa101ee00680a30c31009603d80c9004901ee67880bb19e900160f5800480ef047c0024075823a0012038c115000901a6062800480cb0824002406381da0012030c1050009017607a800480b33934002405780ee001202ac3150009014e6ca800480a338c4002404b9bbe0012024c4b9000900d625d8004806717f4002402d899a0012015c4cb000900a62558004804f12a4002402580f233ba00fc01f18f602ec636401f819201e463540138126067a008cdd70009002e06880048013000c2a84005800a007c05b82170022048c6c3809f00261b34321800900160762004c0b70012040c094400b8016065c05b806901ae0b7c07e40138322128c05b8d7b005a018408c4011802602a40bd86410db20042009c0b702521f747458158802333240944005800a0bec00280b700a2036c008801302460464012800b04be049c09e8190804b009402e80b700962904073810f02ae0d6a012c013016e021c044809b0276145c01480e700b1004e0e780048023004417d8005800a037a008c0a70022073c0124011814e0014101800508d603ea002c0b700260044013800500260ddc05b801f0c06049c0c880490ac203941828d0504de13a45138d08804f00140098377016e009c00f400580260ddc0058005003e180c09380db04fe00ac09189e3006a0462015c0b701d204c2009c377003e076401580db0016065c1a080b7002604bc1058643028e19fc0318151006a0204093401380a60d0401980130db21a1402a837c802705d400f80b7006a0304009802c80a7007c01580db075a064a015c033016e03cc18e81b70326049c34a849f0251007e06f802b042e007c0ac805705da02dc094816d0182048a016c12707220642015c01f0056) (q (ReplayFast.packedGroup 4 0x243fc400b80021ff4003837700b1001e00080070ff2002c02a8013000205643fe87d705f20d84006401380023a5c408800b08c20562003c0350002001c01980510056013c0058029060e04ec01d40078002203c0138006801b000400640098602053c2bb8d02800f00043fe400380de1f3a000c0030002025c02f40018006153c00080030766015c03b807500c20174018893b00e203cc04681731bdd0006016860100320024000801505f6014c008801706020132000c003012e014c009810d01520024008800705f6175400d8000800f0044004813b000d006e04a801d07a6156c546401380a6004c2bd82fb017d004e00480bf05f604ec00981108033000c04b8362802f025c0014013807a0562004c00b00b200160298005061a0044022881100160022002c005001601fc04c87868017002c2a7809900bd0036532880e8017002c001805a800b001402f400b8492000c023400988ae008c3e6400380d6007c00185310011000e035805d005a168c0328033003e00bc00580fd003a00140018043006d002e01680330af6000c0394007802602c2002c00701320034002800b0af6006c63a400d813201aa003c09900f20264012800700d6089461a8509000a322462a80391292002c2bd400580c2001403140078126014c04c803f0f9a) (ReplayFast.packedGroup 1 0x400580050022001c00782fb0005001e00080070016004440588150ab6203c2db8005003a1fc42bd82f70362))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20020 : (runProg 6 (evenMask 217) (s20020,get4 s20020 0) p20020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h63 h64 h80 h84 h88 h98 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s20020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4861 u8 8) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),Z6146,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1936,(R Z7203 u88 88),Z1936,Z1936⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R u84 Z173 84),(R Z5158 u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1205,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1205,Z1205⟩,⟨(R u109 Z2319 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3615⟩,⟨⟨Z380,Z5527,Z380,Z380⟩,⟨(R u84 Z1444 84),Z6528,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2528 49),Z7721,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R (R Z4046 u8 8) u63 63) u127 127)⟩,⟨⟨Z565,(R (R (R Z5842 u63 63) u106 106) u127 127),Z565,Z565⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6784 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u103 Z2816 103),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4965 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1029 84),(R Z6196 u98 98),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7311,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3353⟩,⟨⟨(R u65 Z221 65),Z5230,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z6390,Z1316,Z1316⟩,⟨(R u45 Z2336 45),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3694⟩,⟨⟨Z475,(R (R Z5616 u63 63) u127 127),Z475,Z475⟩,⟨(R u93 Z1487 93),(R Z6564 u98 98),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2579 49),(R (R Z7775 u64 64) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4134⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5996,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1733,(R Z6857 u104 104),Z1733,Z1733⟩,Z2871,(R Z4659 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5022 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z6258,Z1095,Z1095⟩,⟨Z2156,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2156,Z2156⟩,Z3458⟩,⟨⟨Z288,(R (R Z5306 u63 63) u127 127),Z288,Z288⟩,⟨Z1358,Z6430,Z1358,Z1358⟩,⟨(R u109 Z2421 109),(R Z7512 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3825⟩,⟨⟨(R Z511 u106 106),(R (R (R Z5692 u63 63) u106 106) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6608 u104 104),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2628,Z4202⟩,⟨⟨(R Z718 u80 80),Z6038,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1819,(R (R Z6993 u98 98) u104 104),Z1819,Z1819⟩,(R (R Z2994 u124 124) u126 126),(R Z4742 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5110,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1148,Z1148⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3528⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z5472 u63 63) u127 127),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1410,(R Z6470 u88 88),Z1410,Z1410⟩,⟨(R u113 Z2511 113),(R (R Z7665 u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3980 u8 8)⟩,⟨⟨Z546,(R Z5769 u106 106),Z546,Z546⟩,⟨(R u29 Z1556 29),Z6676,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u62 Z2754 62),Z4382⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6092,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1835 44),(R Z7085 u98 98),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u60 (R u44 Z3060 44) 60),(R (R Z4806 u8 8) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4872 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,Z6158,Z962,Z962⟩,⟨(R (R Z1971 u98 98) u104 104),Z7284,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z3317⟩,⟨⟨Z178,(R (R Z5164 u63 63) u127 127),Z178,Z178⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z6356 u88 88),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u109 Z2323 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3632⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5554,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1451,(R Z6536 u98 98),Z1451,Z1451⟩,⟨(R u49 Z2532 49),(R Z7731 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4054⟩,⟨⟨(R u44 Z574 44),(R (R Z5856 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6791 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2840,(R Z4561 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4986,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6218,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2042,(R (R Z7354 u98 98) u104 104),Z2042,Z2042⟩,Z3372⟩,⟨⟨Z247,Z5253,Z247,Z247⟩,⟨Z1330,(R Z6398 u64 64),Z1330,Z1330⟩,⟨(R u109 Z2357 109),(R Z7491 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3758⟩,⟨⟨Z486,(R (R Z5624 u63 63) u127 127),Z486,Z486⟩,⟨(R u93 Z1491 93),(R Z6572 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2590 49),(R Z7813 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4152⟩,⟨⟨Z618,Z6008,Z618,Z618⟩,⟨Z1737,(R Z6883 u64 64),Z1737,Z1737⟩,(R (R Z2891 u88 88) u104 104),(R (R (R Z4672 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,Z6270,Z1111,Z1111⟩,⟨Z2209,(R (R Z7418 u16 16) u80 80),Z2209,Z2209⟩,Z3464⟩,⟨⟨Z293,Z5427,Z293,Z293⟩,⟨Z1369,Z6440,Z1369,Z1369⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7529 u98 98),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3866⟩,⟨⟨Z522,(R Z5710 u106 106),Z522,Z522⟩,⟨(R u29 Z1508 29),(R Z6616 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u84 Z2664 84),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R Z745 u16 16),Z6050,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u44 Z1823 44),Z7054,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R (R (R Z6310 u16 16) u80 80) u98 98),Z1158,Z1158⟩,⟨(R u44 Z2257 44),(R (R Z7442 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3546⟩,⟨⟨Z331,Z5477,Z331,Z331⟩,⟨Z1416,(R Z6482 u88 88),Z1416,Z1416⟩,⟨(R u113 Z2515 113),(R Z7685 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3998 u8 8)⟩,⟨⟨Z551,(R (R Z5782 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1580 93),Z6696,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2772,Z4408⟩,⟨⟨(R Z906 u20 20),(R (R Z6110 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1854,Z7093,Z1854,Z1854⟩,(R u60 Z3067 60),(R Z4817 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z6170,Z982,Z982⟩,⟨(R Z1975 u98 98),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3321⟩,⟨⟨(R u84 Z183 84),(R (R Z5182 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1281 93),Z6366,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2328 109),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3641⟩,⟨⟨(R u1 Z414 1),Z5577,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),(R Z6548 u98 98),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2553 113),(R (R Z7742 u98 98) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4094 u106 106)⟩,⟨⟨(R u44 Z581 44),(R (R Z5970 u16 16) u80 80),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6825 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2847,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5003,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z6238,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R (R Z7401 u16 16) u80 80) u98 98),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3417⟩,⟨⟨Z275,Z5263,Z275,Z275⟩,⟨Z1348,(R Z6410 u98 98),Z1348,Z1348⟩,⟨Z2382,(R Z7501 u88 88),Z2382,Z2382⟩,Z3764⟩,⟨⟨Z497,Z5639,Z497,Z497⟩,⟨(R u93 Z1495 93),Z6586,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2604 113),(R Z7842 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6018,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1791 u39 39),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2933 113),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5050 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1120,Z6282,Z1120,Z1120⟩,⟨(R Z2238 u108 108),(R (R (R (R Z7424 u16 16) u80 80) u88 88) u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3491⟩,⟨⟨Z297,Z5437,Z297,Z297⟩,⟨Z1383,(R Z6448 u64 64),Z1383,Z1383⟩,⟨(R u49 Z2490 49),(R Z7565 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3875⟩,⟨⟨Z536,(R Z5732 u106 106),Z536,Z536⟩,⟨(R u93 Z1528 93),(R (R Z6626 u64 64) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2675 u124 124),Z4318⟩,⟨⟨(R Z772 u80 80),Z6066,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u44 Z1827 44),(R (R (R Z7072 u16 16) u80 80) u98 98),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R Z3046 u124 124) u127 127),(R Z4774 u8 8)⟩⟩,⟨⟨⟨Z141,(R (R Z5137 u63 63) u127 127),Z141,Z141⟩,⟨Z1172,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1172,Z1172⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R (R Z7448 u16 16) u80 80) u98 98),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3566⟩,⟨⟨(R u103 Z335 103),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u60 Z1423 60),(R Z6496 u98 98),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2519 113),(R (R Z7689 u98 98) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z4014 u8 8)⟩,⟨⟨Z557,(R (R (R Z5801 u63 63) u106 106) u127 127),Z557,Z557⟩,⟨(R u93 Z1591 93),(R Z6721 u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2781 u126 126),(R Z4442 u106 106)⟩,⟨⟨(R u84 Z921 84),(R Z6124 u88 88),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7189 u16 16) u80 80),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4837 u8 8) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4920 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1019 84),Z6182,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u103 Z2022 103),Z7307,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3337⟩,⟨⟨(R u84 Z187 84),(R Z5215 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1293 93),Z6382,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7481 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3649⟩,⟨⟨Z465,Z5603,Z465,Z465⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6556 u98 98),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2575,(R (R Z7746 u98 98) u104 104),Z2575,Z2575⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z599,(R Z5984 u88 88),Z599,Z599⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6842 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2856,(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5014 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z6248 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2128 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3452⟩,⟨⟨Z284,(R (R Z5284 u63 63) u127 127),Z284,Z284⟩,⟨Z1354,(R Z6418 u104 104),Z1354,Z1354⟩,⟨(R u109 Z2409 109),(R Z7508 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3800⟩,⟨⟨(R Z507 u106 106),Z5658,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1499 93),Z6596,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2614 113),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R Z692 u16 16),(R Z6026 u64 64),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u103 Z1808 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u62 (R u60 Z2959 60) 62),(R Z4736 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5089,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R (R Z6294 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u44 Z2247 44),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3501⟩,⟨⟨Z314,Z5459,Z314,Z314⟩,⟨Z1406,(R Z6458 u88 88),Z1406,Z1406⟩,⟨(R u113 Z2507 113),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3879⟩,⟨⟨Z542,(R (R Z5746 u63 63) u127 127),Z542,Z542⟩,⟨(R u93 Z1534 93),Z6660,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2734,Z4336⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6082,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1831,Z1831⟩,(R (R Z3050 u124 124) u127 127),(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5147 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z6334 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3591⟩,⟨⟨(R u103 Z344 103),(R (R Z5502 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u60 Z1432 60),(R Z6504 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u49 Z2524 49),(R Z7706 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4027 u8 8)⟩,⟨⟨Z561,Z5807,Z561,Z561⟩,⟨(R Z1627 u16 16),Z6770,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2785 u126 126),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z926,(R Z6132 u98 98),Z926,Z926⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7198 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z4848 u8 8) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4862 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z958 u20 20),Z6148,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1937,Z7210,Z1937,Z1937⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨Z174,Z5159,Z174,Z174⟩,⟨Z1210,Z6350,Z1210,Z1210⟩,⟨(R u109 Z2320 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3618⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5531 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1445,(R Z6530 u64 64),Z1445,Z1445⟩,⟨(R u49 Z2529 49),Z7724,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R (R Z4047 u8 8) u63 63) u127 127)⟩,⟨⟨Z567,(R Z5843 u106 106),Z567,Z567⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u103 Z2819 103),Z4553⟩⟩,⟨⟨⟨Z35,Z4970,Z35,Z35⟩,⟨(R u84 Z1030 84),Z6198,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7314,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3355⟩,⟨⟨(R u65 Z226 65),(R (R Z5246 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z6392,Z1321,Z1321⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3696⟩,⟨⟨Z476,(R Z5618 u106 106),Z476,Z476⟩,⟨(R u93 Z1488 93),(R (R Z6566 u64 64) u98 98),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2587 49),(R Z7805 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4136⟩,⟨⟨(R Z615 u108 108),(R Z5998 u104 104),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1734,(R Z6858 u104 104),Z1734,Z1734⟩,Z2877,(R (R (R Z4669 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5028 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6260,Z1105,Z1105⟩,⟨Z2189,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2189,Z2189⟩,Z3460⟩,⟨⟨Z289,(R (R Z5309 u63 63) u127 127),Z289,Z289⟩,⟨Z1359,Z6432,Z1359,Z1359⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7513,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3830⟩,⟨⟨Z512,(R (R Z5697 u63 63) u127 127),Z512,Z512⟩,⟨(R u29 Z1505 29),(R Z6610 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u60 Z2633 60),Z4206⟩,⟨⟨(R Z720 u80 80),(R (R Z6042 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u44 Z1820 44),(R Z7010 u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z4744 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5111,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1149,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1149,Z1149⟩,⟨(R u44 Z2253 44),(R (R Z7438 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3531⟩,⟨⟨Z328,(R Z5474 u106 106),Z328,Z328⟩,⟨Z1411,(R Z6472 u88 88),Z1411,Z1411⟩,⟨(R u113 Z2512 113),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3990 u8 8)⟩,⟨⟨Z547,(R Z5770 u106 106),Z547,Z547⟩,⟨(R u29 Z1564 29),Z6680,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2757,Z4384⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1836 44),Z7086,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u60 Z3061 60),(R Z4809 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z967 84),Z6160,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z7291 u64 64),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,Z3318⟩,⟨⟨(R u84 Z179 84),(R Z5173 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6358,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u109 Z2324 109),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3633⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5567 u106 106),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1453 84),(R (R Z6538 u98 98) u104 104),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2549 113),(R (R Z7733 u98 98) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4062⟩,⟨⟨(R u44 Z575 44),(R (R Z5859 u63 63) u127 127),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1654 u88 88),Z6809,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2843,Z4574⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4990 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6224,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2044,(R (R Z7398 u16 16) u80 80),Z2044,Z2044⟩,Z3375⟩,⟨⟨Z255,(R (R Z5257 u63 63) u127 127),Z255,Z255⟩,⟨Z1342,(R Z6402 u88 88),Z1342,Z1342⟩,⟨(R u109 Z2359 109),Z7492,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3759⟩,⟨⟨Z488,(R Z5633 u106 106),Z488,Z488⟩,⟨(R u93 Z1492 93),Z6578,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),(R (R Z7817 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4155⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6010,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1765,(R (R Z6932 u16 16) u80 80),Z1765,Z1765⟩,(R (R Z2892 u88 88) u104 104),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5042,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z6272,Z1114,Z1114⟩,⟨Z2235,(R (R Z7419 u16 16) u80 80),Z2235,Z2235⟩,Z3467⟩,⟨⟨Z294,Z5433,Z294,Z294⟩,⟨Z1370,Z6442,Z1370,Z1370⟩,⟨(R (R Z2485 u80 80) u104 104),Z7533,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3868⟩,⟨⟨Z524,(R (R Z5716 u63 63) u127 127),Z524,Z524⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6618 u104 104),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u84 Z2667 84),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R Z747 u16 16),(R Z6054 u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1824,(R (R Z7068 u16 16) u80 80),Z1824,Z1824⟩,Z2999,(R Z4758 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5123,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R (R (R Z6312 u16 16) u80 80) u98 98),Z1160,Z1160⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R (R Z7444 u16 16) u80 80) u98 98),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3547⟩,⟨⟨Z332,(R (R Z5480 u63 63) u127 127),Z332,Z332⟩,⟨(R u60 Z1417 60),(R Z6484 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2516 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z4002 u8 8)⟩,⟨⟨Z554,(R (R Z5785 u63 63) u127 127),Z554,Z554⟩,⟨(R u93 Z1581 93),(R Z6706 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2773,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R Z907 u20 20),Z6114,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7129 u98 98) u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u60 (R u44 Z3068 44) 60),(R Z4820 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R (R Z6174 u16 16) u80 80),Z988,Z988⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z7302 u16 16) u80 80),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,Z3323⟩,⟨⟨(R u84 Z184 84),Z5183,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1286 93),Z6368,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2329,(R (R Z7476 u16 16) u80 80),Z2329,Z2329⟩,Z3642⟩,⟨⟨(R u65 Z434 65),(R (R Z5580 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),(R Z6550 u98 98),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2555 113),(R (R Z7743 u98 98) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4100⟩,⟨⟨(R u44 Z585 44),Z5976,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6828 u64 64) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2850,(R Z4595 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5005 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z6242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z7402 u16 16) u80 80),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3422⟩,⟨⟨Z276,(R Z5270 u106 106),Z276,Z276⟩,⟨Z1349,(R Z6412 u98 98),Z1349,Z1349⟩,⟨(R u45 Z2383 45),(R (R Z7502 u88 88) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3793⟩,⟨⟨Z499,(R (R Z5642 u63 63) u127 127),Z499,Z499⟩,⟨(R u93 Z1496 93),Z6588,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2605 113),(R Z7851 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4170⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6020,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 Z1796 103),(R (R Z6941 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2942,(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5053 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,Z6284,Z1127,Z1127⟩,⟨Z2241,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2241,Z2241⟩,Z3495⟩,⟨⟨Z298,Z5439,Z298,Z298⟩,⟨Z1394,(R Z6452 u88 88),Z1394,Z1394⟩,⟨(R u49 Z2491 49),(R (R Z7589 u98 98) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3876⟩,⟨⟨Z537,(R Z5733 u106 106),Z537,Z537⟩,⟨(R u93 Z1529 93),Z6654,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2682 49),Z4322⟩,⟨⟨(R Z773 u80 80),(R Z6070 u104 104),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1828,(R (R Z7077 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z3047 u124 124) u127 127),(R Z4775 u8 8)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5139,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1193,(R (R Z6326 u16 16) u80 80),Z1193,Z1193⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7449 u16 16) u80 80) u98 98),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3572⟩,⟨⟨(R u103 Z336 103),Z5495,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1425,Z6498,Z1425,Z1425⟩,⟨(R u113 Z2521 113),(R Z7695 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4016 u8 8)⟩,⟨⟨Z558,Z5802,Z558,Z558⟩,⟨(R u93 Z1593 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2782 u126 126),Z4454⟩,⟨⟨(R u84 Z922 84),Z6126,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z4839 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4927,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),Z6184,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7308 u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3339⟩,⟨⟨Z189,Z5216,Z189,Z189⟩,⟨(R u93 Z1299 93),Z6384,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3651⟩,⟨⟨Z466,Z5608,Z466,Z466⟩,⟨(R u93 Z1484 93),(R Z6558 u98 98),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7747 u64 64) u98 98) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z605,Z5988,Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6843 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2859,(R Z4649 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5015,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z6252,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z2150 44),(R (R Z7407 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3454⟩,⟨⟨Z285,(R Z5292 u106 106),Z285,Z285⟩,⟨Z1355,(R Z6420 u104 104),Z1355,Z1355⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7509 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3813⟩,⟨⟨(R Z508 u106 106),Z5666,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1501 29),(R Z6598 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2615 113),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R Z694 u16 16),(R Z6028 u64 64),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z1809 103),Z6956,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u60 Z2962 60),(R Z4737 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5090,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R (R Z6296 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3505⟩,⟨⟨Z317,Z5464,Z317,Z317⟩,⟨Z1407,(R Z6460 u88 88),Z1407,Z1407⟩,⟨(R u113 Z2508 113),(R (R Z7648 u88 88) u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3881⟩,⟨⟨Z543,(R Z5754 u106 106),Z543,Z543⟩,⟨Z1553,Z6664,Z1553,Z1553⟩,(R u62 Z2748 62),(R Z4341 u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6086,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1832 44),Z7082,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z3051 u127 127),(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5148,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1198 u88 88),(R (R Z6336 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2316 109),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3594⟩,⟨⟨(R u103 Z345 103),(R (R Z5505 u63 63) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1440,Z6512,Z1440,Z1440⟩,⟨(R u49 Z2525 49),(R Z7709 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4032 u8 8)⟩,⟨⟨Z562,(R (R Z5810 u63 63) u127 127),Z562,Z562⟩,⟨(R Z1628 u64 64),(R (R Z6779 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R Z2786 u126 126),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z927,Z6134,Z927,Z927⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u62 (R Z3183 u61 61) 62),(R (R Z4852 u8 8) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4864 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z959 u20 20),Z6154,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1940,Z7243,Z1940,Z1940⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R u84 Z175 84),Z5160,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1216,Z6352,Z1216,Z1216⟩,⟨(R u109 Z2321 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3619⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5537,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u84 Z1447 84),(R Z6532 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u49 Z2530 49),(R Z7726 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R (R Z4048 u8 8) u63 63) u127 127)⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1639,(R (R Z6788 u16 16) u80 80),Z1639,Z1639⟩,(R u103 Z2823 103),Z4554⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4974,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1031 84),(R Z6202 u104 104),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z2029 103),Z7316,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3357⟩,⟨⟨(R u65 Z232 65),Z5248,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,Z6394,Z1322,Z1322⟩,⟨(R u45 Z2338 45),(R Z7489 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3733⟩,⟨⟨Z478,Z5619,Z478,Z478⟩,⟨(R u93 Z1489 93),(R (R Z6568 u64 64) u98 98),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2588 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4138⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6000 u104 104),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1735,(R Z6860 u104 104),Z1735,Z1735⟩,(R (R Z2889 u88 88) u104 104),(R (R (R Z4670 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5036 u106 106),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1107,(R Z6262 u104 104),Z1107,Z1107⟩,⟨(R u44 Z2197 44),(R (R (R Z7413 u16 16) u80 80) u98 98),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3462⟩,⟨⟨Z290,Z5422,Z290,Z290⟩,⟨Z1360,Z6434,Z1360,Z1360⟩,⟨Z2435,(R Z7522 u98 98),Z2435,Z2435⟩,Z3854⟩,⟨⟨Z518,(R (R Z5701 u63 63) u127 127),Z518,Z518⟩,⟨(R u29 Z1506 29),(R Z6612 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2651 u20 20),Z4218⟩,⟨⟨(R Z721 u80 80),Z6046,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1821,(R Z7011 u104 104),Z1821,Z1821⟩,(R (R Z2996 u106 106) u124 124),(R (R (R Z4750 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5114 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R (R Z6306 u16 16) u80 80),Z1154,Z1154⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z7439 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3540⟩,⟨⟨Z329,Z5475,Z329,Z329⟩,⟨Z1413,(R Z6474 u88 88),Z1413,Z1413⟩,⟨(R u113 Z2513 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3994 u8 8)⟩,⟨⟨Z548,(R (R (R Z5773 u63 63) u106 106) u127 127),Z548,Z548⟩,⟨(R u29 Z1565 29),Z6690,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2763,Z4386⟩,⟨⟨Z883,Z6106,Z883,Z883⟩,⟨Z1837,Z7091,Z1837,Z1837⟩,(R u60 (R u44 Z3062 44) 60),(R (R (R Z4812 u8 8) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4885 u8 8) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),Z6162,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z7293 u16 16) u80 80),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,Z3319⟩,⟨⟨Z180,(R Z5174 u106 106),Z180,Z180⟩,⟨(R u29 Z1255 29),(R Z6362 u98 98),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3635⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5568 u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1456 84),(R (R Z6540 u98 98) u104 104),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2550 113),(R Z7736 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4070⟩,⟨⟨Z579,(R (R Z5865 u63 63) u127 127),Z579,Z579⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6819 u88 88) u98 98),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2844,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4997,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z6230 u64 64),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2047,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2047,Z2047⟩,Z3382⟩,⟨⟨Z267,(R Z5261 u106 106),Z267,Z267⟩,⟨Z1343,(R Z6404 u88 88),Z1343,Z1343⟩,⟨(R u109 Z2364 109),Z7498,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3762⟩,⟨⟨Z491,(R Z5634 u106 106),Z491,Z491⟩,⟨(R u93 Z1493 93),Z6580,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2602 113),Z7834,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4156⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6012,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1788 u39 39),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2902 49),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5046 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1116,Z6276,Z1116,Z1116⟩,⟨(R Z2236 u108 108),(R (R Z7421 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3488⟩,⟨⟨Z295,Z5434,Z295,Z295⟩,⟨Z1380,Z6444,Z1380,Z1380⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7536,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3873⟩,⟨⟨Z531,(R Z5718 u106 106),Z531,Z531⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6620 u104 104),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u84 Z2670 84),Z4314⟩,⟨⟨(R Z748 u16 16),Z6058,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1825,(R (R Z7069 u16 16) u80 80),Z1825,Z1825⟩,(R u60 Z3009 60),(R (R Z4761 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5126 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1165,(R (R Z6314 u16 16) u80 80),Z1165,Z1165⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R (R (R Z7445 u16 16) u80 80) u98 98) u104 104),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3550⟩,⟨⟨(R u103 Z333 103),(R Z5489 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1419,(R Z6488 u88 88),Z1419,Z1419⟩,⟨(R u113 Z2517 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4006 u8 8)⟩,⟨⟨Z555,(R Z5797 u106 106),Z555,Z555⟩,⟨(R u93 Z1582 93),(R Z6710 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2776,Z4422⟩,⟨⟨Z908,Z6118,Z908,Z908⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7173 u16 16) u80 80),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u60 (R u44 Z3072 44) 60),(R (R (R Z4825 u8 8) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4900 u8 8) u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),Z6178,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z2016 103),(R (R Z7304 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3327⟩,⟨⟨Z185,(R (R Z5186 u63 63) u127 127),Z185,Z185⟩,⟨(R u93 Z1287 93),Z6378,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2330 45),(R (R Z7477 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3644⟩,⟨⟨Z455,Z5593,Z455,Z455⟩,⟨(R u29 Z1473 29),(R Z6552 u98 98),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2557 113),(R (R Z7744 u98 98) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4104⟩,⟨⟨Z593,Z5980,Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6837,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2852,Z4608⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5007,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z6244,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3427⟩,⟨⟨Z277,Z5271,Z277,Z277⟩,⟨Z1352,Z6414,Z1352,Z1352⟩,⟨(R u45 Z2386 45),(R Z7503 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3794⟩,⟨⟨Z502,(R (R Z5646 u63 63) u127 127),Z502,Z502⟩,⟨(R u93 Z1497 93),Z6590,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2612 113),Z4174⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6022,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1798 103),(R (R Z6943 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2946,(R (R Z4720 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5072 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z6288,Z1140,Z1140⟩,⟨(R u44 Z2243 44),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3496⟩,⟨⟨Z299,(R (R Z5442 u63 63) u127 127),Z299,Z299⟩,⟨Z1395,(R (R Z6454 u88 88) u98 98),Z1395,Z1395⟩,⟨(R u49 Z2497 49),(R Z7641 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3877⟩,⟨⟨Z539,(R (R (R Z5737 u63 63) u106 106) u127 127),Z539,Z539⟩,⟨(R u93 Z1531 93),Z6656,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2708 113),Z4330⟩,⟨⟨(R Z774 u80 80),(R Z6072 u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u44 Z1829 44),(R (R Z7078 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z3048 u124 124) u127 127),(R (R Z4777 u8 8) u106 106)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5141 u106 106),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z6328 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2313 109),(R (R (R Z7450 u16 16) u80 80) u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3575⟩,⟨⟨(R u103 Z341 103),(R (R Z5498 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u60 Z1426 60),Z6500,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2522,(R Z7697 u104 104),Z2522,Z2522⟩,(R (R Z4023 u8 8) u106 106)⟩,⟨⟨Z559,Z5803,Z559,Z559⟩,⟨(R Z1604 u127 127),(R (R Z6764 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2783,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u84 Z923 84),Z6128,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4840 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4936 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1024 84),Z6190,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7309,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3351⟩,⟨⟨Z194,Z5223,Z194,Z194⟩,⟨Z1307,Z6386,Z1307,Z1307⟩,⟨(R u45 Z2334 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3689⟩,⟨⟨Z471,(R Z5610 u106 106),Z471,Z471⟩,⟨(R u93 Z1485 93),(R Z6560 u98 98),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2577 49),(R Z7771 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R Z612 u80 80),(R Z5990 u98 98),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6845 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2867,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5016,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z6254 u98 98),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z2151 44),(R (R Z7408 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3455⟩,⟨⟨Z286,(R (R (R Z5297 u63 63) u106 106) u127 127),Z286,Z286⟩,⟨Z1356,Z6426,Z1356,Z1356⟩,⟨(R u109 Z2412 109),(R Z7510 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3821⟩,⟨⟨(R Z509 u106 106),(R (R Z5671 u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1502 29),(R Z6600 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2616 113),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R Z695 u16 16),Z6030,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1815,(R (R Z6974 u88 88) u104 104),Z1815,Z1815⟩,(R u62 Z2965 62),(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5093,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),(R (R Z6298 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3506⟩,⟨⟨(R Z321 u8 8),(R Z5466 u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1408,(R (R Z6462 u88 88) u104 104),Z1408,Z1408⟩,⟨(R u113 Z2509 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3974 u8 8)⟩,⟨⟨Z544,Z5757,Z544,Z544⟩,⟨(R u29 Z1554 29),Z6668,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u62 Z2749 62),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6088,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1833 44),(R Z7083 u88 88),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u60 Z3054 60),(R Z4803 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z5150 u106 106),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z6338 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2317 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3613⟩,⟨⟨(R u103 Z346 103),Z5516,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u84 Z1441 84),Z6518,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2526 49),(R Z7710 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z4034 u8 8)⟩,⟨⟨Z563,(R (R Z5813 u63 63) u127 127),Z563,Z563⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6782 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2787,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z934,(R Z6138 u104 104),Z934,Z934⟩,⟨(R u109 Z1917 109),(R (R Z7200 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z3310,(R (R (R Z4858 u8 8) u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4867 u8 8) u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z960 u20 20),Z6156,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1943,Z7283,Z1943,Z1943⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u84 Z177 84),Z5161,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z6354 u88 88),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2322 109),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3620⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5550 u63 63) u127 127),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u84 Z1450 84),(R Z6534 u98 98),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2531 49),Z7730,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4050⟩,⟨⟨Z573,(R (R (R Z5849 u63 63) u106 106) u127 127),Z573,Z573⟩,⟨Z1645,(R (R Z6790 u16 16) u80 80),Z1645,Z1645⟩,(R Z2835 u127 127),Z4556⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4978 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),Z6210,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2041,Z7323,Z2041,Z2041⟩,Z3359⟩,⟨⟨Z244,(R Z5251 u106 106),Z244,Z244⟩,⟨Z1327,Z6396,Z1327,Z1327⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7490,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3756⟩,⟨⟨Z483,Z5620,Z483,Z483⟩,⟨(R u93 Z1490 93),(R Z6570 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),(R Z7809 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4150⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6006,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1736,Z6874,Z1736,Z1736⟩,(R (R Z2890 u88 88) u104 104),(R (R (R Z4671 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5037 u106 106),Z88,Z88⟩,⟨Z1108,(R Z6264 u104 104),Z1108,Z1108⟩,⟨(R u44 Z2198 44),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3463⟩,⟨⟨Z291,Z5426,Z291,Z291⟩,⟨Z1368,Z6438,Z1368,Z1368⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7528 u98 98),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3861⟩,⟨⟨Z519,(R (R Z5704 u63 63) u127 127),Z519,Z519⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6614 u104 104),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u84 Z2661 84),(R Z4226 u106 106)⟩,⟨⟨Z724,Z6048,Z724,Z724⟩,⟨Z1822,(R (R Z7053 u16 16) u80 80),Z1822,Z1822⟩,(R (R Z2997 u106 106) u126 126),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5118,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z6308 u16 16) u80 80),Z1155,Z1155⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z7441 u16 16) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3545⟩,⟨⟨(R u103 Z330 103),Z5476,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1414,(R Z6480 u88 88),Z1414,Z1414⟩,⟨(R u113 Z2514 113),(R Z7683 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3996 u8 8)⟩,⟨⟨Z550,(R (R Z5778 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1567 29),Z6694,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2764,Z4388⟩,⟨⟨(R Z904 u20 20),Z6108,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u44 Z1838 44),Z7092,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u60 (R u44 Z3066 44) 60),(R Z4816 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4888 u8 8) u63 63) u106 106) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z6164,Z979,Z979⟩,⟨(R Z1974 u104 104),(R (R Z7294 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3320⟩,⟨⟨(R u84 Z181 84),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1278,(R Z6364 u98 98),Z1278,Z1278⟩,⟨(R u109 Z2326 109),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3639⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1462 u124 124),(R Z6546 u98 98),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2552 113),(R Z7738 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4084⟩,⟨⟨(R u44 Z580 44),Z5954,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6821 u88 88) u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2846,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5001 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z6234 u16 16) u80 80),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z7400 u16 16) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3385⟩,⟨⟨(R Z270 u8 8),Z5262,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1347,Z6408,Z1347,Z1347⟩,⟨(R (R Z2381 u106 106) u126 126),Z7499,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3763⟩,⟨⟨Z496,(R (R (R Z5637 u63 63) u106 106) u127 127),Z496,Z496⟩,⟨(R u93 Z1494 93),Z6582,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2603 113),Z7840,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4162 u106 106)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6016,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1789,(R (R (R Z6936 u16 16) u80 80) u98 98),Z1789,Z1789⟩,(R u113 Z2921 113),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5047,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1119,Z6280,Z1119,Z1119⟩,⟨(R Z2237 u108 108),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3489⟩,⟨⟨Z296,(R Z5436 u106 106),Z296,Z296⟩,⟨Z1382,(R Z6446 u64 64),Z1382,Z1382⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7537,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3874⟩,⟨⟨Z535,Z5720,Z535,Z535⟩,⟨(R u93 Z1527 93),(R Z6624 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u84 Z2673 84),Z4316⟩,⟨⟨(R Z771 u80 80),(R Z6062 u98 98),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u44 Z1826 44),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z3041,(R (R (R Z4767 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5133,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z6316 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3553⟩,⟨⟨Z334,(R Z5490 u106 106),Z334,Z334⟩,⟨(R u60 Z1420 60),(R Z6494 u98 98),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2518 113),(R Z7688 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4013 u8 8)⟩,⟨⟨Z556,(R Z5798 u106 106),Z556,Z556⟩,⟨(R u93 Z1590 93),(R Z6712 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2779,Z4430⟩,⟨⟨(R u84 Z920 84),(R Z6122 u88 88),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7188 u16 16) u80 80),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4831 u8 8) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4916,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1018 84),Z6180,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u103 Z2021 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3328⟩,⟨⟨(R u84 Z186 84),(R (R Z5189 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1292 93),Z6380,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2331 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3645⟩,⟨⟨Z459,(R (R Z5597 u63 63) u127 127),Z459,Z459⟩,⟨(R u29 Z1474 29),(R Z6554 u98 98),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2574 u98 98),(R (R Z7745 u98 98) u104 104),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z4106⟩,⟨⟨Z594,(R Z5982 u88 88),Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6840 u98 98) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2853,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5011 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R Z6246 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2122 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3451⟩,⟨⟨Z282,(R (R Z5276 u63 63) u127 127),Z282,Z282⟩,⟨Z1353,Z6416,Z1353,Z1353⟩,⟨(R u45 Z2395 45),(R Z7507 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3799⟩,⟨⟨Z506,(R (R Z5649 u63 63) u127 127),Z506,Z506⟩,⟨(R u93 Z1498 93),Z6594,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2613 113),Z4176⟩,⟨⟨Z671,Z6024,Z671,Z671⟩,⟨Z1800,(R (R Z6944 u16 16) u80 80),Z1800,Z1800⟩,(R u62 (R u60 Z2958 60) 62),(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5088,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R Z6290 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3498⟩,⟨⟨Z300,Z5445,Z300,Z300⟩,⟨Z1396,(R (R Z6456 u88 88) u98 98),Z1396,Z1396⟩,⟨(R u113 Z2506 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3878⟩,⟨⟨Z541,(R (R Z5742 u63 63) u127 127),Z541,Z541⟩,⟨(R u93 Z1532 93),Z6658,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2731,Z4334⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6078,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,(R (R Z7080 u16 16) u80 80),Z1830,Z1830⟩,(R Z3049 u124 124),(R (R (R Z4783 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5143,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1196 u88 88),(R (R Z6330 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2314 109),(R (R (R Z7451 u16 16) u80 80) u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨(R u103 Z342 103),Z5499,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1429 60),(R Z6502 u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u49 Z2523 49),Z7703,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z4024 u8 8) u106 106)⟩,⟨⟨Z560,(R (R Z5806 u63 63) u127 127),Z560,Z560⟩,⟨Z1606,Z6766,Z1606,Z1606⟩,(R Z2784 u126 126),Z4476⟩,⟨⟨(R u84 Z924 84),(R Z6130 u98 98),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1906 109),(R (R Z7197 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4842 u8 8) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4957,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1025 84),(R Z6194 u98 98),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z7310 u98 98),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3352⟩,⟨⟨(R u1 Z195 1),(R Z5228 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z6388,Z1315,Z1315⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7486 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3691⟩,⟨⟨Z472,Z5613,Z472,Z472⟩,⟨(R u93 Z1486 93),(R Z6562 u98 98),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2578 49),(R Z7773 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4130⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5992 u98 98),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1723,Z6851,Z1723,Z1723⟩,Z2868,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5020 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),(R Z6256 u98 98),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z2152 44),(R (R Z7409 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3456⟩,⟨⟨Z287,(R (R Z5302 u63 63) u127 127),Z287,Z287⟩,⟨Z1357,Z6428,Z1357,Z1357⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7511 u64 64) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3823⟩,⟨⟨(R Z510 u106 106),(R (R Z5679 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1503 29),(R Z6606 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2617 113),Z4194⟩,⟨⟨Z696,Z6034,Z696,Z696⟩,⟨Z1818,(R Z6979 u88 88),Z1818,Z1818⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4741 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5098,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R (R Z6300 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2251 44),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3527⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5469,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1409,(R (R Z6464 u88 88) u104 104),Z1409,Z1409⟩,⟨(R u113 Z2510 113),(R (R Z7662 u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3975 u8 8)⟩,⟨⟨Z545,(R (R Z5760 u63 63) u127 127),Z545,Z545⟩,⟨(R u29 Z1555 29),Z6674,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2750,Z4370⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6090,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,Z7084,Z1834,Z1834⟩,(R u60 (R u44 Z3055 44) 60),(R Z4804 u8 8)⟩⟩,⟨⟨⟨Z172,(R (R Z5156 u63 63) u127 127),Z172,Z172⟩,⟨Z1203,(R (R Z6340 u16 16) u80 80),Z1203,Z1203⟩,⟨(R u109 Z2318 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3614⟩,⟨⟨Z347,Z5526,Z347,Z347⟩,⟨Z1442,Z6520,Z1442,Z1442⟩,⟨(R u49 Z2527 49),Z7720,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z4036 u8 8)⟩,⟨⟨Z564,(R Z5838 u106 106),Z564,Z564⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z6783 u16 16) u80 80) u98 98),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R Z2810 u39 39),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z936,(R Z6140 u104 104),Z936,Z936⟩,⟨Z1924,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z4859 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20020 ok20020)
