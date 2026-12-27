import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033983072) (lf 57349) (lf 57349)) (node (lf 7315169293) (lf 100067638165556) (lf 7315169293) (lf 7315169293)) (node (lf 1728595) (lf 138003206422598) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 9003056034351061729318) (lf 2007157) (lf 2007157))) (node (node (lf 1946296333) (lf 7084360455804573614104) (lf 1946296333) (lf 1946296333)) (node (lf 6936804533563976614036) (lf 963886874261880904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778315) (lf 127552879132686) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 8707755023276515573828) (lf 3408153) (lf 3408153))) (node (node (lf 117108257235091) (lf 8855446047466539712540) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 1130538755930636302) (lf 1548459) (lf 1548459)) (node (lf 843843) (lf 114360215797796) (lf 843843) (lf 843843)) (lf 3375437)) (node (node (lf 1279072873654468620) (lf 100060793061416) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 47834058006599) (lf 891802890870751259) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582820) (lf 134155988795496) (lf 131957033582820) (lf 131957033582820)) (lf 79169938022416))) (node (node (node (lf 1409392645) (lf 783705503087001616) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 116560312827956) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 1130533264412213352) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805995245751) (lf 936857579513495600) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43433863553039) (lf 123155503644696) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015777091751) (lf 14227767374) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 140747018207246) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 9076897070334237114436) (lf 3178789) (lf 3178789))) (node (node (lf 7822230220957683957892) (lf 95668115193886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 738675561106538518) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 13959299120) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 999903581552459918) (lf 123151745384488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302231115) (lf 936839992360697894) (lf 5302231115) (lf 5302231115)) (node (lf 131957302051044) (lf 9002758795676143108132) (lf 131957302051044) (lf 131957302051044)) (lf 1008893184392585246))) (node (node (node (lf 1543626759) (lf 100065222246416) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688721) (lf 12214452278) (lf 62125695688721) (lf 62125695688721)) (node (lf 12617996332616565440534) (lf 6051171644292049518604) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056427) (lf 1071984262045827120) (lf 2056427) (lf 2056427))) (node (node (lf 783713206245908614) (lf 783712102304301084) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655861) (lf 1130493675819008012) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 9002947938064399990804) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 9076897071433748742214) (lf 3375413) (lf 3375413))) (node (node (lf 118208171532435) (lf 86866653675550) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047669808) (lf 16845668388) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 108864805060676) (lf 16443547845) (lf 16443547845)) (lf 3539297)) (node (node (lf 1026919682161262724) (lf 819750794927980590) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 52232238784527) (lf 16846094384) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129856946281) (lf 8560181053094384680996) (lf 62129856946281) (lf 62129856946281)) (lf 13087703092))) (node (node (node (lf 10268844167) (lf 116557896908816) (lf 10268844167) (lf 10268844167)) (node (lf 1482805) (lf 1008911876090347584) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 936825693676109836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 9076689898154307928120) (lf 3260675) (lf 3260675))) (node (node (lf 5570207763) (lf 85767007830044) (lf 5570207763) (lf 5570207763)) (node (lf 101717107974297) (lf 1130485979371716622) (lf 101717107974297) (lf 101717107974297)) (node (lf 193520556802128) (lf 8560027923010472411158) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522881) (lf 1099005866923688040) (lf 3522881) (lf 3522881))) (node (node (lf 12416393367) (lf 864786790262095912) (lf 12416393367) (lf 12416393367)) (node (lf 1614019) (lf 15570526312) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 17181491270) (lf 15638257863) (lf 15638257863)) (lf 3277175)) (node (node (lf 57727649128487) (lf 11677564974) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395977) (lf 1130537659237564472) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 7231952430489609371686) (lf 141303419363561) (lf 141303419363561)) (lf 13086867532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702640709391581200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139264657915916) (lf 8265006135112823734324) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 14295916691) (lf 1130531063778312272) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 882806686598234160) (lf 7852433461) (lf 7852433461))) (node (node (lf 81000833945388945089052676) (lf 100065759117336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857884217955877012) (lf 15033172040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 738668407435853838) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 8707800059272789360708) (lf 3375389) (lf 3375389))) (node (node (lf 86321931657349) (lf 819741997224230942) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 1130493676355878932) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 130852890460196) (lf 1925349) (lf 1925349)) (lf 3539277)) (node (node (lf 990895282651873428) (lf 1080963973643681832) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821735768159698950) (lf 1044925283906158628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 135255768875116) (lf 7449976939) (lf 7449976939)) (lf 1008913528579162128))) (node (node (node (lf 4630814725) (lf 7084333429808762830864) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 123157382692916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 140754334580840) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 118761215098928) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 81605370723245044590043142) (lf 7822131141761518780444) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135801968418983) (lf 16107044942) (lf 135801968418983) (lf 135801968418983)) (node (lf 794717) (lf 1071975468100337678) (lf 794717) (lf 794717)) (node (lf 3211559) (lf 9002947965552190685254) (lf 3211559) (lf 3211559))) (node (node (lf 47830836387863) (lf 7822230222052832739358) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362592303) (lf 1130504671606538262) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 15972810800) (lf 7047258149) (lf 7047258149)) (lf 3359067)) (node (node (lf 352291) (lf 131948912164904) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 1130531060959739942) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1062939679261065252) (lf 1957999) (lf 1957999)) (lf 10939334696))) (node (node (node (lf 4764917767) (lf 8265006115321614434320) (lf 4764917767) (lf 4764917767)) (node (lf 4362477585) (lf 8265105215404137693238) (lf 4362477585) (lf 4362477585)) (node (lf 122610110881991) (lf 108861046964236) (lf 122610110881991) (lf 122610110881991)) (node (lf 25502253148) (lf 140753326932016) (lf 25502253148) (lf 25502253148))) (node (node (lf 44531361898509) (lf 8264952078723155656732) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655833) (lf 137998104920076) (lf 3825655833) (lf 3825655833)) (node (lf 6376054863) (lf 10066722838) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 1071975472529522768) (lf 3359031) (lf 3359031))) (node (node (lf 118209782210711) (lf 1008893184392658974) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926222979120) (lf 2056240) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 100067235512366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100948774286038799349235726) (lf 138004547862576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856913457) (lf 1062968270321975332) (lf 62129856913457) (lf 62129856913457)) (lf 105558351282211))) (node (node (node (lf 9664774276) (lf 702645109585575960) (lf 9664774276) (lf 9664774276)) (node (lf 64325255864341) (lf 116561118134336) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764505) (lf 1107962482066325516) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 9002947957855609290808) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 954848888547278876) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 85221681004558) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709890961617) (lf 8560172038198548529174) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227973) (lf 1108016364713328750) (lf 3227973) (lf 3227973))) (node (node (lf 119309428007061) (lf 1008901980485435432) (lf 119309428007061) (lf 119309428007061)) (node (lf 1613893) (lf 16846274670) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 130855843250256) (lf 16040911015) (lf 16040911015)) (lf 3539321)) (node (node (lf 57728185999397) (lf 1080959575597367342) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843418129) (lf 1130512371275055172) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 1153022670817132582) (lf 132507057856721) (lf 132507057856721)) (lf 622659)))) (node (node (node (node (lf 1597573) (lf 8264843985735028801552) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 1080962874132201524) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 1130537660848177232) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615604) (lf 1062950674377408560) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 702640716170477700) (lf 1080947480969412632) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424767508503) (lf 639052) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 8560027918612425900046) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 1062968272469459012) (lf 3490077) (lf 3490077))) (node (node (lf 117108257235077) (lf 86866653413406) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466523) (lf 936833944576983060) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 11140464678) (lf 1925351) (lf 1925351)) (lf 3178833)) (node (node (lf 10551816850382935736334) (lf 963875879145439272) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1035945575395639430) (lf 1130534359360454692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 135256305746036) (lf 16040943787) (lf 16040943787)) (lf 85767007789084))) (node (node (node (lf 1613957) (lf 7822203192758487072784) (lf 1613957) (lf 1613957)) (node (lf 4362477615) (lf 8265006136212335362102) (lf 4362477615) (lf 4362477615)) (node (lf 8117540287063797563540) (lf 1130537662861443182) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913337) (lf 1107999865461932080) (lf 7986913337) (lf 7986913337))) (node (node (lf 96216999387271) (lf 85766739132444) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925158) (lf 131955623329876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 114359142055956) (lf 6241820701) (lf 6241820701)) (node (lf 3375401) (lf 1071975471858434118) (lf 3375401) (lf 3375401))) (node (node (lf 100615582834835) (lf 8264961087021922041886) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243487) (lf 936833944711200790) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 107764488110136) (lf 6778560549) (lf 6778560549)) (lf 3490139)) (node (node (lf 1400995) (lf 14227767336) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 1130538757541249062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192090799) (lf 8560118002699601379364) (lf 132507192090799) (lf 132507192090799)) (lf 1335336))) (node (node (node (lf 1368199) (lf 79170072281104) (lf 1368199) (lf 1368199)) (node (lf 62126769446953) (lf 12885491776) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441649815) (lf 129751768203276) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248944320) (lf 140753863868464) (lf 17248944320) (lf 17248944320))) (node (node (lf 10035389090457605750796) (lf 8855256896282189807644) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638497305) (lf 891797947766325260) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101321375) (lf 14496743446) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 8781695128555888640080) (lf 3391803) (lf 3391803))) (node (node (lf 7896026202252887867526) (lf 10603839518) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231151800) (lf 16845930564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 17181474884) (lf 7047274535) (lf 7047274535)) (lf 3309935)) (node (node (lf 819750800901554310) (lf 8855301942174068244526) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412365) (lf 17181925424) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 9003056033251550101540) (lf 62129722499121) (lf 62129722499121)) (lf 13086851144))) (node (node (node (lf 1138699) (lf 86871619387416) (lf 1138699) (lf 1138699)) (node (lf 11363716797751741415444) (lf 131954281152576) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1008925627905638552) (lf 140751985016844) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3383707) (lf 1108004267937939512) (lf 3383707) (lf 3383707))) (node (node (lf 29139004497941) (lf 1080949679992717340) (lf 29139004497941) (lf 29139004497941)) (node (lf 516147) (lf 891797947900542990) (lf 516147) (lf 516147)) (node (lf 9445746397716005191888) (lf 1098997066401480726) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162439) (lf 8781713156148537688168) (lf 3162439) (lf 3162439))) (node (node (lf 253979) (lf 864790088797028392) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 2097403) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 15571026024) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 11745452171) (lf 116559910174766) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 1130531062973005892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731837136) (lf 972891879862042662) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 639043)))) (node (node (node (node (lf 1597575) (lf 711647911062257680) (lf 1597575) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 12080218164) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726246480931749908) (lf 138004548747372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 118760409694256) (lf 2023543) (lf 2023543))) (node (node (lf 85771571798148) (lf 8265096191712208519192) (lf 85771571798148) (lf 85771571798148)) (node (lf 93696104703966975552176150) (lf 1080987063388209228) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 1153012773601722382) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 8707908145663846449220) (lf 3440927) (lf 3440927))) (node (node (lf 117110136348821) (lf 6641611579735509680158) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 1130534358286712852) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 135251071254566) (lf 1990891) (lf 1990891)) (lf 3391829)) (node (node (lf 86441664369572064459407374) (lf 5235081256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874311) (lf 137999849750566) (lf 57729796874311) (lf 57729796874311)) (node (lf 925805) (lf 6789149506826970382372) (lf 925805) (lf 925805)) (lf 810734798842003486))) (node (node (node (lf 11074183301) (lf 7084360451406527102992) (lf 11074183301) (lf 11074183301)) (node (lf 26941189333009) (lf 12214403126) (lf 26941189333009) (lf 26941189333009)) (node (lf 9003002018649834291348) (lf 1130538762775740532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716105818168) (lf 134154915053616) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 6420178585566483398790) (lf 1080949679992406044) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653868811560468630) (lf 698136016963354636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 7305649324896429572116) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 9003056051943247773766) (lf 3506477) (lf 3506477))) (node (node (lf 118208171548823) (lf 7822284265248361283614) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292335) (lf 1071941933532561430) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445)) (lf 3440993)) (node (node (lf 88255274414891845003001860) (lf 15033172008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114897932) (lf 108862053597232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957436268718) (lf 972885282657959972) (lf 131957436268718) (lf 131957436268718)) (lf 98961147322420))) (node (node (node (lf 13355835527) (lf 1080943082922934288) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 1008911876090331200) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 738667307924226060) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 8781532985775163473976) (lf 3162371) (lf 3162371))) (node (node (lf 14026940557) (lf 7822284264148849655836) (lf 14026940557) (lf 14026940557)) (node (lf 4362543145) (lf 1062934733606715404) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457348688) (lf 6125057705276382412822) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408193) (lf 1153051260938453072) (lf 3408193) (lf 3408193))) (node (node (lf 153935386189846) (lf 117658348077086) (lf 153935386189846) (lf 153935386189846)) (node (lf 565315) (lf 16846028880) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 129755660517446) (lf 7986798663) (lf 7986798663)) (lf 3457393)) (node (node (lf 26940786663461) (lf 1080959575597318190) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434569) (lf 138003206307896) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 118758396264486) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 116561319460936))) (node (node (node (lf 13624254603) (lf 1008889885857480728) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 622664) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866671256) (lf 107761669537806) (lf 123159866671256) (lf 123159866671256)) (node (lf 3375377) (lf 1153049060304551992) (lf 3375377) (lf 3375377))) (node (node (lf 46732801187861) (lf 116558702215196) (lf 46732801187861) (lf 46732801187861)) (node (lf 352283) (lf 1130533258372415502) (lf 352283) (lf 352283)) (node (lf 1153045214564909264) (lf 11006246948) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3342663) (lf 1153055660595642472) (lf 3342663) (lf 3342663))) (node (node (lf 1269899) (lf 1008905279020367912) (lf 1269899) (lf 1269899)) (node (lf 116561454579844) (lf 137999715532836) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047028777) (lf 16510550134) (lf 7047028777) (lf 7047028777)) (lf 3506557)) (node (node (lf 7315218469) (lf 123156980039726) (lf 7315218469) (lf 7315218469)) (node (lf 132506252353681) (lf 1130538759554515012) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 1071975469710950438) (lf 16577896691) (lf 16577896691)) (lf 14227767363))))) (node (node (node (node (node (lf 90117) (lf 16107044931) (lf 90117) (lf 90117)) (node (lf 1351106279309082636) (lf 864790089602433076) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 5839167571) (lf 1130531063107223622) (lf 5839167571) (lf 5839167571)) (node (lf 958579) (lf 1153049059096592422) (lf 958579) (lf 958579))) (node (node (lf 42333143965709) (lf 810731500642664472) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759972) (lf 14227767368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287955020955674) (lf 130851414065166) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3424537) (lf 9002902928456405270596) (lf 3424537) (lf 3424537))) (node (node (lf 99516339626131) (lf 123155772080156) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 140754333843470) (lf 1548443) (lf 1548443)) (node (lf 942147) (lf 14496858148) (lf 942147) (lf 942147)) (lf 3440973)) (node (node (lf 10478164980977407000588) (lf 954863182198259752) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98530627489893313900199942) (lf 891802896575283236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638249700) (lf 135255500439656) (lf 15638249700) (lf 15638249700)) (lf 79170072240144))) (node (node (node (lf 4630618117) (lf 864770297587630096) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 8265105214304626065460) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 1130534363923857512) (lf 134704470319253) (lf 134704470319253)) (node (lf 135805189939383) (lf 118760543928368) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 43433863667727) (lf 131951596797976) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 1008923970718318670) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 972885281181564942) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 972891882009526342) (lf 3195173) (lf 3195173))) (node (node (lf 7822230220957885309060) (lf 810734799177547806) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105565801316508) (lf 747682760361295894) (lf 105565801316508) (lf 105565801316508)) (node (lf 7315726437) (lf 1769520) (lf 7315726437) (lf 7315726437)) (lf 3424599)) (node (node (lf 8191210140077751713934) (lf 131948912148520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128656485138570) (lf 1130517866820010022) (lf 128656485138570) (lf 128656485138570)) (node (lf 16108069098) (lf 828752495148138532) (lf 16108069098) (lf 16108069098)) (lf 10603749406))) (node (node (node (lf 2617368583) (lf 864770298393133072) (lf 2617368583) (lf 2617368583)) (node (lf 4362477609) (lf 7896161326730020814902) (lf 4362477609) (lf 4362477609)) (node (lf 12618104422856248672278) (lf 90169349013516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208914994790492) (lf 1099005860212703280) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 783713206178758790) (lf 95667980976156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558553) (lf 747682759690207244) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 1098997066267262996) (lf 6510338135) (lf 6510338135)) (node (lf 3391797) (lf 1153056757825585222) (lf 3391797) (lf 3391797))) (node (node (lf 118209782145171) (lf 10603790366) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047669808) (lf 11141341222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547813) (lf 114362363281476) (lf 16443547813) (lf 16443547813)) (lf 3162467)) (node (node (lf 1368103) (lf 7822239238048180518958) (lf 1368103) (lf 1368103)) (node (lf 61028331806735) (lf 127553751547952) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946257) (lf 9002902910864219226148) (lf 62129856946257) (lf 62129856946257)) (lf 954863182198366262))) (node (node (node (lf 10268844165) (lf 117657408552976) (lf 10268844165) (lf 10268844165)) (node (lf 29140480991253) (lf 12885540928) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061472918) (lf 118756651433996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326211) (lf 1153030368606601272) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 954848888547246108) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719513) (lf 10403037198) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025179345) (lf 1044917583901753366) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 1108013066178445416) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 95662343831592) (lf 14563877015) (lf 14563877015)) (node (lf 1630403) (lf 16846225512) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 14497218640) (lf 15638257831) (lf 15638257831)) (lf 3424633)) (node (node (lf 57728185999399) (lf 954858784151945262) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843418185) (lf 1130538758749208632) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 7305739406784581795878) (lf 132507192074449) (lf 132507192074449)) (lf 116553870311491)))) (node (node (node (node (lf 1106053) (lf 6420169578360718196752) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1062963868517138459) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 936849882931986480) (lf 7852433461) (lf 7852433461))) (node (node (lf 86321394720907) (lf 105563317338136) (lf 86321394720907) (lf 86321394720907)) (node (lf 9002857885867424645268) (lf 16107044936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 6789140487533087719438) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 9002947964452679057476) (lf 3391773) (lf 3391773))) (node (node (lf 99516339658901) (lf 864777994169024542) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 1130494775867523092) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 134151425392676) (lf 1990885) (lf 1990885)) (lf 3359055)) (node (node (lf 990895282651873420) (lf 12214255656) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 126458200121538) (lf 1130531060825522212) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040960235) (lf 17181802604) (lf 16040960235) (lf 16040960235)) (lf 1080943082922860560))) (node (node (node (lf 1155205) (lf 783705504831881232) (lf 1155205) (lf 1155205)) (node (lf 1071961176664227982) (lf 131953475846196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 1130534364192292972) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 1044949469739221040) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87420906365067) (lf 86871887822876) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322663) (lf 8855401042256591503444) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 1153052356020912142) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 1153035867104346182) (lf 3227943) (lf 3227943))) (node (node (lf 47832447000599) (lf 8264952079822667284510) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592287) (lf 882790749182656534) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 16375513136) (lf 7315693637) (lf 7315693637)) (lf 3391835)) (node (node (lf 417827) (lf 639016) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 1130533259983028262) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856700463) (lf 1071946878650023972) (lf 62129856700463) (lf 62129856700463)) (lf 13086818344))) (node (node (node (lf 4765048839) (lf 8855301925681393827856) (lf 4765048839) (lf 4765048839)) (node (lf 7583834161) (lf 117659958689846) (lf 7583834161) (lf 7583834161)) (node (lf 135804653084887) (lf 114358605185036) (lf 135804653084887) (lf 135804653084887)) (node (lf 208914994790492) (lf 1108016358136594480) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 44533509398543) (lf 98966515908636) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953542185) (lf 1130504670935449612) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 107762206408726) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 1098997070293794896) (lf 3424567) (lf 3424567))) (node (node (lf 118209782145159) (lf 10603823134) (lf 118209782145159) (lf 118209782145159)) (node (lf 141300197728441) (lf 12349300792) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 130855037943876) (lf 7449944167) (lf 7449944167)) (lf 3260777)) (node (node (lf 88859811120685952352403462) (lf 864786791067549742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644900102929465358) (lf 138004682096688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856716849) (lf 1098997067341004836) (lf 62129856716849) (lf 62129856716849)) (lf 1008911876090257472))) (node (node (node (lf 10201645188) (lf 8264843990133075312664) (lf 10201645188) (lf 10201645188)) (node (lf 64324987297813) (lf 117660629778496) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 972885281047347212) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 9076734934150581715000) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 1008892084881031196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717040857240) (lf 137998239137806) (lf 101717040857240) (lf 101717040857240)) (node (lf 141302345474265) (lf 9002893895968383074326) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260741) (lf 1108019663248212084) (lf 3260741) (lf 3260741))) (node (node (lf 14564139161) (lf 1080959575597105192) (lf 14564139161) (lf 14564139161)) (node (lf 46734412161093) (lf 16846323828) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 134154378182736) (lf 16577781959) (lf 16577781959)) (lf 3187075)) (node (node (lf 57728186064937) (lf 11677581358) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750363153) (lf 936856485035114564) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347153) (lf 972885282792177702) (lf 141303419347153) (lf 141303419347153)) (lf 1597516)))) (node (node (node (node (lf 1138823) (lf 85771570872336) (lf 1138823) (lf 1138823)) (node (lf 25841409253391) (lf 12080185396) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262509879364) (lf 1130538760359821392) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 134706416484532) (lf 1098979471933243440) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 79174300680324) (lf 10201137176) (lf 79174300680324) (lf 79174300680324)) (node (lf 30239992635415) (lf 1008922871206674508) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 9002749776382260445198) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 1098997069488488516) (lf 3522845) (lf 3522845))) (node (node (lf 117110136316053) (lf 1008893184392364062) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056371) (lf 1130517865612050452) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 101166210285606) (lf 1990887) (lf 1990887)) (lf 3211601)) (node (node (lf 10551960965571011592206) (lf 1008911876090232872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575395639430) (lf 1130537657895387172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 17181868148) (lf 1941613) (lf 1941613)) (lf 1080949679992627228))) (node (node (node (lf 10000375941) (lf 8264925050528321617936) (lf 10000375941) (lf 10000375941)) (node (lf 3288719377) (lf 105565330604086) (lf 3288719377) (lf 3288719377)) (node (lf 9003002018649834406036) (lf 1130538762373087342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986815033) (lf 127557845188656) (lf 7986815033) (lf 7986815033))) (node (node (lf 96217938927759) (lf 85767007567900) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925142) (lf 123159664394326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761933) (lf 14496727060) (lf 761933) (lf 761933)) (node (lf 3457321) (lf 1098997069622706246) (lf 3457321) (lf 3457321))) (node (node (lf 118207768879251) (lf 100066161770526) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953575607) (lf 1044920335768289302) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 108863999754296) (lf 15906709733) (lf 15906709733)) (lf 3318163)) (node (node (lf 1466531) (lf 1080981565829988392) (lf 1466531) (lf 1466531)) (node (lf 100344827885064449117683724) (lf 140754334040102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058031) (lf 8707691955289546227748) (lf 132507192058031) (lf 132507192058031)) (lf 107214061273134))) (node (node (node (lf 1630343) (lf 9664266256) (lf 1630343) (lf 1630343)) (node (lf 62126769446929) (lf 105558351380544) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415255) (lf 134149814779916) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248813248) (lf 140753998102576) (lf 17248813248) (lf 17248813248))) (node (node (lf 9731956877) (lf 100066027552796) (lf 9731956877) (lf 9731956877)) (node (lf 3825639465) (lf 936833944040112140) (lf 3825639465) (lf 3825639465)) (node (lf 14967038111) (lf 127553416003606) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 9003056057440805912656) (lf 3506491) (lf 3506491))) (node (node (lf 1253401) (lf 8265096195010743402526) (lf 1253401) (lf 1253401)) (node (lf 140750441922748) (lf 13288824902) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 114362497499206) (lf 7986864231) (lf 7986864231)) (lf 3342703)) (node (node (lf 1035923583015338118) (lf 105564793733166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 1130511270958104632) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 9003074047650059616292) (lf 62129454063665) (lf 62129454063665)) (lf 10939383880))) (node (node (node (lf 1006739467) (lf 810731499300388888) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 5235114056) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008925627905638552) (lf 90169483231246) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244301) (lf 140751985377336) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 10469621788) (lf 46731190542357) (lf 46731190542357)) (node (lf 516139) (lf 1130512367651176462) (lf 516139) (lf 516139)) (node (lf 1013431976714764496) (lf 1108004265656238102) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211591) (lf 1153051262549065832) (lf 3211591) (lf 3211591))) (node (node (lf 1286299) (lf 98960878764072) (lf 1286299) (lf 1286299)) (node (lf 97926681115943859833552900) (lf 747687708499165220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161865) (lf 15839461484) (lf 7584161865) (lf 7584161865)) (lf 3416479)) (node (node (lf 15772016811) (lf 8265105211006091182126) (lf 15772016811) (lf 15772016811)) (node (lf 101553901283135817486237712) (lf 1130533261996294212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153054011731804368) (lf 8560226090190170095654) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1597518)))) (node (node (node (node (lf 1204363) (lf 7822131135164449013776) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 1008905279020580916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308438262509764628) (lf 138004682965102) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986896983) (lf 1044942872669356080) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 8855392002071987912728) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 15033172044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 828740400520232974) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 9003056050843736145988) (lf 3473695) (lf 3473695))) (node (node (lf 7822122132367603810436) (lf 7084333437505344225310) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150015983770) (lf 1130537656821645332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 17181229094) (lf 1925315) (lf 1925315)) (lf 3424597)) (node (node (lf 855771350710796430) (lf 117653516124200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729796874309) (lf 1130504672680280102) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194637) (lf 7305658340891777351716) (lf 7584194637) (lf 7584194637)) (lf 86866519416862))) (node (node (node (lf 13221666949) (lf 8264952072126085890064) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688745) (lf 1008906378532192310) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 140754334679156) (lf 1761367) (lf 1761367)) (node (lf 206716105719864) (lf 135254426697776) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 711647915559436422) (lf 10469310492) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1515577) (lf 10403020812) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1044916484390125588) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 9076843028238220197958) (lf 3522861) (lf 3522861))) (node (node (lf 100615582834823) (lf 8265006123018195828766) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819292319) (lf 1130534358420930582) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 134152767569976) (lf 16443613413) (lf 16443613413)) (lf 3473761)) (node (node (lf 98967120789636) (lf 16107044904) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535523139599) (lf 138001997414448) (lf 44535523139599) (lf 44535523139599)) (node (lf 131957436235950) (lf 8560172045895129923620) (lf 131957436235950) (lf 131957436235950)) (lf 1008905279020490804))) (node (node (node (lf 11208417415) (lf 9664299024) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 12885524544) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7305649320498383061004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 9002893914660080746552) (lf 3187075) (lf 3187075))) (node (node (lf 114358941237388) (lf 7896071240443822080028) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362543129) (lf 1130533258238197772) (lf 4362543129) (lf 4362543129)) (node (lf 193520556818524) (lf 738672805482364950) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440961) (lf 9076897076931306881104) (lf 3440961) (lf 3440961))) (node (node (lf 153935386189844) (lf 123155906297886) (lf 153935386189844) (lf 153935386189844)) (node (lf 581699) (lf 1769499) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 130855172161606) (lf 6912794663) (lf 6912794663)) (lf 3482023)) (node (node (lf 31338833174565) (lf 11677532206) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523123217) (lf 1130531062167699512) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107241) (lf 1044926379994775590) (lf 132507192107241) (lf 132507192107241)) (lf 589891))) (node (node (node (lf 13624270987) (lf 1080947480969150488) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 117653516173384) (lf 134702859460773) (lf 134702859460773)) (node (lf 778333) (lf 108861181181966) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 1153055657374416952) (lf 3408145) (lf 3408145))) (node (node (lf 83418980840614172431630340) (lf 8265105201110486532124) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1414164371210584090) (lf 1071941932995690510) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1153045214430691536) (lf 101166076067876) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375433) (lf 1153056760107286632) (lf 3375433) (lf 3375433))) (node (node (lf 1286173) (lf 1080962874132037672) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 1130504672546062372) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807456308923179341512744) (lf 2097368) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539325)) (node (node (lf 3288637453) (lf 131953073193006) (lf 3288637453) (lf 3288637453)) (node (lf 16107962577) (lf 140754334285892) (lf 16107962577) (lf 16107962577)) (node (lf 16443662547) (lf 1098997067475222566) (lf 16443662547) (lf 16443662547)) (lf 14228676692))))) (node (node (node (node (node (lf 155653) (lf 83572547584016) (lf 155653) (lf 155653)) (node (lf 1351139265060618276) (lf 864790089736650804) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 14430150867) (lf 1130533262130511942) (lf 14430150867) (lf 14430150867)) (node (lf 958549) (lf 1153052357631524902) (lf 958549) (lf 958549))) (node (node (lf 5167521805) (lf 8264952076524132401176) (lf 5167521805) (lf 5167521805)) (node (lf 9002857885867424759956) (lf 14362001480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 134149948997646) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 9076689904751377694788) (lf 3490073) (lf 3490073))) (node (node (lf 117108525670547) (lf 131951865233436) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 698140415546802196) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 127554355527716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357)) (node (node (lf 846763051944411276) (lf 963870381587218472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 1130512369127571492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16108036326) (lf 17181769832) (lf 16108036326) (lf 16108036326)) (lf 954842291477438480))) (node (node (node (lf 2483200005) (lf 954842291477217296) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 117659824472116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237829) (lf 1130537662458789992) (lf 121510599237829) (lf 121510599237829)) (node (lf 135805928259798) (lf 1044943972181000240) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 81604190059559036492267526) (lf 7084261378811794538524) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669479) (lf 14362001486) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 972891878251429902) (lf 6510321749) (lf 6510321749)) (node (lf 3326245) (lf 8707800060372300988486) (lf 3326245) (lf 3326245))) (node (node (lf 1237015) (lf 810734799445983262) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1130494776001740822) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 15570108464) (lf 7852597349) (lf 7852597349)) (lf 3473751)) (node (node (lf 303139) (lf 622632) (lf 303139) (lf 303139)) (node (lf 44535388921925) (lf 138003206160422) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906717924) (lf 118758262046756) (lf 15906717924) (lf 15906717924)) (lf 95668450738216))) (node (node (node (lf 4764852231) (lf 864770298527350800) (lf 4764852231) (lf 4764852231)) (node (lf 3288670225) (lf 8855392018564662329398) (lf 3288670225) (lf 3288670225)) (node (lf 119311441748167) (lf 9395634188) (lf 119311441748167) (lf 119311441748167)) (node (lf 25502318700) (lf 140753058463792) (lf 25502318700) (lf 25502318700))) (node (node (lf 1187857) (lf 7084360458003596869660) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 1130494775330652172) (lf 4362543159) (lf 4362543159)) (node (lf 6510338127) (lf 1153055654958497812) (lf 6510338127) (lf 6510338127)) (node (lf 3424565) (lf 1044953874765250640) (lf 3424565) (lf 3424565))) (node (node (lf 100615985488007) (lf 954849988058906654) (lf 100615985488007) (lf 100615985488007)) (node (lf 175926223028280) (lf 16845684774) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 14497120324) (lf 15369543845) (lf 15369543845)) (lf 3309923)) (node (node (lf 30239724216359) (lf 7896026214343152943150) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197523471) (lf 138004279394352) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946225) (lf 9076689887159191650340) (lf 62129856946225) (lf 62129856946225)) (lf 12214362166))) (node (node (node (lf 83572548485252) (lf 123154966773776) (lf 83572548485252) (lf 83572548485252)) (node (lf 31339638464533) (lf 7896161332227578953792) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1044912086343614476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 8560226100085774745656) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 1080949679992668188) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703129) (lf 16845488142) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345490649) (lf 7231952421693516349462) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178821) (lf 140753059381352) (lf 3178821) (lf 3178821))) (node (node (lf 12416393365) (lf 95662746484776) (lf 12416393365) (lf 12416393365)) (node (lf 1663171) (lf 15838961772) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 127557308317776) (lf 16577847527) (lf 16577847527)) (lf 3449251)) (node (node (lf 31339370061861) (lf 963865983540903982) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388905489) (lf 140754334187576) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363537) (lf 8560118003799113007142) (lf 141303419363537) (lf 141303419363537)) (lf 123151745384515)))) (node (node (node (node (lf 1138821) (lf 7084252365015470014480) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 98961281581108) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1130533262801600592) (lf 14430134419) (lf 14430134419)) (node (lf 134705544077493) (lf 118759604289584) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86321394720901) (lf 83568118792216) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 123151745400908) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 7231862345302922264590) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 1153035866970128452) (lf 3440925) (lf 3440925))) (node (node (lf 117108525703317) (lf 86866250760222) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 137998641790996) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 135250937036836) (lf 1876163) (lf 1876163)) (lf 3408207)) (node (node (lf 8117414155484147122316) (lf 105558217064488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117661100425350) (lf 1062939682415673380) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726091) (lf 135255903092846) (lf 15906726091) (lf 15906726091)) (lf 9664225296))) (node (node (node (lf 1220741) (lf 783705505100316688) (lf 1220741) (lf 1220741)) (node (lf 8781505959233624260750) (lf 864791189114060854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 1130537662727225452) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805122822326) (lf 1062963868517138480) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 96216999387275) (lf 810733698323644444) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968320663) (lf 117661971955796) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 90169885884436) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1044953874094161990) (lf 3309863) (lf 3309863))) (node (node (lf 47832447049751) (lf 98966650126366) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1130511268676403222) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 16509747248) (lf 7852564549) (lf 7852564549)) (lf 3440987)) (node (node (lf 1351843) (lf 1008922871206674472) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 1130534359494672422) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076637231) (lf 1098968476816900132) (lf 61030076637231) (lf 61030076637231)) (lf 13086851112))) (node (node (node (lf 1171591) (lf 105562780467216) (lf 1171591) (lf 1171591)) (node (lf 7583703057) (lf 123157516910646) (lf 7583703057) (lf 7583703057)) (node (lf 122610110881943) (lf 14496661516) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419248833) (lf 140753461166128) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 44533509398541) (lf 7822239228152575868956) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953542169) (lf 882790748511567884) (lf 35737953542169) (lf 35737953542169)) (node (lf 6375989279) (lf 108861718052886) (lf 6375989279) (lf 6375989279)) (node (lf 3522871) (lf 1108004269548552272) (lf 3522871) (lf 3522871))) (node (node (lf 6715326495144419672198) (lf 954849988058923038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115624304824) (lf 13153894427) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 134153572876356) (lf 7986815079) (lf 7986815079)) (lf 3244399)) (node (node (lf 100617059360903) (lf 7822284274044454305838) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 138005084799024) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 140751985213476) (lf 62129722695761) (lf 62129722695761)) (lf 12885450816))) (node (node (node (lf 10201727110) (lf 85772107743256) (lf 10201727110) (lf 10201727110)) (node (lf 11363716797751741530148) (lf 8855446067257749012544) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622493337) (lf 972891878117212172) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 1044953873154637880) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 10469605404) (lf 1220629) (lf 1220629)) (node (lf 105565532897432) (lf 1130504671069667342) (lf 105565532897432) (lf 105565532897432)) (node (lf 141302345474257) (lf 9076734915458884042774) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293509) (lf 140753864687732) (lf 3293509) (lf 3293509))) (node (node (lf 972878684850667668) (lf 11677319208) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115943860034904130) (lf 16846340214) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 135253889826896) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 10920940896786848227366) (lf 7896161322331974303790) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 62127843385361) (lf 1130517868833275972) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419314385) (lf 9002893904764476096550) (lf 141303419314385) (lf 141303419314385)) (lf 123151745400899)))) (node (node (node (node (lf 1204359) (lf 711647908646338576) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 1008905279020564532) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544200348022960848916) (lf 140754334384208) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1103514964915290292) (lf 140749836845104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 85771571798154) (lf 10201169944) (lf 85771571798154) (lf 85771571798154)) (node (lf 65424633159703) (lf 14227767372) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 9076536752677232869390) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 1108004268743245892) (lf 3359007) (lf 3359007))) (node (node (lf 99516339626117) (lf 1080950779504033822) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 138003206012948) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 127554489745446) (lf 1892547) (lf 1892547)) (lf 3244369)) (node (node (lf 10551960982613777399830) (lf 12885426216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453701) (lf 1130538757407031332) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 17181884534) (lf 7315742797) (lf 7315742797)) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 8855220860888101011472) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 100060658991158) (lf 7583703087) (lf 7583703087)) (node (lf 9002984002601856041108) (lf 140754334629998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852597305) (lf 129756868476976) (lf 7852597305) (lf 7852597305))) (node (node (lf 96217938911371) (lf 954848888546983964) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076626847213796245654) (lf 131955757547606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 127553281785876) (lf 6241755165) (lf 6241755165)) (node (lf 3391789) (lf 1108004268877463622) (lf 3391789) (lf 3391789))) (node (node (lf 87421443301511) (lf 864777994974527518) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953575599) (lf 1130531059885998102) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 114361557975096) (lf 16443580645) (lf 16443580645)) (lf 3375457)) (node (node (lf 1351717) (lf 14362001448) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 138001057775664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436268774) (lf 9002839860469435924516) (lf 131957436268774) (lf 131957436268774)) (lf 1008901980485607470))) (node (node (node (lf 10134610055) (lf 954842291477512208) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 954868679756578880) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 135249326424076) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303352131776) (lf 7305793459875714990136) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 114908697059469) (lf 864776895462899740) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639449) (lf 1130517865075179532) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 135249997512726) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1153049061915164752) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 116558836432926) (lf 31337759301653) (lf 31337759301653)) (node (lf 140750441922744) (lf 16845946950) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 14497136710) (lf 7449927751) (lf 7449927751)) (lf 3375473)) (node (node (lf 1035927981061849222) (lf 95662612480046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523155985) (lf 1130512370469748792) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510795824) (lf 1153055656032239652) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 5235081283))) (node (node (node (lf 9597722763) (lf 864774695634141208) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 116553870311496) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374647448) (lf 91268994875406) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162383) (lf 8707908139066776682552) (lf 3162383) (lf 3162383))) (node (node (lf 46732801155093) (lf 8265096193911231774748) (lf 46732801155093) (lf 46732801155093)) (node (lf 516123) (lf 1130517865209397262) (lf 516123) (lf 516123)) (node (lf 1153045214564942040) (lf 8707908120375079010326) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227975) (lf 9076870068527682142312) (lf 3227975) (lf 3227975))) (node (node (lf 1302683) (lf 98961147199528) (lf 1302683) (lf 1302683)) (node (lf 125908377182341) (lf 1130494776941264932) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584161833) (lf 15973679214) (lf 7584161833) (lf 7584161833)) (lf 3441021)) (node (node (lf 1053937981793255562) (lf 117659421818926) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901350691461298454544) (lf 1130534361507938372) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153054011597586640) (lf 9076734924254977064998) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 1008922871206674499)))) (node (node (node (node (lf 7158066364012550996100) (lf 8264852992934283558928) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 12080234548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 138005085618292) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 1098986069003108400) (lf 7986667575) (lf 7986667575))) (node (node (lf 25840603766799) (lf 116558433779736) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 16107044940) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 118756785651726) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 1153051260133146692) (lf 3490079) (lf 3490079))) (node (node (lf 7822230220957885309074) (lf 783713201815928862) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953559221) (lf 140754333892628) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 12348489776) (lf 1990851) (lf 1990851)) (lf 3539285)) (node (node (lf 999886538786652302) (lf 123151745351720) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12101532530700077023300) (lf 1130511269750145062) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 893005) (lf 972868789983297572) (lf 893005) (lf 893005)) (lf 86866653634590))) (node (node (node (lf 13221798021) (lf 98965710602256) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622097) (lf 12214435894) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 140754334695542) (lf 65426780905495) (lf 65426780905495)) (node (lf 206715971502136) (lf 17181638704) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 783705509597364358) (lf 6715398554930970476572) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737953558581) (lf 16845471756) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803997) (lf 1098959680723877908) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 1153049061244076102) (lf 3359023) (lf 3359023))) (node (node (lf 118209782161559) (lf 8855301933377975222302) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 1098963531296833558) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 135252279214136) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 125356406513826) (lf 8264952088618760306734) (lf 125356406513826) (lf 125356406513826)) (node (lf 61028331806791) (lf 114359611818032) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 9002893903664964468772) (lf 131407344877742) (lf 131407344877742)) (lf 1008913530995081268))) (node (node (node (lf 13355901063) (lf 9664315408) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 954868679756595264) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 972867688861040652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 1153029269094957112) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 8265006121918684200988) (lf 1543675923) (lf 1543675923)) (node (lf 3825541145) (lf 140754333827084) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457348688) (lf 7231862349700968775702) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 1062977069904658536) (lf 3473729) (lf 3473729))) (node (node (lf 10268893333) (lf 131951999451166) (lf 10268893333) (lf 10268893333)) (node (lf 614467) (lf 1769627) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 134153707094086) (lf 16040927463) (lf 16040927463)) (lf 3539313)) (node (node (lf 57727112241189) (lf 963865983540887598) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 1130533261190987832) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363565) (lf 1098969576328527910) (lf 141303419363565) (lf 141303419363565)) (lf 1597512))) (node (node (node (lf 7453250302387237781643) (lf 10200875032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 131948912164936) (lf 134702859460757) (lf 134702859460757)) (node (lf 761931) (lf 114358739402766) (lf 761931) (lf 761931)) (node (lf 3457297) (lf 1153056756886061112) (lf 3457297) (lf 3457297))) (node (node (lf 86321931657363) (lf 8855401011470265925660) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 1130534357884059662) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 107763145932836) (lf 843877) (lf 843877)) (node (lf 3408201) (lf 1153052362329145452) (lf 3408201) (lf 3408201))) (node (node (lf 51129237020685) (lf 12080021544) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 882795697320525860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582820) (lf 129757942218856) (lf 131957033582820) (lf 131957033582820)) (lf 3383707)) (node (node (lf 7315267621) (lf 819754093462863924) (lf 7315267621) (lf 7315267621)) (node (lf 15034097808) (lf 936857584546742342) (lf 15034097808) (lf 15034097808)) (node (lf 16577880275) (lf 1108004266729979942) (lf 16577880275) (lf 16577880275)) (lf 14362001475))))) (node (node (node (node (node (lf 155659) (lf 5829873768000938803216) (lf 155659) (lf 155659)) (node (lf 1351139265060618252) (lf 7822284277342989189172) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 16309199059) (lf 138003206504528) (lf 16309199059) (lf 16309199059)) (node (lf 958517) (lf 1153056755678101542) (lf 958517) (lf 958517))) (node (node (lf 5167620109) (lf 98966247473176) (lf 5167620109) (lf 5167620109)) (node (lf 9002839869819446395028) (lf 1080987063388209224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 135249460641806) (lf 1810643) (lf 1810643)) (node (lf 3522841) (lf 972891881875308612) (lf 3522841) (lf 3522841))) (node (node (lf 117110136283283) (lf 783713199668396062) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 9932333076) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 129753378816036) (lf 1892581) (lf 1892581)) (lf 3490125)) (node (node (lf 990878240020267148) (lf 1008906378532012072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 138003206144036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16108036324) (lf 134156257230956) (lf 16108036324) (lf 16108036324)) (lf 1008885487811190800))) (node (node (node (lf 4630683653) (lf 9664004112) (lf 4630683653) (lf 4630683653)) (node (lf 1071952929991475342) (lf 8855446060660679245876) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 1130538761970434152) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805928259766) (lf 140750776483888) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 81605370723237347941498886) (lf 711654508132024348) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802102669463) (lf 15033172046) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 1044953870336065550) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 8781587036667273412678) (lf 3162407) (lf 3162407))) (node (node (lf 30238650343447) (lf 810734799580200990) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592311) (lf 85222217875478) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 15838576688) (lf 7047258181) (lf 7047258181)) (lf 3490135)) (node (node (lf 319523) (lf 123151745400872) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 1044926383417786406) (lf 59928820162629) (lf 59928820162629)) (node (lf 16108069092) (lf 1044925280483147812) (lf 16108069092) (lf 16108069092)) (lf 4832165923))) (node (node (node (lf 2617434119) (lf 7822284257551779889168) (lf 2617434119) (lf 2617434119)) (node (lf 7583703081) (lf 116560447045686) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748119) (lf 107761535320076) (lf 119311441748119) (lf 119311441748119)) (node (lf 25502318684) (lf 1071986461069115440) (lf 25502318684) (lf 25502318684))) (node (node (lf 26939175854093) (lf 810733699665920028) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655849) (lf 85221546786828) (lf 3825655849) (lf 3825655849)) (node (lf 6510338079) (lf 90170020102166) (lf 6510338079) (lf 6510338079)) (node (lf 3522869) (lf 1062968273274765392) (lf 3522869) (lf 3522869))) (node (node (lf 118208171532423) (lf 963857187447865374) (lf 118208171532423) (lf 118208171532423)) (node (lf 175926223028272) (lf 1269808) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041038983332) (lf 127556503011396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178857)) (node (node (lf 88859811084653856798556166) (lf 8264961095818015064110) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465414) (lf 129752774836272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856913489) (lf 1044953871812460580) (lf 62129856913489) (lf 62129856913489)) (lf 105558217089088))) (node (node (node (lf 83572548485252) (lf 131951059927056) (lf 83572548485252) (lf 83572548485252)) (node (lf 64325255864357) (lf 8265096213702441074752) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509781) (lf 1071933684510490636) (lf 123709622509781) (lf 123709622509781)) (node (lf 3416479) (lf 8707800052675719594040) (lf 3416479) (lf 3416479))) (node (node (lf 14161191059) (lf 10469572636) (lf 14161191059) (lf 14161191059)) (node (lf 864792845495992472) (lf 1130494775464869902) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 141302345490641) (lf 7674674279463350894614) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195205) (lf 140753327816812) (lf 3195205) (lf 3195205))) (node (node (lf 14563877013) (lf 963865983540641832) (lf 14563877013) (lf 14563877013)) (node (lf 1728707) (lf 16846258284) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 129756331606096) (lf 16040911047) (lf 16040911047)) (lf 3506553)) (node (node (lf 57727649128485) (lf 1008901980485697582) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395921) (lf 891820488761327684) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 9076626837863919976486) (lf 141303419347177) (lf 141303419347177)) (lf 131954482479180)))) (node (node (node (node (lf 1204357) (lf 702640711941718032) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 954862082686779444) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 1130534362313244752) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 1044936275599491120) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 702640716170477700) (lf 954846689523990552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772698647) (lf 131948912164940) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 7305649321597894688782) (lf 1827027) (lf 1827027)) (node (lf 3473693) (lf 1044953873959944260) (lf 3473693) (lf 3473693))) (node (node (lf 99516071190661) (lf 86866519195678) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 1130504671472320532) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 17181212708) (lf 1876131) (lf 1876131)) (lf 3457359)) (node (node (lf 1302559) (lf 105558351282216) (lf 1302559) (lf 1302559)) (node (lf 126457193447558) (lf 1130533259848810532) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726059) (lf 17181818990) (lf 15906726059) (lf 15906726059)) (lf 10201096216))) (node (node (node (lf 1351813) (lf 783705505234534416) (lf 1351813) (lf 1351813)) (node (lf 3288719401) (lf 7822284278442500816950) (lf 3288719401) (lf 3288719401)) (node (lf 9003002018649834406084) (lf 140754334613612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913385) (lf 1071971067906097200) (lf 7986913385) (lf 7986913385))) (node (node (lf 87420906365063) (lf 864776894657396764) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010591510958326464662) (lf 123159530176596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 108861583835156) (lf 761941) (lf 761941)) (node (lf 3326247) (lf 1062968272603676742) (lf 3326247) (lf 3326247))) (node (node (lf 87421443301523) (lf 7084369466302363254814) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309023) (lf 891797948437413910) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 2097200) (lf 7852564517) (lf 7852564517)) (lf 3473755)) (node (node (lf 1368227) (lf 1080980466318344232) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 1130537658029604902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110620845065368920025317422) (lf 7305739405685070168100) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123158389325864))) (node (node (node (lf 1237127) (lf 79169938063376) (lf 1237127) (lf 1237127)) (node (lf 35737416572945) (lf 131953610063926) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804250415303) (lf 127552744914956) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248944352) (lf 1108019656671526960) (lf 17248944352) (lf 17248944352))) (node (node (lf 1225005488064806924) (lf 8264961085922410414108) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 4362543157) (lf 1130511268005314572) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 114359276273686) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 8707908152260916215888) (lf 3359035) (lf 3359035))) (node (node (lf 7895918115861830975622) (lf 1008893184392675358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1153027620231151800) (lf 13154607172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 135253084520516) (lf 7047274567) (lf 7047274567)) (lf 3285391)) (node (node (lf 127005875364007) (lf 8265006131814288850990) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523156041) (lf 138005219033136) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 8707908128071660404772) (lf 62129722695729) (lf 62129722695729)) (lf 10939367496))) (node (node (node (lf 10201727108) (lf 8264852997332330070040) (lf 10201727108) (lf 10201727108)) (node (lf 11363716797751741530132) (lf 123158187999296) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123159866687700) (lf 1062968268711362572) (lf 123159866687700) (lf 123159866687700)) (node (lf 3547567) (lf 1098997068683182136) (lf 3547567) (lf 3547567))) (node (node (lf 29139004465171) (lf 954848888547295260) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532881048) (lf 1130511268139532302) (lf 105565532881048) (lf 105565532881048)) (node (lf 141302345441489) (lf 1044953870872936470) (lf 141302345441489) (lf 141302345441489)) (node (lf 3342661) (lf 140753998905462) (lf 3342661) (lf 3342661))) (node (node (lf 237595) (lf 819754091852234792) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 2097307) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 17181573200) (lf 15503777959) (lf 15503777959)) (lf 3375485)) (node (node (lf 385067) (lf 8855392014166615818286) (lf 385067) (lf 385067)) (node (lf 62128917192721) (lf 138003206406212) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587536) (lf 9076689888258703278118) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 131954482479182)))) (node (node (node (node (lf 1335431) (lf 7084261372214724771856) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 1080962874132234292) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879316) (lf 138004280311912) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134705476960436) (lf 936856480001851440) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 85771370446980) (lf 10201186328) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730989123407855638) (lf 14362001484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 972868788506902542) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 140751985475652) (lf 3408159) (lf 3408159))) (node (node (lf 117108525670533) (lf 10603528222) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 1130531059751780372) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 130853024677926) (lf 1892515) (lf 1892515)) (lf 3375445)) (node (node (lf 10551960982613777399822) (lf 5100863528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259987013) (lf 91269867372582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194637) (lf 747687701318516772) (lf 7584194637) (lf 7584194637)) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 95667175669776) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622121) (lf 100060793208886) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 1108019656671526939) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825528) (lf 130856380121136) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 96217938911367) (lf 1008892084880736284) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651826838) (lf 131956428636256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761885) (lf 135249863294996) (lf 761885) (lf 761885)) (node (lf 3457325) (lf 8707908146763358076998) (lf 3457325) (lf 3457325))) (node (node (lf 100615985504407) (lf 864777995108745246) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953575583) (lf 1130533258909286422) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 14497022008) (lf 15638241477) (lf 15638241477)) (lf 3408225)) (node (node (lf 3557105701) (lf 1080987063388209192) (lf 3557105701) (lf 3557105701)) (node (lf 100344827939107644646129676) (lf 138001863180336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080995317913796782) (lf 7305793448880598712356) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 11677491246))) (node (node (node (lf 11208351879) (lf 1008885487811264528) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 963875879145537600) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 17181016076) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303352131776) (lf 7674728341350577111096) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14026940559) (lf 864776895597117468) (lf 14026940559) (lf 14026940559)) (node (lf 35737953443865) (lf 1130531059214909452) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457348688) (lf 17181098006) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 8781713142954398154832) (lf 3375425) (lf 3375425))) (node (node (lf 1261038683667218452) (lf 8265105202209998159902) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 140750441906360) (lf 13959913552) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 127556637229126) (lf 7449927719) (lf 7449927719)) (lf 3408241)) (node (node (lf 8486322024707295297670) (lf 95662746697774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 1130517868027969592) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 828753594659766310) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 13086867528))) (node (node (node (lf 11476770955) (lf 83567715876888) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 131948912148552) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866687640) (lf 9529851918) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326223) (lf 9003056044246666379320) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465157) (lf 8855392004271011168284) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 1130531059349127182) (lf 417835) (lf 417835)) (node (lf 1153045214564942032) (lf 91270471270436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293511) (lf 1153052362060709992) (lf 3293511) (lf 3293511))) (node (node (lf 1269907) (lf 954862082686615592) (lf 1269907) (lf 1269907)) (node (lf 125358554259650) (lf 90170355744804) (lf 125358554259650) (lf 125358554259650)) (node (lf 62129453998121) (lf 16376332404) (lf 62129453998121) (lf 62129453998121)) (lf 3473789)) (node (node (lf 3288686629) (lf 8855446057362144362542) (lf 3288686629) (lf 3288686629)) (node (lf 101553901350691461164236816) (lf 1130537660042870852) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986913395) (lf 1044953871946678310) (lf 7986913395) (lf 7986913395)) (lf 1080980466318344259)))) (node (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 8265096207105371308084) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771155) (lf 138005219836022) (lf 134704738771155) (lf 134704738771155)) (node (lf 13798700558169410289718) (lf 140750642249776) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 43432789811215) (lf 117657945423896) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107957911) (lf 1080980466318344270) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663131) (lf 1071934784022118414) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 1153052359644790852) (lf 3522847) (lf 3522847))) (node (node (lf 7822230218758660702340) (lf 8264925058224903012382) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953559197) (lf 16845553686) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 13153894448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 999903581552459926) (lf 589864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1477224663142154308) (lf 1130512369261789222) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131957302051044) (lf 8560036937906308562980) (lf 131957302051044) (lf 131957302051044)) (lf 954849988058832926))) (node (node (node (lf 1105927) (lf 8264961079325340647440) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 1008906378532208694) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672326) (lf 78074720927756) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056435) (lf 1062977062656868400) (lf 2056435) (lf 2056435))) (node (node (lf 783713206245908618) (lf 7084333436405832597532) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339772813337) (lf 738675560435449868) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160135106716) (lf 9002893894868871446548) (lf 123160135106716) (lf 123160135106716)) (node (lf 3506479) (lf 1153052359779008582) (lf 3506479) (lf 3506479))) (node (node (lf 100615985488019) (lf 105563719991326) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 11007123492) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 17181376568) (lf 15906676901) (lf 15906676901)) (lf 3514795)) (node (node (lf 125355399856260) (lf 98967723868206) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523106831) (lf 138002668585008) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 972886382169604132) (lf 1974385) (lf 1974385)) (lf 12080144436))) (node (node (node (lf 13356032135) (lf 8265096187314162008080) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 963875879145553984) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 828739301008605196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 7674737348549831868472) (lf 3219847) (lf 3219847))) (node (node (lf 3422724115) (lf 105563585773596) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719541) (lf 698140415144149006) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818512) (lf 7305649325995941199894) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506497) (lf 1071984269159415912) (lf 3506497) (lf 3506497))) (node (node (lf 101715094462613) (lf 819750793317302312) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 2056408) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 135253218738246) (lf 16577798375) (lf 16577798375)) (lf 3252619)) (node (node (lf 31339370061863) (lf 1008901980485681198) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 1130534360702631992) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 140748628820006) (lf 132507192107217) (lf 132507192107217)) (lf 5235114051))) (node (node (node (lf 1155085) (lf 95667712540696) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 639048) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 14496677902) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 972886384317087812) (lf 3277077) (lf 3277077))) (node (node (lf 99516071190675) (lf 117658213859356) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 1130537656418992142) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 108862657576996) (lf 827459) (lf 827459)) (node (lf 3539273) (lf 1153056760912593012) (lf 3539273) (lf 3539273))) (node (node (lf 1279072873654468628) (lf 100060390408232) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630279) (lf 1130511269615927332) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 130857453863016) (lf 131957033582820) (lf 131957033582820)) (lf 79169669586960)) (node (node (lf 7315267597) (lf 8264961099116549947444) (lf 7315267597) (lf 7315267597)) (node (lf 16107839632) (lf 1130517868967493702) (lf 16107839632) (lf 16107839632)) (node (lf 9224480056519836713138) (lf 140751985229862) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p24403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5740354435886a121c21c437d86c20df2805c4bd030d40261878222a00f0c0411150058b06142c312500386660abc17f834ca003158c7fc4ffb86c23fea7ffc5150a2e00727fec20b0179113622686f69ff700dc1bd42a985520aac18d41d5835e07527fcc5370b053fde10785ae9f130a940ea415f82be3e227fac3611fe917e62fc86249feb00ec1be4ff3834e156c0e44ff1801600642a0842906f93fbe37386f2889b1ccc3564447889a111c2504fed8de21d1a231c20f038d1186230848f08c51a7e02f869e9fd7101422f4fe98a8210a47cf45bb86c216ea7f3c1630723013c03542b78ad6014c1c842b5856a0c1c15b4fe580563f8e069862c9fc314d42c14c3f834a30fa0a6c00f001605327efc00b029d0e2e1b1838a851701641c7428785160bfc1434fdd8972133c2794f5f80be3d7a7edc13909a6117a7ecc10d097a10ca7ebc44f0715319e29b857c98cb0b2c30b4c61835a00d40dd48818656131c23e461785ba0b64440461398ca31842e38c668b4f185c28586128b47169c28485a29fab12cc0428f930b3a081c7e9c7770d6f1d6c35b4fd18ca213e235dc77b0eae0f7e37186ba87970f7c12683ca9f9f17e42a0861083430c0c17e84d103413f3619c82ae9f97038c0a74fc9810a23aa7e3c075017938be03a80b88c5b01d404946298c52144c3164e2d9c5a38bc2e08e2a89f704147e344f989f6121427c46cb8eca1b2a7e3c4bd1e013f163138625055a11727e1c2a708b9062e0b9818a9f831344279409180ea02422ffc17902e60242203c4070bfd3efe03a80ba9c1b38347194fbd8aba16d27ddc3350699005e00b851e9dd7156c1c2c35b070939c677586351ce13ee61ad804b070d3ede12c831a9cdb18c47364fb5835e15a428f4fb381b601b27d8c57b038e3ebe2dc87469f5b1bc43884fab8c5e2daa7d4c015003602ea7d3cbcd0c5e2f3a7d2c62f18252c6e5f0826516353e8e2098fa18eea1c6e3b2871a9f3f0d84018837c8bfb147c31f85fd09411a8600486a10ed61962448c329068521ee43d857911211d8e3ba86390cd319a43b1436f86b20dba378c76b0de134567cf8fa11a2a07646824fa183ce078467b4f9f99f234940ee8d109f3b013c03345fb8c7e17ea7cdc3590a4e0e6c1b745fb8bf6128261fc2650a5200940dc4099813203340638c7c813330fc0658c4a812b025400680988e870cec3a1447d88fa136a7ccc171065e049c0ca4f9782e20cc405181969f2b0ca41a34f938b3a1922788c4dd08fb0d1c1dcc73d0e7e1b7a0cfc175033d0ece1d9847d07710d5e25284d6824712cc2cb8f10823b110c044c7230d31001e08e800f024500160038005075202221aac1ad005e150c13b81c080df0d5c17e835480db01bc005806c8cbf00ec1bc465d8012197c32e4f9180f2024a1c9c05d07251a0e3b2868287270d8c22c856b0725383670686331c750dde29b83769f070ab47c14f8f84be0c6a7c6c3630ac20e427c5c25905613e260718150871b0d8c1c64f8786c206b401e801c9f0b14f41bb4afb95fa2bec250476d8a8a00f41bd46ed8e661bb2351c76d0d453e0e2fc862a871b11441c64f818ac23dd2072c0e506351a96227862a8ccb1994352407d82f201f27bfc07b01753df61b1838c9eeb0d8c1c7469f86c63dd2337c69f09ba19bc3a04f71860208a234acf710d293dee1e4866b0d353de62c585b49eef0f24385876e9eeb15bc1c74f738ada07520ebc1af03ad3dc63be87349edf045c082801c9edb0404088801c831312f40c44f6b86c60e4a7b4cf5d09b93d9e1b1856f07253d960d7856f03ad3d8e18f83528ce71d7c3394f5982e63d62385c77d0e151bae375867f8e9e19fa7b0c5f90c1d1b1e33786c68dcf1db43734f5f8ade075238fc77d0e3d1c3e34587368cd719ac38746b58ee61ad27aecf0d0e6d3d6e38f877d0edd1c9e39f87268e4719a43914f59863e062a7abc6e70eda1d227aac17502f202ea7a9c99f0aea39027a8c6c50eca1dd27a7c5350c223d36289857c9e97141c31345879ae218d469b45858b0a141c2c34f49836e33ea7a3c5130a3216d27a2c5070a1216d27a1c66d0ef13d062b286269e7f15d44cf4f3d8aba16123acc66b0eb13cee7868f309e730b94783422d85720c3c1164f37836206cc18d4f358c5e35c2799c04d00d2003405d4f31896e3cbe30386469e5b0c9c78d467d8baa0d12068c66b0cfa0342795c6d90d171dcc3454f298baa0d0a793c0b703413c9636c86c38ee61b0a791c36506ce1282790c403082d3c3e78785d88ee303b430084328eaf16641034755896e1664324467182de12dc0bf4667859e181c1a186450bab3c3436c43cb8b3217543aa87570ce2199c38587710c9211ec1e54f1f8642042c7804f1d8316061c190811e9e37095c14b4f19896e191a3a1c175026e067a353c5350af916ee2a0837c8b731dac35340c18b7214442dd40bf817e004c06046e18cde1b8232dc65b0e86141235ec77d0d793c5e071801c9e2b05d40d04f13880a10ca788c5d50c923c3e3ab8f0d8ee61dc2785c6d71e131df434a469d8e7e1a721e5c47d07953c1e18e834c9e0b0bcc1034691865205bc118834701021b7c0c0866d8cda1a4233dc68b0ee619ea781c4c509b906260b9810d03113c060b981888baf05c4263832b0329138611f85ab0bad137e270847b09bd) (q (ReplayFast.packedGroup 6 0x31644a042b798e63404002801f055a1d7c32c8d15056e316433f499b991215ea3afccdf077e1d7a33fc877133604a448642b790ee266c095897e82fb08340e3401f82fa340c68082b7045a085400f42b7a08a324482182b71fd232543178c9282fb19640be80510ce701ac0158fb282fb19640be82ad000a3404656867319ee01b406d8d01018a19fc67c8ff9206a157468380a91a1119ce10a8672995b0ab467f46d38abe160a32ccc731a0605ac0b382ad0da634046568cff077e32e42b18fe1050e196265ccd01077e33ec67b8f471e3932b60b58d0119fe0efc67d899918b63412647c19b06760cf40e84c8d863e3c02645c33703353226290837a98b707ac67c475f99b2010c66f8ce119b607843af4c598676066a4fec25b01d51b4e68089fd0da531062af900493fb27f463949c193ca04b44e049fd93fa059c68149fd855a00146808d0302d63fa4143817d2002331c67f8cad19f633dc68583bf051e09a44fe82b51703157c7fc4a75835e15a40ea801d141b0974075475b8eb636c46cc81e11b4521462088a748da70ab433fccff072a33f2339ccdf072a337232ecfef070d19665068cfb195a09a468544fd86f60de42a08432878313440ce43bb81ba0084039865c855b014c7be422d80a63e3210ac031042714dc1bd417d9a023c9c0298dbe81c32e0c5c284a081bf0ce411640059f8a00ac0028fb2814b0dbc27e8384800b029402780051f1a3f1401588511a01029602780051f1a3f14018800f1a0219fc0b1814f02a20cec8198f14803f323c1ca8c8c800b3f140158031003e003c0278d0120a2415462c814f02a201b482b8005055a0a8c0528c91191e31046468c8b0a9e3cb43738c890e92174c0f59048814b0efc6e08dc50c6636ba002c0c5031e00b40158031003e340463983bf07760f046e08b8118b636dc65c8d9b00e60d6479681a700861b9437486590cea19cc07080df000a02940be8213042a1b4a82bcfc51a0200c401590511a0229cc67e83a91885316682a8d011f8a00c4015905110a3018c62c885118e60efc67f4c5998b231ca828c04f20a1316606580c918b141560278f7ca0a73d5c8244faf9f5e4122828cf7d1b7736ec6e0839b1b6d413e8248527004e1d2437383709e4f3c9c680504d8a9e0e12825c043041a15440e350498a4e15ea823c5671ed541166488399191d410e648839b19190fd62a785d3070a3eb41fa4fc59fce340a7d8c44d1fe53d1e0ef8cf89e5b0ea47cd4f279efa36fa6ddc399072a36ea78ecc7319fe33dc67c80450ebf156c106875f1dd539b629e837a9b7f34141cc8cfe9b731df42c24da78bc216126cfc08b0039365e821855b041a1d7a632cf4720551df6326806e8ee70cec3b5c4d11e291d9625d81868ec336fc1cc8dc68ebf1be435781c68eb71d6c6d381df1b3d1d6e0f181eb1b2d1d3e2b481d28cff36fc1ca8db8801319fc00447458ada3f12054c04301511cfe0b98f1c8e7b15447d845878b0e35da399c33f18c91cc63178e6c82ff05bc0bf419182e206420cbc171032d06e60d281b8830305bc0c0418382de060a1b6c35906d90dce1ac83728e5f0af4796419982e206620cac1710329064e0b881928397069c0e5438786b60e1a0e3c1a7038d1b8e19e8f2687070d6c1c1438986b60e22366c6e30d991a4e37186928d0f1b8c34346d18e7e1b42383c73f0e791b5639f87068d0b1cfc34246638daa198a33bc6d50ced1bde39986f68e0b1d6c38246b38eb61aca362c7650d8919863b9866085f71dcc17d47298efa1ca2364c77d0d911cb63a787608e2b1d7c38a46598ed61962282c7450a09120e39684828e571cbc24147298e52120a368c73109051986395848285f71b4417d40098cc2002232cc6590011198e3318008a087156c02583bf0709402e0b9900aa01f01148074fdd88ce3f72820c16b00d93fce0258ff2856f0d8c15b428b86c60a2a203c63f080d3bae0258eea9f2f13347cb4c3f83d230fa32fc3610cbd0e3602e838c9f0b0d847c2437786c20dda075c17701d507d60d881f483a706bc0e943a386ca0e8a0c2c1730309061e0b98186831b05cc0c641c1835a07020dec1ad037906fe0d681be83a306bc0e8437986c20de20ddc1ad037506760ba819c834705d40d1419b82ea066a1bdc36106f50ab602d82ac9ecb017c7b2476d86c21db281fc40508b540f6097801ca07702ac00e46d389060bec36987309f6307847d8503980a640de2b38f749faf0d8c7eb50358a7a3fea819c4d108ed1b4e39f86d2a06301447c446af8daa1aba817c48708b540b614e831aa05715943124fb1834e083c2e48fb0a0533ebc2bd502780623f9a812c07b0179408e0328f73801a02f2156c1af055a3dca7c4c1af1f113f5e2b58fd68e331dcc38c43419e560d027b3c05f1ecd408607384a086e30d641b841c9834e0722231c1a708c5407e03c84a0a03b149c2a585c90af53e262b68f88a03715b431250198b16167a809c16520251d362b0838f86c6014c1c740a9841a156c0d3835b078a40643a687530ebe1b5437a86ab0cee0e240e5812d015140661e285890b8a16ba33ac76b0ce9405e3af874ca02b059c809c02d00d53fd629b842b1fe91b3e3be86cf05f5319e2b08c668bb714cc2c585db0b414046134841101f5403e2aa83c5070940360b3802d00cd3d7e0d78f5e8873) (ReplayFast.packedGroup 6 0x1c3e25591050e1e136a887c3dd098a4436255910522171c3c26e5109832e441e34a84daa1f311a487c510581020602881c4c7127d44062c683a2a1fb12cc83390cc9ea31b641a14615846243f2138cf5104e108ae28c8614844f08ac1848226a1ff043480550e38642438a7c9c4a71ed23e4a87ec1ef040d43ee20187288da31b4432450f9821a10c287bc3f90ca143d625d8f1ea1a3181c2cc86450eea1ddc36286b721a143ce267846b09e507de303859d219a199c3b787750d9e1b140fb46c18d921b02878c4a91e5d43be0f782331fa943b6305826ea1d7103407550e980ae074285fd0bf0ee9439e327806ea1cb16fc32750e382160612841c0ed2105438619a8f38a1bf12cc32450dd839a0baa86dc7631e311a7603f8208843b1a7410e50d98a7e06f234ec69d0d7d435e0e2821884c7098c0c150d59ea209b2869d0cd1e86060a83dc4b920f5434612381b7040a0bdc13650cf836e09b2866c59d0966192a865c4b31f2507de17b81f704d94326178826ca18f03b420a50c587420ed2861c4752183133c27b50bf8e36105a85ec1cd1f9942ee2d38eeca173180478c4c958666325285bc77b11f942d612c8284874b1ca438d83a5082542ce78481988da31b443bc471d9e52191a363c6c70e3942c63059092a0ef18e483b8646a15f0d0c856c5d50c9142ae82d83aea1530e841d750a784ae424a365c6cb0d31429623584f8a14715041bd50a189763c0284fc40901d542760e680b10445426e38e86c704e14266349871ca12f1b843b4509587f213e2849c26f0d8a1dd43235091880a1172841c601050941f627c83b387f20eca836c4cf08d613d282fc5750c6d41763028607141d2aae2578f2e953f13443a14a45867a41f24ecc0f102fd15f6299859f0a2215f243dcf0d1e5d0ece1e6908310f613bc27685a307662a72478c4af0c0a191a1d9c31d09660ecc4688f930eee1c14554859d09660e8482f43b38766062c780807f0cbe12cc2ce8f931d221ddc38283b5074229f41b58a9e87670ecc1d0905d15150ece54f88f10b3a0eca47ec6051e3123de1b480ed086121ee43d8a9c91a30464780487b91a212e42d1907b10f618a455a8a4f0b3a18746c448d191a213a483648e593de0dac4ec48d1953a420c18e88d101b2062a468c3cd10f6424425985a30b3a23441d98a45155618743148d88876712cc302864b0eee1c141da83b307420dac53e48d191e2021c1d088e511a223f447b836b099218741c08403075e10fc38f8700a1232ac484183cd063a133c27a846b153a18142ce8a8b15522a7455888a3074212b41b583af0e061c6c20d80ed01e63c04482508f8e36104a846c33506a5422e19a8228883f107c2505083a1062a72844c4bb1919420e5548a2b0b3a12cc1d083cd2106181c32587770e0a417e82f83b4a10f123c217508584ae1b3a841c59d09660f3425d831f031601fc1da87050eee181c325507b899e41ea83ad07507614206256808720ff03e40c1507d81661daa83dc46709e941e60598228a0ef19a43ba487b86661614831906d09de0d4c037831f05c621ea83ac7050d1d21ee43d8d84a0e715ac1c7505b8daa1de2508c543037925ee3ba86690c7921ee82d887b096628442bc897b20e222e2508ca1111ca41c6797906f81e21de4336817ea0db16142d18d7120b616746b9506b87461282834c59d1f26021c833c7770e0a0ed2340c68b0d01419654585791375418e19982df1e0d418601c81baa0bf021c482505d8b3a12cc7c987770e0a0ed41d7808706d623da82dca770af2268a82cc5390379415e25d8f5891e32a3c04388f0a0a712ec0c5505186660b8c1a84fcb82ba3f2a822c02f037d3c5e02a8f1688331ca438b8418a087134c0cf503b80b240da2c0c5e30b011d7e208875e8e9f015c3a75033863e0d32807c035037d3fbe7f78eea9f3b00e47ce4ffd89a63c527e2c0390a8609fc0e04fb38e4210fa7d7c03706f1115e22b8f6a8e5715143954fad86663ce2395c03d06f9112622484450941155e1da87050e55118e2ab84629f3b14e47cdc275038114be133852e9f1b14c41b7452f8a5e06e27c1c25905653d5e2b085829e8f15bc0e94f2d8ba60e642bd4f2782c63e7278ec36f1eae15ea66cc04d01a601d466c41c9805e3f9a023c047051e07226e2c543038136fe12c8339056536de242845e9b63141c7ba4133826603aa6d7c1e1041a258a6cdc04f02c201aa6ccc02f1a110fd61df83f49b2f123c27946658dde19940dc4d098a7206fa67fc545038133de027816100c9338601781ba99bf014c0344cdd806201a266dc2bb056a0a3c4c246598aa2196266cc55b009616e47fe81c69337153c1cc83850de21d1c4cd4cc781c640ec7e5474f84421d3a65cd053003d32b62b68f82992b0b8c1a64a818b1e2a021a7c333069d324e01183a90149324626d87138cc21cda052c3f30e261c4437386f10149101e2b681d284bf097c2034c8983e6147a639cfef201d3166288859e8b231644540c07703e929ee1d38f9a87e33bac7d683f0946f0c040c54941853e0542446c4b9086119ce0218d968cb3412c2e98fae800b001402886590ce519fe035802b01b50ade2088a80820f041c075401f80463cb2002cc73056e1964002801f198e34041df867f11191d7e2968370856f0adc1168cfe8cff29ec0958129146e))) (q (q (ReplayFast.packedGroup 6 0xa14141803921f303fc00e4f378c0a364a342c6850dbd0a4e12d801c843b3e5c198821c83230864149819099133cdc644831aa1bf28fc04f8930a1a31b64841cf0d11e1412e02b81d48c5b062c78080330c5940a679583489fff092473840998132311469080c918ed18ae28585070c553f5663b8fd513ce027c48f4fd5813a02844a74fcb8f663e627c6c19f1e2a015405e4f8780a207427aac09f099a065a588c4bd16213d1e04283d521891b562ce86d49e5b0c9c33e4f0f8996065a738d0cb1faa1dec17986e1068d39be092816c91a30c844684daf825a132c0ca4cb98b2e0fa47878cad8b2e437a649c4b722092ff63aa84b71e86441236ac085040d1ae636a86b897d7042c190818c97cf0c8478045b38b6216cc28f4bc3872a324a07dc0cb01f52ef60b991209773153c7964ba1873632e232cc39b0cb12e5e2a08f9e9707101487c4b7787a244725b2c2d321a12506074894082fb010c0be4b6180a62b325a5c0291f191d7e013875e88af159c22b4b47809e3f2a468c4bd11a12d0e2298cac967b07848254b39866e1daa599c3c50b8a155410885890b5d2cc6738862f0c6639ba371c1750dc52cbe18f818896570cdc8894b27896a448a1a0c4b50682448a591c4d108da13d2590c4b5068a3cac8914b119e02062c03a8f6e960b12dc3458f0d02fe420c78c4af1895e03cc0bf4ae98962441214dc4b505352b8e26184ab09b52b4e16d8348823b04740ca47d786420622010c073004200223e9c4cb025206523d4c23f11211e96268864d09ed199609b833b055d17fe25b81808537020c0c0429985360bc414c45db8992100c88a84408a7b00c4035449f809e038c0ae8150893709842d343f5a052071a1ddc04d09350c0e1818b5c861714c4014866486070c0c02987a5226d0c0e5908b650f4a17fc18181b1206a0c2c5a98b5707760efc2ed8ae2877705dc0bc87d30fae0072185cbe717fa0e5c5f543038bfe1e94590830316ca0c54185817500a2013411187a907762ff457883f517ce14f481a81bf093d0eee0268ae306062c842ff87a90616014418a804d0446013c01f817507ea0d6c1818b65072e0e645f58ba1166214f47cf9035034e412c2158ad30d520eec58847a98616014418a804d044605d45dc8bbd15d20e641fa45ff8f4a2c845828b65062a0c2c89a85ff0362014402682230f522d1c0288bc71b5e2d0a590cb0516c119963af826b0cc92c1658285848bff03642ff4b0596ca179c5b740178032005a56fc0f503712b46293836e86070c0c5b24abf806a2e0a2bfc5330afd29f62e38a7c938304f40b6491d82ba0192181c91d168601441818b47157e2b4248ec3031696077c5a34303860605ac5ae45db9eaa126e06981b0891b085c1e289c112390c0e18a830b091a126c1818b77009a0144029804f04462c8c5938adf165e07840ec820d16662c842ed8f9d06aa2ce410a8b05167a10dc1e28b2b13c710444f14b7783622dce015806a86070c0c3d2c00b005606c2188c17702f21e92181cb83024a0c0c185831100d601445b985330da6161415c85e706a60bb25b9cb7317862ddc5cb4b838a7e06fa59fc17301292b3606c802b00d12b0e01580969577016c15181d0957312dc32447b39e160d121fac99912c6028c486405f80be3d1a07dc39907e9002600480fa8f5706c45a38abb018e1ea60268ae28f4b1434287801c83631ecc89a913d22763e1c5a387ab035a06bc5b98acd0f5207ec89681af15860c2c0d88ab9041a1e923d4c517035a3dd45c187a88f571eac5a38b3f03f62aea59fc02f167d1eae89e8b4702f205dc00e87ab0a1a07840f381eb1ffe01aa5c1c39717053ffe7ff8b3f16862d2c0e082e103a91eae1b1913b0f562f1e5e38b4ea27b2d8489dcf87224e1eca5f3c39907362f9a5bec50d0a36169255fc02f157d2b365be8acc8aff179c2bf51398a66160a568cb3f03ca2d2a24fc49f092a123424d8ad103f6038289bcfff1ee93e1e7c38b47157607ec59f51358a7a44a6018837a96fb07ec5be4f8796ae05e40bb81ad005e007489a8abb02f205dc0d6802f003a3e1c8948b4ea26b0d8c5a94835906a08c411a884a906b20d41258828a26714642d2513180961cf2897c58b1f692dde0ee8b76a2570a943135129875244c27ffc17702f23ffa893c5e90b09442628885a48f671ecc5a34bc796a60e5c5b04b8d89de0fea5c4c5e30b092b6626391088f671ecc56c4afb8ac6074a3d9c02f0f652b6657d912715b12bee0fd81ff17192b1e1078afa8f671ecc5e38ac7157e08045bb4abf82ee05e489747b3a25644a40bb817903fa07fc55f81ad1f0e0074566836315a21ecc5c48ad322630e543e847b383fe2b0c18a830b225a088c55c820d0b3a1eca897c1bf035a143400e4ba786560d125c4cb8907560e9c5664b8995a60eb45f54b739712079c0f08b7297132e240ec8ba6a25b035c7aa512b82ee05e4895801d035a2e340fd8ad8a2572b6489281fb171944a60bb8179035e0074286912915b207ec0df8b8ca25307f428681ff037e2afa893c1fd157d449628681bea247021c0c041b1836206bc1115121897a01ec03a84a1060a062a0a3c141028e007288fc1f10451447625390c4a2370cec2698149033d446619d81370335445e2698139033944561e4866b0e49444e2698139033d444619d81450335) (ReplayFast.packedGroup 6 0x4112099c25b026544262839108a3bb35946b586351a69109e121890a84ff1db4218827f085d107e213841ea3b7181487e50f9806643e2497c02d21f201aa484c92f05b20b1448451d9836212828ebc05323ab00bc0345107898e441c0ca48a7810a020445351238656448a8e9c02f0d35474612d80ff01d5471e39582889047471c4114d178422083468b48239046258412288289bf308441068df8a38f09248e34e37842e38da8e7c5130a0e183a8e6c67d11e1318e63182011b49472e263832b0d2b137434a81969217242c1228816925f242c163892e904708bc1198822a393121c07551c78462090c410443f898610fa87ec59d21f94716265812d033144de89b8b26a3870cac4ad46c18d8209ba8dfc129066246fa10dc22f03de086a8e0c2e300dd46fe10e87d2a0df12dc83787549ca3169c8d18e50a37b31848308184a3770c6c14e8222a3730b240ac51b78a8618428d1c60723452e0e25e8b82a36b12f40c540b9809a02e403351b38212061205ec00d017946c60b0819ea35f003400580baa35b00bc0324297865e0a5a8d5c1b7132541fe258907ea3530af455591a78baa2242890c4d3224123d607888f4a34b06dc4db51a38c0a287a8d0c015023d467e0db8cf8a32316648c8519d842e377a397c1250e5d466e1d38a768bfb15ac2fe519981ea3c828c9c1ef05f546463038644a30f3d1480c51858b46362c54cc599153145fe29f859e8c73187431c5085865a42128bec25704d92ace3038ab2a127182c25780f52125453611e914c91eb03d447a5177a1623d0c55551718a1216f28a5c25d056541c625b9070a1db0c9c52645618ac2147a79dc2ff0565052619d814882af055c34646639e761b64167834481ef04dc80140ef81de03dc3314665a23204dc8b88664838300d429c81c0a1bf1a4c3bd8f30a17b03e487650b1896203e40bf4f2b896e03e48584daf864e0d1267fc32f1b5d1b2e2838610807b00f467f4297825a132c14b86cb032938ee29a8610956712dc8bb85fe9277293434cc61d1565053630e8e3a8127004c0058092819f42f486f80cf029a031418e82e50d321da619e893a8d331da486f82e5018a3cac34c8c44a1bf45f485e4cc986421a4249dd173016e013c0cd48cf8cf200bc140414d829a42f2348c10b0d22438a0a6d063217a24ec172831d018a1da40a688cf22e6013486f8c76919f03144678f2b22950536172876912b622840628127029a33227a6c5351e9a183a49dca4d127645f453788a1049246128bec0cf1ce30c747dd493ba17a24ec1908fbb019d24ee49d8f39019e0cd449dce71146224ec46e917d19252a662ce8a9883f307e432251678a7214d4143515d9b320a1a3b4c24513711b363668768a27f09144c94679850219e40df4fd39fa608227dfc04d1f7d403e0a2813f00393f567e4805b04453d561978f549f9308a411181b58ad20752067c1b5230e033c16f9154817b002c05e4cf7949a26e40e289f8819f461c8aa80cf036a0b9419b80c519ed033e067808515353cae7c6808f8056004c04740cfa30e27e40f780cf12b51a660408fc88d1f026c8ae46038c06196a10ec69902af1a0c0ab41b5843a1a3c32981b50642459a348c679201e0a02347d187018a02fc7ea46798502150c142421d80de42f20c8c1ef0439033e04e918d032219e4067411b805a046a33dd13f040d06d648184b7036a1a444fc41b5836a273c0408c9322fe08cc33d41b593f20c740b79191010208cc0f78c930d121a3c35b8203036a0a0c12a825923261b3a569cf2b15a5106e258841a96970e9c5a5441b81e6106a8cbc3371e2942de07990b6a32b0b740ac414989a605240d14f07866e3c1a8c9c32d149908762d5821c8323064452644438c3a100c0968442a32318044819141a282324a8c7c3371e71376e0f48ddaa2ef1a4c8bb516d810245b28b8d17105654636198895aa2f745ec20382b2a317121421851898932122c2185187846609144b45185858634728c1cf2b0689047630e8403099604728bec32f22f91a06340815aa17b39c4537413b827642f28c0c5150a3616d28bec6891e1245f28bfc0a114c145f67aa8a60a2f7096415751798d0605628bbc77b0c9545d60cf80551e2945ce0328f8d005a0612811cd1118ee085c6944f8d8056019a67bd02319ee013c006800f1f1a05428b8c56d00ae074a8b7c55f0c4d42de3388693216d02e600680b89f8f01347e3516d8bfe19ee33d80ce9ae735cc6ba85c11ae145ae2d58aa69f1b134c7c65023833601348115169809e05428b3c337069945960288406a2c708a4111856922c301440ea515f818a01b20a6c14d19ed457609281a2a2b704940cf515989660eac3245157864e0b0c1a251558ca634ba69fc6531a7d454e19c8228a2a3044c143514f85c227020c8c09d0321453689b829aa29702046225149806e10c2149c5730bb106ce0d982929ce309247388a9a832305c478486bd03221b3a81ec1352079434686883468d37013403440d181a21a6a8a3c12f213d3f6623484051fb145161988196a23b02dc88e505ba196416c7a35143836a0a028a0cf431e3144fe35b868ea27b3c5403a8f8ca277040c08a801c930f0b641628986a26f3cac1a3512d9e160d1a891cf0b032d3d1e259859d1e8d44860a3819ea23b02d400e51158a1e1434187830103e2)) (q (ReplayFast.packedGroup 6 0x18fc3788387087618942b28c3122622f3213acacb16da1d146cc803d0b6e19742d68275162d16b65f8852d0d5e2ea4025855b034e0d6c3af86e50b721bc458a8fb91dd6159421d8c230c520a340e585ad0c05197632e8b450d5f18fc2b6912a8cbb09dc29285bf007a19742f286af0df20784898923117ea141c8db8c3316311be65db91b704ea2c32357c54f0dce1d242bd81e11691197613b803d0916126413a8437163a3ee421d816b08e916de3a282771b3200f4320863f0916126413a84371806153c60d86250c4e10ec229828d054a19740258c171f7216dc37c820b0d5d19765ce8b0b164a1d7c024865c98371d145c6856d176615943a28277007a36645c682750916126421b8c03182e0a34314843b163a3ee260bc74504ee2e3460d8c16963b2c743794c1b963a1aa260bc04b0e8a153c5c6803d182e072a58ec6e71639305e57e8c3498072fc458b875f08221b942dc86f1162a15242b685651752308c0258fb91dd610ec6148628962b18fc312862708760a947dc8ba884eb09d48304745959636641bf803d0c7e124c2458499182e2fbc60f854f04ee10bc60e8c030e8a2c5461985070c4a3f0c313474586fe18fc24c84930e8a2e94025875f08221b942dc86f11dd63ee421d8c650c52306c614c28d039616ac5584c03982e2fbc01e848b093200bc1aa9031085e30745d28c03162a404c13a81652341300e2df8411209e07845e04acb959636645b182771f552b2e6cc8acb2432305a600cc1d105f150c4174acb9596366491a8c289597300c6008d990c6630f4293803d0bd617945ee8bb517be07fc8988acb173603648ea4c2f807a267a601cd9917ee2fc2600cc03195230043178b8d185d30066008c02995336646148c3d8c322cec13b8c3c963b30ec5fd91b7163930ce01c8f9a985f09dc60e4c039b32305c5c68c28980318649168c3c97632e346174b3b985218bc61d4b35961a3f145e6482f8c7e3f144174afd94fe16ac545482fa312183a246c4ef091916062ae8580891b17b432741a3877e032c417403da4762d5401e83970eda2d4201ed23b007a0134028804f0032068c6cc8b3483472d145aa830d062e088c320863f09260c4c24c81ad03462bdc57585390a3e157c2ae82b908ca2c049138afc83472d54186831704460c3424981a30c8218fc1898499035a2d8c29c851f0abe157415c8465091a2da2570c30d06260ae424981a317622c9459d8b2915c208341e281df12c92ec65d88ae715da30045804bb198062e6c5d88bad087a0a4410889c4980712345ef8c331803077c21e8ca8807b00bc892803c925f300c5f88395181100f6017806900d60c5c24e8305062624bc9228c01248648f401e4c01805e01ac91d849d062e01a44979245180205ac80a83050626233c0dd5245959a035c03e492f805e01ac1828313093206b400e81bb125e03ac0b088cea48748ec3b68c0197de30041ca8c06a4833f9c80a80eaa47b3fa491e4bf78c6618bc5e9827717ed48fe619862f186148ee91d9044a47b40540b58284a477014c6d846af8d5e072a91cc363062e12740d68b6100d601f400e8133037515860d685390ac148de147898a8d4b18fc2b586a4a3df190431f836323dd48d6182830d09de0d3432952338ba6171c5e5501b8c7e406a227c63f089d46de1cb875e889f15ac227862484ef18fc13b91b6a46318fc312862708760a347d8cfb11f7148be22986248ac3190431f83630ac12fa6320849d0632124c2458bf917d20d8c2fe522d971a48621b7c3ad06dd10a6214860ea44f0a5421e9226a2df18fc8b7522b885a183a5f0cbe117c618d461c4be18c662f82914c45f0559489e10789c4a44b304c911c63317ad48863198bd2987b2f943198c3ca43f2d441cb8b54a43b48741cc839b17d148765ff839717d9486e600839717dd0a2e2b5828a97ab2f540258b9aa43318cc5ec52178a0e189290ac20b0b792f863178be0a42744d460c45258a4e14945fb521183c2012c1fa520f8086078410683f498bb07f462e51d580a24752906c5411e2521662cc859d10b1482e18f818487eb15441fa4191814606426d7c2c51b5d46962688337033d10e6027802d08713ee62ad8fb8944f4694513520985fa0bfc1c98f67055d481e0db82d11b45481618f91b4a407133c848520180a2074a890c337224147fe093832f220d063625d818c9e2712e42338f12a3fb181425984c306ae1cdc7868646a15b42b41a351fb84960d0a8fcc3450772137a8e2c4ab10251d9e15e83428e4f1c9c3b351479aca08b46a950bf8986136a71bcaab0c1642fa07bc2e301ed110e26584429bf317ac5c640fb808a03ea32cc1e10cb1336e19791c4998f04048a34b2389722c8a22bc05d08ad02961ca80a49953049466d405580aa331a64ec329064e272264bcdf9192e32a41078c9c9bf337e471b8dd8a3ef0bf415951f58026002c04b51f3a3060602099c0ff026547c6263881e9e873d0c86547d386561f4a8a2c09d228947be2b7851ea3db141c7b551eb89be47a61dc834892170eb462548e187ce0fac47041078812041a213c90b084e092440a51e790b60f844294133881a04ca42ac4a7094a21528f2c76d1f3e197c2a08286a3c714d429c828299e7187467951e1906e08c4426434184860d02899c50b2265096e59388a4820f096c08351df8a7e) (ReplayFast.packedGroup 6 0xac0b3811303760e1468143f38d3e1d821c2c0d902ce034c1b7c69f01490c6625c84f284eb09d469281e91a3909d60f381e51a7102966aa8c7f1ac60dfc6b880a507323fb432e41e3872a3fbc5a540a59ae235540528d22834f1c1c26d40a58a52079c5dc403d807a26dc2b9899c807b15d42bc8a86806b00a41b8401f8cfa2ae2001c0031732078c5da400383c207ac5cd40018eda36640528001034e000c0d68035003e20bc1b18641093a0c64249848b035a306460e853f0c5e17f460f401f805e007c01e830d06263f5c13a836f1fce3d7c1d48b1f146a2d141c1c29516d90dbe5b38abf1579069e0008363003e00f432083170c7e0c340d68c2117e22afc29f8ad723de147c5e283a91752159c6118225041e2752000c1a716c62d44017830d062600047af8b5f04eb014c7eb806b1fce05ac1594001803e0e9c2e6802f0b260d8c1e6803d0c8218fc0d682750ace147c2a18001174a2ebc029848b09324054585843710a10006029800103c2078c5da8bc104ef05ac03540018aa2159c2e685230c8215ec3a486e714f6000490a83f484eb2eb45e585ef03c2268a0d3c01f0b8616a42c983cd007a06b401781a704ea17bc8cd852300a6170c2d48363062e0c14186848b04ee0dbc1148aef00be483c5ce436f81a601d40488065003a03f4780427783fe2b3a13ac01f0b8616a42c983cd176e17bc1d38a9c834f007c2e1859317e20e9c2d4801f079a00f42f78a76819b013c48e401f803e0294017805323ae035c91c91ed037d02960018b54807f07845a2403597e614fc5fb8be8803f000c5ff85611812007c0018bff0ac230241b18641093a0c64249848b035a150c2fe82772449007e60880178c5e304c2278c068007000c13a8c2f002e302400f8c11177e07ac0f08bd7174640c47d2401f977e07ac1aa8bd6802f09d4001853906de14e40018017185e09d401e8641062e18fc186848b093206b46068035181e15542c4801f0a3e157c2b18c13174600fc56a81c1177e089410781df17ae0e141aa8f9d15ea30445898437078a278a01fc1a70a560d6c01186e50de2196c30d8fb8806b000c13a80350bc2305201ac6411f79000e320863f035a00fc00185390ab1007e0088d088007005c00183a70752007c6108abf15ad007e01f801700060e9c1d4801f006a2afc2ee8adc806b005c00183a7185e2f240f581e117ba2eac81883551b1218bc616401f8a4a3084066801e8007000c01f802f1e8a06fa00fc641062e0c342da80c10ad2088a001c01f0b7e005c617803d07062f1456b8003006a2bda001c045077e032c1f980a50e22000c33a822f014d0e0e01f801f0b7e005c617803d0a4e03341c183bf0cba1bcc37a86e70e2a2b441b683f3004e032c3028b348707165457581eb15da40c41aa8b010c5e2bfa066cc2f0e9e033401ac0351fc5033656481e11589007e01f8017185e0e0c00f85bf0b5e00f431f8bc9178a2bac29580230e9e1b945cc86f103c63ee45da843b06aa40ac7d3401f8706005c2df85af007e30bc13a803d019a17d42d6801f03d60784374871507ee13543298b450e9e15a45769161005e0b7c0dd45ad83fe30821c1c03f0bba14fc01f838317662f44617803d03c2077c5ed83551866309459d8b170b5a309a2d7c045077e03245e1459595ee2bac0f08ae6870718fc3a7912f0fc20efc581403f985e00fc1c1859518562f2c2d78c2303d607845ef8bad06aa40c491f45af8bce30d22cac017007a0e9c53c4385809a00bc24580d301223c7c8d64383807e005c2928c2b074e2f2c2e88a9c807f005c01f83bd070600f41c2852514fa3082292c64122fd0e0e32083830a7e16921c1c275002e17bc01fc3bd0c8218fc0d68539007e1fcc28f403f8a720ef43208563007e167c1c28317061a08941c14385874e170c547438397562f242e5820f13d100fe2b1803d062e0c3453983a7075200fc5d58bc9044a083c4eb403f957e149200bc6410c062fc429c801717e6167c2f38bfa802f180c5f8827517da190400b85bf0b863ef45fa401784ea2fb42ca8bf5077a16545fa855504ea0e0c3018bf117da00f4539801707561d4456786f700ea3bac1c28b9d007e01242b1904b165a034c8d68137017516563018bf10a72190431f81ad0ab3157428f8011037d005e3018bf10a7200f40d68a73176e005c2a4855d0ac62fd45ce85891fed005e320863f0a3e005c3f7859517f617845fa85550b5e082c1078afb17390e0e3018bf104ea2fb401e8aef077e0e0c37a86f9176d0e0e022863f070a0e0c2a48559087618945fc46f98c82405c5998bf50aba16d42f08bfa8c0730bc5db81eb03c22f4c5ce80511f12180a32ec045077e4132301cbf717f116de4cb899d07a226621b7c6410b6e167a011c02306dd16de2f38c148a4b179c56e427584ea14942db86030c6a2f62301c5b70a4a09d430182752469180e31a8be48b6f36645b145259b322d8c29285270a462fbc5f98df917f514966008b6b007a267c7e285430a9e09d4565803d0c7e14945f18bd3161e009c307840f06e21b9437885b71686406c594843b00920e1a2dbc54f06fe00f4186831317aa0e1c21d862903920aba292c1eb169109d65658d99007a1d1413b8275184a30e42a785250d5e2ebc2db87470c0615ec2df8b8d1875180e0f08bcc8b6f1abc5d7804b0a9e)))) (q (q (ReplayFast.packedGroup 6 0x12a400c84dd0e6e3c342d7854508d2183c00845afa1961f42008c50d002206fc2d787c08a2b05ac0b084608033107c40083611332004428681bf079a145428e85830c4a1f742a2816302d61eb41b385150032075468a45af863a267433b451b878a31f21b3c33306cb3cec64a4363863e32521b0c41f10021fcc1b08b7d1acd0d862ce87ea81c316bc070836306ca0d843ee4365860a0c342f6835286c7146c28685a50cb62ec2070c41f1002146c28685a50b6a0d8c53a87e114f603840fe8bbb077a2f2a070c0010926122c2da836306ca0d9c5c883bd01c129ee0008d0103fa2efa3f0c59d0fc129d63f98c0c946b0b8c3be49e38786356a4ebc4af080603d471b49d58676067a2dac5b5083e20024d1cdd703ba383a4cec3071e711fee91582808b6b46043fd899d0bc216d23f9c7f30fd516d62da87dc933b1fac4ce87f387a21fca4cecd6f0ff71fec4ccc4c50fe51fee254865d8cba0f3426b434f863a0d3a3e0c7c115561fea225c0b30895265e18082a3044524761d483a718a12436486891d1df618c473c491d8c5e18d473e490d9cf63bfc3198ef88f5b3e4c3d6490b9a86242c6b3487b9d1a3aac1cb8ed486c30d8c1b0921f16c521468858b26905f07fc0c0465d8e6e3c3432e40d181a2065a389c7d31e162e9a2dac5b506c60d846a18d53072e35922fec3610bfa354226cc71309b11a0657880f30d011cee382873a878f0e041e347ef84860d1a3f3c4790a890ee61dc83448f7b0f4426e47af89ae1e2643d87368ec30f4c1d090668ea712c43048f208ea306dc1218da28e8b42c484c84168e570f4c86247158baa2e9a1a7c2df069d1ba618e86e88e230a5473046f98c0a1c7232bc65723090a5e12b82c10c3a0a5a37ac2c7038a379a378cf2915551ba612c82df05091b961d68d508d43096416f8333055d19f61e88f928cf3167474e45fd86c635842fe83971b0919de14481690505064e78481928ceb3c34555465da1961faa32dc5990b3a1f9a30dc2571e55180e0f381d91bed16de267845c8b5f15143ee459f866e3ff2053c0730ea619dc0534561897613d22acc33d222515161b18d550a2a14342c183611ae20e5c6a2452383f631ba226c44d0711112e19e8f14883f1f741b1841e84f70d8c3ee827b083f107c2a2844b16ba2d4c1ca85228a8b0d8c5aa83970bfa2d8a225c44b06ca0d9c2a2855909ca13ac250455986c617f4024454586ca0d9c27384ed0941112e2d785231af5107e1b08b511aa22d3c2ac8d4484f70d842db85fd04f6351c6a2841f09be1cdc7868f19089605ac31a8d3088970064008806a883f09ec1b085fd1a8e351400c80111a3e01ac1b0816b1a6207ac3d7427b8fba16dc2fe801904f60e5c6b28d71083e34e4225807f01b217fc806868b0d2632d439b877b09be3c64134854488971f742db85fd04f60e5c6278d851aca146c2868d2503fe35f42f5859e883f0064008827684f70d8c00c80111aaa09ec13b8d3284f71f741b185fd1aae35545aa8361178e14341b2851d04f6183c20f86331abe112c2b0427b86c617f413d8d568bfb145428685828b6f1f7428a850d0b0616d61b183610b6a35041cc8d468b6b0e541cd8d568b5f0d8c1b08d51072a35822d6cf43164d163e2c7829a85f706a40d582fa8b2b12dc8558ab88a47148c5ab8b590ab235ba2c7c08320e9158628a851d0c49156627584e51e45155618e83528a8b1e2406787bc8a4b0eac6a4452389de2dbc27784e309d22dc479141e3877a078a1b9c41106e50a86150902c889f162c2c782288813141c62c43f781ea03c445a43f592ee22b40798872870b0144809436f8a5215ea15bc40523164242052c31f211901c618f8b10804714ac01140499ae2358c1cc8d548013034c0b0816b0012036434f8051202640c423080a51aaa340c6598d7919a21cac1aa843d1a8a0adc6bb400981a603641c2804900121a7c0528d030eda0d5421a400980920024038899e84e710c4851843280e335c469181eb1a6d0126004838500a2034c01580d908da058c0b584690812323c04580490b6e09d400281bf18c2142c283916103a618946df40499aca348469a81eb1162265c4ce890d164e12ac263910a80130e14069802b01b209cc004836f02c605ac23484091ece01c46a98d6506b606946588ccf1a6a009461f80dd00921a82004c27301a600ac06c80091fce0dba004c273034a0e14207815301a600ac1fa83f702d611a42048f6700e2355c1ad8395089e012469c8cb504ca009406e8008889f338c674903503fa33d21fbc27301a603641b743f581a609cc06c839907360fdc1b784691fd20fd21fbc38507ed102602881af003a10249208a75060e0c3c12e822903a10fde1cc83f702da40c434f8eb30c5e3ad21fbc16b08d23d9c1cc83f39a6609ee31a8d5c84e70e14069802b01b209cc13d83f307320e6c3b681bf0a8610d423483f59ece350213dc273070a0364680876d005603640df8543086a05ac2348f6704f60e5c72b86351d1509ee72f86351d5109ce06c8d6501a603641f983f50eda05840158fe7070a10d46e2827304f619e21fac385005606fc2a28543086a05ac028802b037e141c0e983f501a6014401581bf18c2141c88a915322c10fd601580510ad206fc285916103a60ce41c2816d08d231843128f8287e7001423483f2870b) (q (ReplayFast.packedGroup 6 0x126483980b902c205ac91440b980a61f9c0dc403f877e2db45b88009077e0dbc5a4836d007e2d541e183970c7e10a431386290a0e02e4229838481730c5c1868225092612640cf845d171a17ac0b58b69168a012c23180170d5603647fd901701722fcc5998aee88532dc40048b49060a2d7c5c684ef0ca632545b885eb00da036400b43c38c7e124c24c85e5171a307c7a08fc320550efe1b78619169200245b8849309320e145c684ef02d60efa1c2c001170e07f41c243bf8bd611dc00b8465009e1f9a1c2d21324350dbe5a4836d007e267a1b6cb490012014456681b8851318fc2a0842884f3464c36c400980122d220d1d21d125d002600480311cda068a0dcc36d03f62af20d1c009006213f40d1838500d605ac24e41a3834606941b68317061a09e41058225044640ec0dc81fd184230145d585290ba6484213cc1a500120db424d84fd034600c413c850505120dbc1df86730d590efe5d48b9f0ba601141df899a86df3dd41e185670bde0dbc43a8bac8a0b07f457c44fd834606941b68051133e126e0f381d917510a266048c0d174614a42e7920e83470694004836d062e0c3424d805100a601342908223051213f410681b903fa068c60244fd8a622bda144c36d00a60144290850500c20db418b8051061a0134111804f00620004320830506263fc429585bd0a0e15941be82b908560a24175449b96e20694004849b09f914c657a839915e514ae18b830d044a0f0c1b780d3002d14865d48b9f07322e8a282c1fd183113f6018806b02d6012224ec48b093213f224dc36d00620c5c31f830509260c3424584991b3601ac0b584f316c612745d2849b04460dbc823845f1e823254329449d89261264818845f1ecd0f0e0fe8c2086df17bc1b781b9093a27a443981fd07862be224ec49d0926122c24c820d158d126e18b830d2076089413cc279002d0dbe91985cf181909e6249830d01a609e20dcca7b1819005e00080170a0a2e3a00bc1fd03f62b6a004c1a516c600245b880010c820dbc6808bed005214c40f38389181e005c80e87490d4616940dc853b0c0e304200bd21d0c82005c608853b0b490dbe0048b7116a20dbc1c4c5dd0b450dbe5b4836d0a960e6c29385d30c82079c1b787490b4a14ec3f98b6a86db00045a0427980ce46c4717400996a2069400083890012151c13c81fd1a0109e600882790b9e0004320863f074e0e6c53b81fd0f9e17bc5c9851f0aca18bc5ca4279800209e2004c1a5071200041b680090a9a15440fe8b950d5e2dd21b6c001034a09e60fe8b8a801300241cd8a7a801300442e7852b000207f468083a703fe2b0413c824503c2213c5ba8051005600240354279800215ec78e8749004e1b9c584836d04f2103c2d34389800230345c78c210ba600a429881e707360e2429090490e921b9c35180350372103c24d45218a9a15446c486af17550e260088c210002190431f8547185a0e242a485510a3e06bc5d5438980022e3c298802920921fac3a441a580222dc4320863f071206bc2b186af0a3e16142bf8fe10a4214dc2f085ed034a2d9c00081fd168114160ff8ac0834b00045df8b7917962f245db8bcd179e06940148589074e0d642a985f70a0a1bb41b9838516190e263a6838887070c4c18682b913320764400838303fa2cda400c95f041e21ca1c4cb71062e0c341c48b55100212342c285e10bce08944b78a7d03c629d44d18b9d17ea26741078964934721cc4cc820f1346258a0f1cb99177e2f245e581e3176d29f60b58001060a0c341898ff51fd2409c14482b905d529d60ec899983fa2eaa4b7c001062e0c341128b79172234045ba83bd041e27aa400cb71071220045aa4967954a27d42d58ab490eb2bf44ed48018932124c22d8317061a16142f085e7044a2f045d2880110e6083c4b189650702259a439c001172207f46154801800207645c346f780022e142c28bbb0bce1ab60fe8c048713124c24c916f0ff60a9c22e8b55091a1fec21d916f051a157c400896f1332156c0258ff30d5a1bdc1c4848d0afe16147fc85e110e621d44ce89a3872a07f4606499d97da0ef45fa499997460e545c08b9c92df12347fc887310ea07645d18395173921d60008d01072a2dfa439cbb7072a2efa400c00116822d147d881d916911fee31f855f0c491fce01487eb8dce1a8c01a860b03711f9e06c8f8c8fc318fc186831305620abc2af922e8fbb000431f8305062614d43fd8e3a8fb325bc1628970819b00b406647d18b4e41745b547c185fa3c023d6c3dd1e051e5e04390d28eb736ec6804677802202346cf43f787ee21d4167887287ef0b5416d897087eb0fdc1fa43ab801e3f7a1d4c3a9075631b41d38c6a87570eac1d68e8687533b1c63783a91d2119761708dbe8cb70b642fec24f069116d621e8d548b5f0cec09b82e11f051516059911887df1c6c381425387de094c8f5451b9ad2146c6a9451d859a0d12286c33d20f1107e269844a80231f742fe841f0022194a0edc09b03b50d8616f8f8a84f732848ce8e4c83b7345c811401184f600443cb40e1866a40ca008c1db01c2004420f87e70a1a147430787d90c0a35da0edc41f01c2004423c40e186c212f420f8801095205cc0708f230982197200cc75b003207940f381d91bc900664d181db1bb500462868361079a107c400851d1332) (ReplayFast.packedGroup 6 0x72466a80a9017234647ce82779a7a0ad4147852f12fd02a66bc82771a1a14e40548f571abd02a605c8d19015234f413b8d0d005e14e40be8d4f072a35b42c080031b1a321c1e2830b0a5f077c696430b8172346469e81c919aa0a3c15a8980815302e468c8673208203140b580b91a3205f46a78539005e07247ab858300d633546af855d009a34b41ca8d8d190e35b405491271b1109de29780b9817231546cc8d0d03f634b205cc051159a00ac0288d6d01723e046af40b980a235e413b8d991a1a02e465b85631a7a0c2c7f08d90861705f46a783950616079469640b9817235e2339c0291a1914be0148d1882fb05f4696420b8d3e34620e3c1eb038d05f63b6817d1a19071e13b8d3c805334b40148d4f02fb44d40fe8d8880532a1c0148d5f00a607ec62a802b02fa0314034417d8052357c029817d1ada19647c08d8282fb07ec62a820d01360da40148d5f00a6070c81c87e701b2089c415882d012a0dac4188b830559011e81c8d8c805319cc547855b0096076455e8d4f00520e546b68d7914fa410469e80470d521a8c0fe852f1b1236442f484090d4d011e0e3817d008e082c6438cd5009a3dcc7934abd842a2a3e55e86738ce62a3a55ecd8307322a3e6b681fb18aa29f4015809300d116e62dc8cd9167a321a339c1d90ce62a1e64381fb1fca315253ec0d903f6315253dc00b1ef929de25487638c0e1d8c7974a7585c618a227ec19d0336121427e4151801e002c0a84a1786d6165208ec32f02391e5e25a87968ea703e43a94373804e0dca0c8c235032113c625c84f088a7119c229436186660d824f4c33923750ee61dc84da934709740988fcc8ff71fec655820d1c09083e10a843483b7076c107499d9a36343c0ec8d2e9337266c6ef81dd1c89266e0ec81e71c0509be15e825704dd083e63a8c83041e31da4ccc16102d6117a497c4b9164611b4497496f83b2079c700495f895e181483b492fa1ee3f0238ac2cf0e2a3cba3eecf5d217d1f3e18c84b9210d1ece3e78c510f661f74621489184ae424a439c4a90c8d0476096811c89e3133c23384f0909f12a426d4801898e45123fdc5a904f608441078c988fe702cc11147eb9b3a07846e347e19ba207846d042078eee1dec35b86e1040e0bcc1a147dd83fa31123ecc4c7099a2a9a3e8d12306911f3e3d98d0703f6349a3d9c20103fe33e23b8c2fd055d1d1667d8d1303b234720abc1570ce11bde09682c10c3a0cbc78d46ed8f6606522c4c01300161622357c4b5010647ca356c3811d691aae1948231226d1a96195823d225a4512342c33d0ed5190619e80b3033517de2ce90ac8bab3c2c7cb45b3846222422c4c4d1070602bc0ce457f8a6a3d8228fc31f0976414c28f8f008ae33c548ba83128aa7130c24c454d87ce137a28fd1a50a3e2ce22a5c15b0d0a0d122a4c4d10ed600440cf421d843a065229bc2db0e2514c63458f0d0ce21dc4323452ba3062bc2294c607059e41da290c4b101f21d1228fc07500660042282cf1509fb0bf40c5449d849240a4882403585de3472012c0250dce1a8c56f8034893701647be4499894a136a010c671004217fa246c8f10baa455a231c40309861102229c4cf207d10a62c6807980f20e8a008c0111e2d01c6008807087e7004489041b3802206ca1e1c01121f10efe008913a870b00448074383802240f21b7c01122390db60088c88862700445884305802216ca0a3c011028d0a260088f6c850700447b7405580220152140c0111f69068e008851e803b004400e40fb9eea14441d140178c9e4612004c3f31aad000e06b869a80032dc4004801716be0004001923501f60e3407d830d06260abc35281a305120a04609839b17f10a06140839b24450a061449220834703ec1868313055e1a945f040fb86260c142b881a31fd218fc186834d204e194c1578be10c4e18a42838fdd1f3d000e0048017000600065b8800916be005c34f8001060a0c341898051246a0a0c1a6865301f64034140806d08da1f4207dc4d500022d245aa8b4116b207ec07d8abd01a62b92141c69f16aa0e645ac426b895e38da134c03106f1078e20382b303a1000e001899e837341cc22e41a58b3a166450b401796c600245b88001060a0c34189834d002e0a0c3ee81e2802f2dc40048b63061a0c141a681a504d619442f38fe70056005a0d2cb7100120c34182834d03c60c3431f8b711c7600240dc8305069a194c13481a50a6e00c41be90011e2611b432885e1045a1fec18b830d044a1f8403586f7009a2b845da86170fb106965b8830d00120c141a686510e9a0db42af856303490db65b88009061a0c141a686510bce17843a6831706260db4157805115f608a47f2801686db45bc8b081a484d30c34182834d0ca23fd405c87e122de1d340d2c317061a178411285e7091a1bdc4b78383034906e61868305069a000418b863f092612641308e3b037209a413580b9091a059c32886530fc217842f3916f044a038c1b68053009a11941c1800486db40540dc40e3805a013c07181511fba047a135c30d060a0d340f1426980022ed45bc82671799078e249848b0ca2194c2f684f2837300040dc8b7b172609a458441b99636099c1358b0e802f000400b8b79159208045e441a583c62eea05cc051202900fe2b19160801300240d28b62801300fc0048b490926))) (q (q (ReplayFast.packedGroup 6 0x1f6c1ac835f06b60d7426587490b021ca409686fb0f8a1a8c1ce82e30fee18cc7394067851a0f3403383b30ce61fa2146c3e5079a138c1cf86fb0e1619ac185828d0d0e1fc42b087a28cd705bc3ed83e50ffa0ecc2eac7e90fe212d43e0439f8fb60f341cf458186be0d6c2c0442d8d521fe40bd8b2f11a210b43fb86f30f1e1f6c3df82d50ae6181c26585d50e4e18f2216cb2f063e12ec0bd835b06ba10b427a84f90de61e3c26083cd0baa1fc4392866b0792028c84687b6885b234459784bb191a05ec1f2835906b610b421586f30f1e1efc094860719d6415474146a98ffa0f9641883e487df12b41d883ef08291a8e1ac835b0fcd180e38c858f86b20d7c3014561899a1a8a1f2c1590f9a133c1f285610c9a1fdc3ed85730fd50f961f287e90b1e1e2c39e458f86b21fa43bf864d0d520f942c7878b8ce61e522c7c78b0f260d641ae858e8eff354483d826887cb1fa41f287910e790f963f4877f07ca0f543ea477f8fd21dfc1e6878b0c9a13e2033c35906b6054c033482d8c32010a3f5c35906b61faa3fbc64d10051cf61d9907d1fba19343fb873d0f251f4e0ac87cc8e930d7c1ad874886170c2c3fe415982b21fa23e0c35f06ba1f0426487290df51f061ac835b0ae60f641ce4043899e010a347c00109411a1e3f887c50fb6446c19d87fd09920d7c1ad835d073e1bec385871f07921a3c22043af87163df4283800b06f5063632f8faf031905663e08159075e1f6c40186870fe20f3c6b14687879a0fe43c687a30fe20cac343428b851611723e0c3af10061344416815906320fe43c6905b0fe11bfe1bc8f9f001636c2377c35906be2aac3058fa280cf35140338d548d0f027c3774159905a16b43ca84bb10621ff43ed846d0f1e1f4c16d87a309a221dc3c683e5073e1bfc343815902b6049407687c1033d21de2d6879510621ff4236878f0fa61e8c46887bf05b629143db84b30c0e08c4194871c8b0316047d9439f86b20d6c1cf48698a120e8a418c467105b19643fc482b9e52432a3f5cd451ae2319c6aa40678062014c03347d38996175404487d28fcf15cc1ce477f87c60fa43bf43af86b20d742cb84b3195a1ddc3828791075d1ec6006837a8f4f29ec1bc479187c61e42339c35906ba19ca3c8c3d30fa91d7e11f83d30b56048a290c6090a4119de258867686171f14314830a8e9f0b148e647498b021c842204747a19616743bb8705076d19de302867715e11cf625b835906be23f43028fa28de71bcc3d1473389a212ec27b46f38a1e1e52377c35b06ba13347bd819682330464789466182e20d7c1ae84cb0cc21c842ea441986b20d7c1ae84af0c0a1062373c5970da11aa625b84b30f211a8e1ad835d0792027c3c6468d8b2e2ae233bd08f0d1919ce2cb85948cb30d641af8605095e3e8c47846038c0a12bc2094483a11e120a2eac35f06b604a422045b98c061faa2c5c2231045162639983f68b030d741af86608ae33cb432341c9886a28dc03e41c7838e07222b4c0fd08691546268854f870a067a2a4c1511b35150e0f8807c8a5f02cc11345278a4e14bc43480f9111d14be07880f511c5149e463888301e6283a292c0d31f1906b60d685888a3f06b42a44517835a15c2287c1ad0a3d10d60d68676802306b40084071835a01c21f9c1ad07e50f0e0d683c2877f06b41df4385835a0e121c1c1ad07050dbe0d6836e862706b41894305835a0c120a3c1ad028d0a260d68288850706b41414055835a01520d1c1ad034500760d6801c870f36b46ee81dd1c850dc60c2818705fa06be242819e835b1ec428b850f035e06b42c18d1486ab13548aa430b8c3a008a13bc6511645082e2ea8f948393247462341c792162474292417d9336343a077c4a90f5902a62548f69155501ce167871c808f12a48564043880a119c22f40398eda00e421a40258be6162c2fa40238152360c0be8d4f00460e6c6b683971abe014c6bc8d2d1b2a37e46c481ff159a3152011c17d1a9e02a46c1852706b2008c68c80510086357c2a780471a5a35e43d39015196e009c01286f30e922ee480e8d6d1b1a2b342b4874f1b2a31540ea81d3190e13bc0228073070e10ec2378477081e43fc0b5816306e222c46df86ef01de25ca012c17d1a9e35e40118d1900a2405465b80470152360c29386e70d461d7c6c881c71a7a05ac1aa8877004a34320e3c0a91b0630fc68680b9805e150c0df40478152360c0238d0d03ce34b2023c0231a3201440548d83005e34b40e38d788087008c105402984ba43aa011c0a91b06008c0f08d2c804700a4686817d1a9e02a46c185270046362429f8d2d0086357c8988d8d0b16011c6b685df0b41011e0548d830aa205f46a785271772174c3a38ba10b723152021c0291a1a34b401780a91b0615440be8d4f0086321c81d8d8d04ee000c2e48c55174235b2021c17d1a9e02a46c1852700861cf40234023805234340548d830aa205f46a78527017215ec3a486e7004631540e48d5f04ef02a46c1817d1a9e475c5b080d31ada34b432c8c86839305f46a780a91b06154429380b90af61d24373802318aa1d1c2dc8d2c817302a46c185cf1a5902a605c8d190ce602a40be8d4f0a7200bc3a68d5f1af20c2c65b81c902d60d5403585831b2201342ae875f190e31cc6c641c99af2072466a80a9017209dc68c430b9af2) (ReplayFast.packedGroup 6 0x2a2337c5ab112d0afe15f88908cd741cc7f5436d859e2ba4795868b05e23d4206fc0df039e0db232cc46d063118fe17e913c8c3f0b143d44111822205b230aca250c162ab2294c3290a5117fe7ae90ca8bfb0cdc81945db898e19bc40045d58c7e3e3a2c7c0eb003900861958958802b005401041238b56048a1f4c5730c75090618e908c838f071c485412387d20904091457b90c615c654b905b154915867d7865f0ec911ee190847a879716ac05083ca8aa312dc4ec4529864e2712281c32913e9140634c802289ff169c6bb44fd8b4e38e2270c4c5154913661618fca890718144bd88fc80e7181c039405ba1d2074402d8c8a88f712ec8298f01006601d619d855100ea1daa231c4731af5110616d91ea887f0b6c1dc442d91e23d7424c41bb8e6a213a01cc1bb142200e21afc64d01490d762b983d909c10c2e21a91b282b31a2439a876f0bfe456426e401582b20054255835f06ba05bc1858c9088370ca48a64415a132106a209c32b239909be792826e873b062417e911286e3062487f82ff05fa0234045841286b304cc871830d80c210d20aac155222e042407e860284a7134c20284bd02e6067478a8505028e0c3480f41558272444c88b8371060e0bf40578f01239210d202bc78909b5005600a879500ae1ff2033c4c50cf9015e0ac81550f46134c25480570f1a019c3e683ef0ff2163c38c873709be0f9c3f440678cb2019c3fc88d10f7d015e88d87c509a6112c3db832d00ae1f3432c82c50ff223443df82310c0e1c7202bc0570fd1019e25485030a0213fc3038529059e3cbc2b8861f04a61dd43bc877b0e5a19a438386e10e9618f426f85fd07d615ea02bc0670ffe0d641af84d3066e167c1f7819f22ea1fc404d87f9028210d41e8805724160e74386435ba19608c48d3430b898a1fc217ac40d0282040c4fe4155898e158202bc35b06ba13141e440158f2a00540aa80570616130c17a8781085a3e4a17ac4c3082a0bd43e383b187ce3e4a17ac4c306be0d6c42782f50e6a1cdc38f8f0d087e18c4439430b882a019c3c387e5010a19ca02bc463082a019c1ac835d241601fc02b87870fca0c2c23d83b08617019c597866b0fe9015e231920b165e105418580570f0247f4216c3d10f05015e20a8057085a0f743ef442d89860d7c1ae8441085a1e6a220cc8d090a0d6c1ae839f066e3c54092809b0bb61f7a02bc4c300ae482a185c4c300fe0d641af835b06ba1e143f183e707621c0438f8729088205c4092830a88f70f543f64463821604340338463021a042420a835906be0d742618c9106f22d32231c4830fe910b60b884d880af0f9c1ac835d00fe015a0aac01502aa43fc343841580ce12a425987e48827331c30183830335055600a81550826128c23d847f09523c7c2164413882603b41ac835f0ff2105438b871f0d0e042c03384630907120c3dd4463821603f408480ed06b6118c09285d508e3180c27e441380ce0d7c1ad84130fea1e7c3f184c30d0e0dc409284411eb6432a209c0670d461f943d08413011a022c30a84710f95104e033835906be438c3dd860b08263e84866461580ce0d641ae807f011a022c1c186410b3a1ed41db86b90c291a8e261835f06b61a1c87186a30e421104092837109061e62351c35906be1c6478684130c16432c3dc468780fe1fa4339c35906ba1d1a335c7030e36163a238c383073d055600a84cb02e2019c1ac835f06ba19ac78f90e3094601fc394870102aa11c43f2466b899605c42b0842d80ce1fd421687ba8c0702bc3014661a2320a64301c0ab003917561af879f04d61e622b0c1710ac11606385809b079115861ae835f0952324228bc33d06de066a241c4af0ddd10b61ac835f06ba12bc3058482802b00543c743e585320cec25e819b1e2a04fc24884350392106214cc0af222105561af835d02e2324200ac795085a05642618299087600543e6835906be0d742548c9105ea0f945a68b5b02aa10ac58344b189521f7479742f586be0d741dc82f51921005618f8129024a005478084bd06170e7c3cf40158252130c1ac835d002a1e7c3cd84bd094e3d6403f830b00ad00560928129096204ac645801500e21fe2258c31f022e00cc3cf818b066e06ba02bc4db0e760ec200ac125002a016402b84b1023e1a843e144b186b20d6c6a0842b1aa911c62ce83b6885b0564261835b06be1104391873909b6129c3f444198506402a1f7c31f066e145a1f2c06708e22d6a1cfc337035e32321cec719218d0c2e03387a107a21e7214cc0670ffe130c24c86030e6d0a360e2829882b31ffc033c15906161f4c03387950976415c646807f01da1fa41ac835f06ba0fba0acc6a9073a132c1cf815902521e3a0acc7d3073a132c1cf812d0f8a0ccc0928067096205bc0ac82e320a20bfc14682b2873f019c258816f0e910e763d1830b0fa6019c1ad835d1672469404d81250bb61fc20acc30b073a1f4c03387db0f2a1fdc47e81590d450e763e9806702f612ec64680ed0d521bcc0b884cb08310c2e3ed87f1079e1fa2146c6190b01056678686fc80cf05643e6842d0ff21e5425c8067051a11b43c7816f0fb60f943fe84b70cc21e8c3d2830b10050a360b787db07ca1ff427c85d50fed019e1f287fd0fb6019c3c7846d079a05bc25b828d0f462c8c3fb830b8f821fc2146c3e50ffa)) (q (ReplayFast.packedGroup 6 0x21fc402886d0b3a19ea3ffc64d1ec519ee0f782330cf51ed632683f90f6a1ffc2f8855d22e2160a3ffd10922711ee645087ff112a222c3dc88951006222a3fdc7fb0715203e16c91cc900716742598a4510e20cac856824310f920061908be7020610d40c547ff912a21fc15e888a8bef021c55942bd896617da13cc329057a095c13c85b28ffb008c79a8d768ff7126c30bc5670d3e089a1fbc3f705a6185a3fcc8951146168c2cb8d27048e21f23fbc5ad10d91fd62878870802b037400a45f784620ca42fb41198c0204623dccfff10091ce608e8a5489bf187453b418189521922095c4a90256137c1ab8a97217e1cdc78684b111e228644688a948257137c3dc835709be04ac4768a97217e1cdc3a0868b1e1a1b840c0864905b607fc1a4412b89be1ee426f87f50fee296c09588ec8ce307c400e412ba17e1ce434187371e1a1a2c3388f1901da18043748a3d025646e23fbd0bf0e6e1a2c47689d914311fd61ab83e589be2a5a189c29907ca02ac189841905060bfc0468435070a427a1d2c76f074a1dd23f8c60b23311cf639e88348d2b0f4434a47ed87a247f23efc1f10fbd1fae3cd89c8850b0c3c18082848fd32c9c40647e78c3a262a3f2c4b114011f2e059813f86763c540cd8485027d127e24f8c8c8bff28744eb8aa089c302cc7ea8640827f0a641f2813f086a1cfc016818688c7194c23144df894e0d5c26f80671549137e2ff90be88830c1c58243ef898613821abc7ad112a0d5c1f787ad10b60f74124844087df0fbc3d68a5a887f137c42d435786ae107c1f787ad14b6252c195843e8f07091c8cf43ef87de0d5c3c1841f07b9137e8878a90840b06dc10243ef8f06134c3e587ad10b612a426f87370d163c3488288f111da0fbc54a47cb86ae107c3c1c7830f5b1f2c1ee87ac8fc7131453147cb8f96134c22583568fbf0ce47db47dd839e0baa3edc087100d1f1e2d6880e8a9b17fc3e3854d23e1041608b81050fab02b4058801c8fa70fdc16886168f9b091c69347cb8f961efa27dc31f240a13ec21a47cb898e17fc3e3c4a709b5056625381588f8b2b0c06d47c3810e0e841e887c18c0e43f210dc32d038a086a3dfc06712a11ef603388f2843b049c164821c8cf72c9c043867a8f7708bc8cf47b58f6a17d23dcc4ab11d91e76262842c8f0712a44a584c70f06136c39b8f0d21e2418c50c43e1a37a34521abc3e113c20d5c1f0879d22362a4426284a909b60cdc269819f024a1ce43418895237228f23cec3e1129612a41f083310f3a2a423dbc0a315210f861f087ac8f6b44242de4481894e12023d6c5ff09bd1eae7158df303be39923ccc085010e204a3c6c4c50f3110fe21f894a86171cb43c6400f801e0c2a2a4c1610a911e6625387bc804f009c808473d84921e62394c5d10e79162619f85888a5b0cac3944525809a14921b9c52d06e51e1e062878683ef0b3c0fb46ed86561bb2071c15d01c50fd60a983f48f470ca419589208f430ca441b43578f422a443d0835707ae29e23d0c35707c30f841e88a7e887f131c254843e8f3f12a41dc479d93c2028c56c43dd87ba479a3c7c4ab07710d5e3c7879d06ae21fc49084a9098e13743a086e1174e0b5c4b6479d8f1e274a3c9c4c512a11e3e3c987a30f1d1e4e254879306ae440c26e87351e123e5c531479386ae24fa3c7c4a911160d5c43891cb0146225a023c329008d1a56198869489133ffc4f044819f26432c2ce848120cd11c62d68a5a86af12241ab89e106521e7c44a435789121e4c1ab847113d50d5e3ce83570f1e2172023c2310b3a011a3c9c79300ce1e823d2cf0d21951e4e194879f0f251e8e194879e8f4316b4460479f85b647e23cec4a7098a1ef43a086e10f370ca411883468f271aac43646ef8f262132244ca6314b611c62628f9286af051c88d86ef06b5094e269840504a62ef405780d508310bd64788f5d06ad094e25e84d304a60234282414789a60bd4238808d0116180c0a3819c88e3134c17a879b08e2051c30184888f370c8408a81848f3308cc12689d08f2b092411989d28883110444a44899e2a0c2424485048f27274c3c8d0ef14b51e3e7ff8a908f1b20dc40f80a310b91e2e5988ee08f1338f46ff81d91b9909ee3fd827a8817102c2304787967e1eaa3c2c0a112211e0e44a894b23fe28f23c0c50b1e95102e20586268eff00c401684308e97013c02990908e931a7c83982b48b7306e43804029828600a20eec5b91b4a37640ee8e328e5b1d2404e872c8e9325440508920882332cc6bb84111a891d1e716873d1d9e172476b473d8b8a173c76840e582ee03922dec5f3004a16f239dc00106351cb604f89ea8c97435432547258e4a361234ac0a30d291ca619389328e4f23c44a643c9898a0e841e883c88e4b0e5c6b047238ca6364a145c607144104e609c84d305163f6a390c69f1be11a5626386948e3f01ec1d1471b8c0e1814503471785b208dc1a4470d904e15e44294703898a217237ec6fd17051c062438db68dfb428c7ec46fb91e2206a379c2590571105e30284168ddf1bbc44482bd110d1bbe16182cd14011ae607d84a087d71eb453143dd87d60f741f38a728913122403e46a98036103483546a3827a197234cc3a30a321444313436f89a60cf478a819f02820dba343c4a5094e25121abc4c507a20d5a339c4c507a2) (ReplayFast.packedGroup 6 0x1a2c78682d9030220220d3c33f01ba109c40a82d906921b7c8f881a68d9f19c419f86ce8dd71dfc03446cf81ba135404a88a70ca6315a338c249098918ae7aa88f1145d0ee6263832b077103be077834887cf39c432941d59ebe0f9c0ea41cf84b204ec0e780fe8b5f397c21e8e6a86e7478c2c141cf82f21f7a06ec7f701ba01963208135025e1514059833d00c6019206ec671067a1fdc06e8321031213543298d7b2226135423740dd867a1fdc3158259026e16bc170813b1f9a073c88987432232123c05a80ff01d6145c01785f9050d009e06e83730dd6009a315c33d0fee444c315857a8d2b1fa44214671867a3ce43fb462b8c52008c30e88d3116a21022a6c023199e10f46a944a78c561b4a205c1cf0de50f9e2b6846087cb458411343bfa0c6194a032c6711f91014602880648413102c22e41bb877e06120acc12d19e5011e0ac8047041206ec47f85ad152d08261f28159808e1c9c3d682e5094e0b1402d854d066208241ac8695098e1eb44798159085a3c24550819508d2044c737420980b60b142a68209094e1a541f34209858a016c2a687ad21c601fc085833102e20b9418e81ef2196167410443e7894e0f9c3e3454d8f5a0b9418e854d06b23ce418389510d9e1e32393c04706ae0b941628727066212a43c88469022605b409291068f23131c2168a948e2f10b447c46fb80c61fe2367c737160a22aa12acb2f085a2512104c76f0eee1b3c35b8255228608222edc7d7085a2992023c0470bb60b1437d84a70d2a131c26d87410dc21c5c4d546fb808e0b1425483310f6e2b622edc2c5008e12a437d43e787ce176a2ebc42d108d011e16285d7008e1c9e02d894a8e1707bc11790d68e0f044c234914e8df70cc4366cad90146298a365c4a90662131c56c84db220e028c39b88d70f921a2c00a46bf885a2972348c0db009a01aa077c6d90dbe3c3438386fb01de1c9a2ebc05b127d12261ac8356858b01044df41bb9e720c1c0dd4041923a010402d8921058a0b94089831d05f73ce418388ce858b131c21689f083770b9418e86908083016c4908041098e0cac0dd8f090bae065c21684a902e224740a984db0f3e1cdc15d82c50d163c3417d801510e618044618321021642d43eb89c28083016c48e8041117e16b44e540418fae122200ac041002a05fa31dc09f190115be170813d0c460ad42b784608913246c2638488898b12a44404489885a273202dc48900b613144df918f13a5144e3278554898b016c48e43d78c523bba1e4c5130d95016e02d867c878f443c50e428d9f8e322a10bc575042d086646b879d11b1085e30e82c7051a1b3431d405b8912016c3c8918f10da28cc10c8a6b0c52298c3f183c311be085c1eb8a50842f12ac26b87350e16296c519861d09aa29441c083c70792085c3298e071eca3b0a10cca63065a0f0c46f9117013629444ca81c5095607bc11782190d7e1c1c262479180b612243c849118c3a210245ac4c30e1d1e468c787911099222e8658a2c9113181445a487d8b56298a02dc4890256016c44544c5898a0f5c26b405b89aa21f4831888900b607141ab889f0c52187423b8dfc8d570b144884489891219f650e84c50cfa2862244c4890d56247443688c1129b18a401189c90c3a27d244ac2c313911aae24487f710da0f0c19f84d50d56234c46088ff0c5218743298e53046e22ea355c8c10c52008c3558a970c3a28f2436c33b04b20b8433247f782561fdc43688d1112a225c17a889c8fef05ec3fb88949217131447943c39e3e438c046808b0785230603188c08913242c2448836830320bc0c044899216122248ec12b10fd244630e895e812300ac048490b92160cfc8f08329068e1b6478690cb10b5242e11e833f06a91b0e21e8d6088fb12ac23e4263896e021c48590cb0ede1de4367866d04c507e612b86d903f21b0c8be490b8b3a021c7e990ca91fb11a44e048e3863e46f20fcc6d70db21b3c78681f88b1f018c0b2858e84e32aac30580f904e1231e098914a8a9f0cec2a7483585fe03aa2d2c835125508ae29d822b0b490abe8d18e7a83c7078c1574251918e09444fb8237136d231e4e78a6d0476264a460d1170266180a1e1c383090e12140cf819d060e02bc30183c301d5228e23484051035224630b8f74911f02b488f477185fe1dc2441c25d0202427a43bc1ef0d9d21c6121823112d11ffe12387fe909f45ac4fc44d9864e136241ac1b712251b1e3a986c7217914063148501149920c626584cd154506ae16781aa8bb315cc1ec85d88887402415c40898886022466d481b8272445a402c1d305711fd617087f4900704240c347ff836e36aa3fcc06100391fd612c8cc88f7311bc0b647a9859e47ea371c2cf0f5103fe07f810f00390946128823f12d11b561628b208aaf021c46e4521880614820d5c2d912f106a60d481ab0d9d10661268cb8882f473c7f085bc86df100c20b42f9874212cc2ce8249010a3d1c2ab870905f20f7c36a4283880a119c25c84d10dc61a1405a836f0506452420c47b58c3a392a33dc4c921f517de1b58e1f09de38621eac2d3219d0f1e26483a1079e0f1a185c5e50f8903463dc88a10ff22254068835f0c9a423418e886d110e16742fb40d1912a1ed406887f50cf503460c7867b20ae225c185807f0ffe21fc40283d5099a0c9411980d08cf7))))) (q (q (q (ReplayFast.packedGroup 6 0x38d2020c4a90082131c02b8134808301043df894a84f30b4c0db85751b6a416473b426f8a761842136c1310619099e13682f10fdd098e0868b83201600dc37e42039522027c42d418184de04e20a4cf050f5104e61938766826304c44414121919606dc45d406785961d4202dc12102ee4082020c05b030215ec03383dd073a01041318081090210fa020c06700b606044318469080a2cac4268041107a0b3c10181390291080e3818b2b073a204c4268841064e1e3a0c0c27900ce060402d90ff00fe2cbc261804109520f7417c82fb0492137478887370e820bcc35a8f0d0dc2080c1a482670c8d0bee52d905b14c50be650e905b1431060613c806721fe01fc02d885b21961ddc2ce8705030109e613c805b07b909e6261827900b64434255885110b509e602d80410986232c25482790f5d0bd63cc885a84c723cc82d88ec82170b0430e83e88203145c080816c81530e843e0405b8152042c258805a8217042c02085450fc9042e08580a980ce228c1b8804111fe02a454b87c31549042e032810b00b5096e0f7816f04c502a602d841f1449019e03380a910c22a8482d8a9481df123c41a40a980ce03bc0548b2b0ab21bba054c067015215ea0c0c85d16ee216a054c4c307ba02a409ac0410cf903be03380ef0af6444c2ac911b064a016c09a8249068e19d436c4135867e04d2077c33f00ce010426a84c3080603bc2d386530c12364a09ac83723c246a442040ef87ba010441e8a1d05f22862033c25b030203bc0aa8135154a019c54b4135825e016c09a82f514c6042c1b18a4085eb04bc339805a826b296c548810b06c604d20c0c25b030203bc097805b04620ca42528072830303bc09781550302279417a89dc830327ac3f689e0826b019c51e412f889619040598485092204d409784350392200c00e417f8c1205fa077c2fb030203bc8878aa081df0604077886085f723e40c0c0ef03020d4402082fb0d161cdc2a984a50af62cac1f5884c86a30604077804105f60d44345873706aa09241b643558e0612621a8c041078e20f217dd0b115d220f20c0c0ef0082242c0c0427991c2204a12ac2d320bd0866171836481df019413c821905c60cec077421984f21d0c260825500ca08644f88a6904620ca423e427984aa019410c82791656016c0b789f1155a291c12b82fb0e6a2b8a17dca47065a21da13cca6900b605bc4f88279148d095647c8219894a019402d821921621a2c36c873705f6095459583ef09310bee2a984a506a20bec3a184c109b50d4688d8daf0fd50bee6d7879b1389096e54a8067154109560208a5b141642043f18a630d160f4439b84d684331ef447641978c3a234a0c0c81311962384054417f858218e2085c2c109bd03be332806304ba198206ec25705821b1a023c2e51f750106077817f04c2037402d810b0952011c02090bf0e6e1d0434586e10f36060412d89348303098406e805b021622ac13087f705ca0c7406e8047095242fc39b84411e7105fe3eb87f6821712a407787f70fae098406e80470986136c3a086e10082042c077840f0fee054c3cd86ca82171fdc172831d01de044c17d40ef84c2037402384c300b60104077868709b61d04370810b0f360602085c26101ba016c3fb8047098605fc077810b0d0e136c39b8f0d21960952085c42d115103be25480ef04c20374020833102fe011c26187f709b6441c39b8741025a3c34370810b0fea1e6c445410b8f360862077c2610fee12a406e8041066205fc02384c30876135426d91070e6e0494096871901de03b40858fad06de23320bfc26101ba011c02d817f15c61cdc34583e682ff09843fb84ab01ba011c57187370d1605fc07684d5087601041989107024a03bc3a086e10f361b32077c2e50f7103761a887f701de03743eb88ab0fee03bc1aa87070956065c1a880dd0b5a251c48790bf04860b648f44355832e0d4406e83b886a303bc0cb83510fee1f5c26281a9848622ea0cbc7f701de1f5c87088df0fee438423841958ede1de4784866d032900563458014832b065400acf0902e2065c0d4801481df0ec43fb835501de1fd478f84a306b20cac24484270bae42fc39b87411e1a1b841a3824311e2260a2ebca43101e2612213c4c70fee3c7c25184db0e821b846d743598fee0d543fa8f1f0946438426383590bae136c39a87371e123c3421345d78bb61fda1acc7f706aa0d64077442799fe222a1f3cb2712950ee629689330daa252a1aac355076303744aa90830e6e1e4c24c435589521fdc1a890e1098e0d5421688d886ab131c26d87371e1a191c440824311110d463fb90e10952131c26d87370d163c34324882f06a903be07780dd07620f9c1a888d107710f9e1d880ef01ba0f9c1a891c5098e136c39b868b0d290f9e40385ad10310ee62eb84c7102d0ec61dc88d101de03741a883e7098e0ec438788d487cf2294881870e87730d441dc84c70952136c39b8f0d0e6a3c243fb84270fea03bc31586be86a30cd43fb82e5063a13541f38350884f0ee4263870f0e2d0ee607780dd0fee0ee4870910287731fdc06e90e1030310b449c40ef884e060407788d1098e21541dc82d9085a2092213c67101dd069e3298e7281df1fdc0c0810b06420cfc06e8427034e234407741a78576242412c88ce83031b3c8e281a7098e22041dc84db0e6e) (q (ReplayFast.packedGroup 6 0x109e2da80228803010448143c780820b3c798877b0dc22e9c4ad43a591f21aac4694277a39a00520cac3a50b7e232c0ca8a9f04ee0f1a0cac427079a10042d381951252249c4928923085b165c1d08a16832b06543028d9309de35da200c46d0972103c25b816f0b7e06544938925124613242cb83a10ebe16542b983810da224641b484010ff610bc7a78eac832b12dc0a9832b099600540ca82d90d1a25d2213c5bf0ca2109a1d2ca2500820e945144015865612dc5d386ed002a1b5a1d2c8cb074a2a7c2688a2b078e0fe432c43a5874a28ac1fc842789f211b42d38f3714410e9632884b702de0fe449684cb14320e9423684b90cb2123c213897c874b28842d38605080623c41d28d6a884f14c416c86d9174d10664f6861b13890a5e55a8a8b149e2aa413cc61d0d5904e613c88d3118623e411f813884f309e437180dd939203744f842798db21b6c38c86690ea6291c0858a8284c7011c2bd9117085a444a049c2630976011c2bd846b04f2098c023857b099e11ac14b85a7097613d487985ed0b0e12ec023857b21e605943b2809315990a5e14b826285f71e2c157c6010e622cc477142978976011c2bd83ff21e509e67ec840517061dfc8514263808e15ec13180cf8082033a135c5a71b25098602085a7055d081e1c78460840701048d58a0883f301042d241f7808244fc42441ab808206ac50482d3132506260208a88830318143038976819f169c8d1872281130104728404783ee0c840448047008207dc87a832103121fd4067818083ef022413081f906be07dc41e897d143228ac2ba841883f307dc0fc883d1ffe28620fcc1f71072280c82d8a0483ef07dc597808904c24224076850f03f2181c1358a4712aa095c16086c10ded07e684480ed165e0d7c17185a70c0e09ac5588279136107de101808904c20bec14b8607059e109c0fb90ff03f23f9434241f98a5a24cc12481f883ef181c167843b0c52169c10382570c3a0c9c3558c3703ee2a52103c2071479109e21d86291222207c4af833d10c22174236819b0d5a214a1f7c4d122b50a5e17d843b04c2080c314832b09960b3c21d8297239a008c3768a47087a11b41568d5484070bec1308a9f0406207c4a5905b12a1080e19582cf0e2a2e9c25986d704063c2478742fb85f621320bfc629004504e60bf909702710ec6259871484c311c4020843b04c2140213fc0411371099e020895a84c30d8c13041f986861c7423f81f884c301041e8836f059e2a6c103c2490b3a021410390ca82470b3c0db82668113048c04490f5137e022487a812304c220f4597850f21ea0d8c4968a2107622802130c08921ea048c1308a9f04fe0f1c0868426878f28843558a0084ff0224091827e84c30224091826104fe022487a8123078e24b213fd0f51415098604490f5024620f208ecfa104fd022602081230112072422088328113048c044811d066e3ce4238411d8876048c044811d0c520ee4329847111a206041b7823d1ca50606020884904c2217a08ec0410e86121478f8a288113010409183ef023a2cbc557812307de0474597818107a20104172843b0c520ee47c3808912621bd44894089808202740448a4c830301040c08a1e823b047421f43ef86c6010409183ef019e0f42238c041145110fe020843e88830104067443f87de033c02088d110bd0fbe0208a09008220ec1e3892a8303010441d89ff076224aa08ec11d0301098602086ab107d047602080cf103a047441f4181808227fc08e892a82470fbc0c082610246109c08689f083030fbc21f812304c22a7c21380ed021a08c40c0443f8246098428783ef084e043453443ef824609841f78426885b0bf43164427897613443b2863f1e0106063038181148d0986020826113f10f2e0208a4c84c3048c21d83cb067e194c1e8823d04c218a41dc8e5284c344641308fc721fd0986020823d067e194c1308e5087cf010432b412382460f9c091833f23c2048c3d180730966216a091c6ef0796048c84481650ef90f2e1b7804107950fae020809f013a279a1e5c43b06c614021dcc0411275048e0918017077242240768b2f04d627c21dcc12313a22d944b04123802e048c1dc908901da2cbc13589548773048c1f5893d079624da091c3eb002e0ee4597812315620fbc8444123a11203b41358b2f02462a521dcc3eb013a1cf41dc43ef81da09aa1f5c837002e0fac84480ed165e09ac43043eb802e212c1f5884721fe1cf403f81ef0d7646421f5c4af10963cbc135877701da1adc3b2807f0e7a07bc3ab40178082005a135c40304d50f9e05f833f0e5a1e5463b43dd808227e21e8c04110c90f1e26586a4877329c405f80c110fa327a1d8c09d01110e760208aa686df0104537436d80822982091c1231541017602c805d1915044617e819e82030444080436585d601ba1acc56305690d5e0cb88fe86ab3184830818686a30cdc821434785fe47da196c61d1465066e7be905500b2066a095c8c5036e22ba020c04106ae04ac44f80410fee04ac2588886861b02bc0278c8a802b005436c41cf85c2073a13fc4af06dd006e009801a807309fc01c42f9865a1c2a097c12f0f950b2e25787f0858b151443641ff898e20c20e4c2c5137904ae0a9812a82ef05dc354401b8036072209ac0d722c5015e02b8c6303fe317202bcdc90a46) (ReplayFast.packedGroup 6 0x2bc0b785bf018216146bf82018ae63cfa0b7c5ab02dd075e19b8b2b2236075c0fac55506c9075e00081d71fba29142df80c10b0a2ce405591a502ea07d42758451088e0e8c2c685090cea3e7c10b85731c7e19d405583f316561494017861304021d6a10bc5bf0182161443a8f5283eb16fc2c285a30b7e03046b941d781ae2ce20d7c4550d3212820b7c5bf12ce26ac10b8a4082ab23cc1c088e6815f06bc0aa800102de12e459c80ab015e13440ba911b080a12841d180fb0a321444313845282df06bc59c809b002229144f589f513b613241ec83811186278434683a11eed05560d7801102aa2914068828d03ea075c25789e1118627241d0868d02de446c3b7867b13e907d64f882c912da230c2ba848283af29144f841af948a27ac0aa80d1148a27841d081af148a27d44ed838107b215cc0eb83250336451c6aa84ef1ac1075e0eb82db035e29144fa89db07020f64264894d068a0cec36b85810ed506be0eb8155035e034452281f508ce27c20faca452236272452281f513e2278425c840504a6230c8ab84b50a621b620facfdd13e106be0aa8a4510fe0afc0eb8a4503ea0b0c88d8c9d04f232740d788bc857f07d4161911b148a051c4e482bf137d0b0e52289f483eb07d4146ca4513d507d620181d703ea0a340aa80d1081e29144ed836b0cee230c2b0824b0bed0a360fa83a107a612b42df84c90806165c37385a3181509e6161852b118507d652289e083af29144e9415583ea29144f5827902aa230c4f081d713b509e652281f5035a276c4f589e113ea103c54f836b07023df44fa89c90c5215cc30e8ebb06ee3a120faca4503ea27c40d68a9f148a11b44518f7d0c5227244f5827913e907d652289da83af0f8c21641af912a14aa0bcc62b1b15057e1d68c70828b06dc23840e98f32020447640e58b32167454e40bb877605e40ba804d01750156326908c8023143c02a83d100220cdc269819f0282167c019860280e325ec3214055863e0cdc00884d3018a2cac8ba9172806700b4015920a8023122c008857b008e0c7c3b4801100660cdc0cf8485051a3d62019c0110af6011c19b831f02e6051402a9197090a124c7ac8c8d00660e1403b831b12820d3202ac0110af6011c0a2850f00e2418c074401180aa00440af8c8b073e02bc2b480e482bf0044045808d070603948cb8485093d039600880b30bfa02bc03880d50a1e11cc0af4011866e0c7c0c2818b090a465c0cf80ab002204240a84055866e0c7c0728185031612143a19197033e00b402a40e5853204bc19b808d086a022c1c280e504ba07d428c85110c4a20120afc4fb066e0314287831f077218a4766815f011a10d404580e5150207d42c88d890a121444774837d03ae3dac74a8dfd1d6a0e9c1ca83bd07e1057e0c2818b02be06ba245c50f0a0103a6239863909fd039619b831f02e603948cb819f01d2004418d848b1919039619b831f090a124c0728c8c814709dc26d80a303911ab616c827e8d2b1a5426046a986de1a9416784708d4b11041e8469585b60dba343c48904960fa2163c2c70b291a168e78fe08cfb0b040e285948ceb1ca43a385cb0ba63bc22c7c1610b1d074e03081d28ce707ac0f28d471b3233f2205c3390c46102a338c50f0329010602088f48ccf0104427425180820942332c04110e119860208cf681a3010406845578082155a280c0410a0100f6020803c8caf0104513463f8082461231cc041234518b602091c28c57010454c461b808243b2308c04123191826020898687e301041f845db808221ba2ebc041123d16d60208a8c8b67010442b45a58082271a2cdc041147516560208a308b0f010454945538082254a2a2c041113114b60208a668a53010455745238082255a26fc04112911376020893089b7010449544d78082296226ac0411429131e0208884898b010450f44c380822822260c041114112c6020886a8957010443c44a9808225e2252c04112d112660208912891301044c944818082237223fc04111d511f602088c8887f0104408443b808226b2217c041116d106602089a087d301044db43df808228fa1e3c041134d0ede02089de874b01044f342c18082273a14bc04112010a4e020894e84ef010450d426d80822ada0f7c041153506a613690fe832f1944844864e811f023c566419589763c7c049414987020f647534139808229341608a28824712ec5f3410b80420dba06ec4b7010e432c2ce83a10eee1de4382866d076e23dc0c14021808203740108a2311f60b3c798876f0ef61b243708ba70b66255c4f985450c8229241dc872e8043037401088ff148a2a7c512892f059e05bc2948419046207bc2d986d7210a1bc4521402181ba008451288ff059e2c8454b40dd81ba042c238806500820b3c4fc835b1535042e0208471078e240a06ec123148a2a7c314819501ba04e45228a9f193a1ea436d86690dba1d6412584d10cb20f340cb810b0b3605241498a7e821728f40858a78832f0b3c0cb83e911cd03765228a9f193a06a41d280dd096e01ca06eca45046203720d4c4d1153e06b4236865907f23df414b4149849612d41e980870b360e841da87090dc20f7c0a4412384ee0b3c30381a91e621dd43bd86c50dc2048c5d38916835309dc455832b11da16740d4866684ef054c465892d0656132c4be82d904ed))) (q (q (ReplayFast.packedGroup 6 0x56e86c817882430ce40598c8b05461fca06ac0d520c609ac090807103d2418c15d86070d022882090c1e905c60342073d0c309f1035683181e900e20b8c15d80d501ce12ac2638545036e09c2073c1e900e2035483186391e321dd433485a702f60b8c15d800708f218f466183f50af2149a06ac1e920c6169c038864d01aa13bc2c287fc81ab193483185a702f60b8c00384b70576035451586071e5e1de433680e704e203e483f81fb1979039e2a8889a81ab418c2d3817b05c6001c15d80d5113a41c451040d581a2181424180f31982174c65e4071a0c601c446581dd024219340388205120901c603881dd0242193483181970b460354515860701ce03940ad40e7948a13ec7ee8b470161035606a860703ba048432680e50c8a1dd434181e905c6034432681970576039a0adc5a71b0d039e076815a81ab077482b807f0242193483181a501aa1ddc3828a1909661cac50e40d5a0c6432c50c407183d20b8c0ee8121000219342c284e709da0ecc277834b0576418c038817320ae065c045808d01aa27a40f983a30942039c08f84230ff901c603881558aea091c7194071915a22c445986070ae6165c25980708243029483188cb20c6077467080a50242181c6ea85a720f6181c09088ff1176239c0aa87fb0af2370c6e0823f87923f820eec1dd014a10020eed0e503d20aec83181dd052e28ac47186070cae18ac2d18a9d0c8a374c25987770b4e192c35b920505ee1a720eed06303ba0494058840111c613ec31c85a708e209fc0db8d0a83bb07a4171906305e208fc04d840105e6077405884fb0c72169c2398cf083bb0b8c068906311c60a8c11385e1009e2d1c27d86390b4e11cc0ee8cc3095203d421d42f3813607a417982a30296050c11384350bca036a179c1e905c602c4019806a85e304bc200423f847e07a2058c1e905c6418c86e80b105e908fe15d906304ce11c413f81ef0c0e1f640db859d09664334325876f05e242ca0f4d063067240cc03781e90802193448288cb040b2d9445d41e9840a0eac0f48fbb0602422c04d833905fe0acc092850d00de08fc13386071e621dbc3ba8f090d8a0f5417882f287ab1f640cc42f387aa09fa11fc64d155226ec4ae81b705a613343038f310ede1dd478486c521920662102c3ab040a2d944d5420583d23eec19c82ff05660c04286908b0756049404d83e3099a16643aa823f0ede1ddc78486b703320bcc10289a487c72d9448b43aba0c601bc1d5864d145616643aa87770eb225f450e82470bb2284a1d5d06308e10e2683885da83d307a403741eb885e12a483884aa83d3418c670838903d619341d583e31e7a07a21f1c1eb0c9a03921d5c9bb067240cc158c8bb134a08fc4d541eb867240cc1f882b1085e10641f4823f078d07a61f181e91b5207ac6e741e983d2079471f42b1a0c60ce47dd82ff056208841f8838905661614670862b07c60fec1d543f1a0c60ce467090330bc209d21f1ce111cea079c6d943ab875600140f282dd1c1a058c06843ab827a0b740684275872209d46828c5b19f50e7e19c909c872310bc2d68418870b12ac21784a920de0fa21b2c47d0b5a135217ac3390885021e17a85b3010e10fa17ac085010211fa074c0e905e9007e3d0801e86bb40bc27a433786de0ca41ee432d8ca618e485d431b81e61312161c401053607ba130c65304c108fe25b8087047d081612382048393072453842bf890e365a146c3ab1fcd09e6314802304a31f9c4da423f8b2e1d8434641c990fa274a0d6c603078105be38090f2829b044c47e4149a1ea034206fc33901bd03be1958662815f091c343405d829202bc2df805d083e19040778151072103be32080b3066e193c873899706a501762df864f0b7e0304333814901de09e4726805d1d7e053477b9059046a07220a6c3970b9e3a7c89a8efc80bb16fc02e8f751f02102477b85cf1df905262df8655029a09e2077c2790b7e03bc33381490caa05362df823e82930cf428940ef8b7e03bc19b851281df03bc2df80c102dd03be2df86551b1e190422584570b7e19540578279009e3cf4035803107f6053443d40af829216fc057806500c6058c0b3816b0cce03040d6833719160d340cf80ef0c0506b632a81ac82df19546c74149857e16fc057816f0c9e05220e4c4a50ffe07220a4d1c100de29d401e8148847f18ac2d183fb029a3b620d6c2511c9905be13c80af0b7e05341fd865502de00f476a416f84f202bc2df814d07f619542be862b1db105361ec83e30b6905261dc85851df502be0a6846b153e16fc13c816f015e11b40d68a4501823df4146846b0c5208fc0a48a4b154a0d743ae86e10c3d05263da8a41070205242778ebe851b16fc2d5896706361aac550414d8b7e05bc057823f153e291414682c30c520cb44b3814d06350cb652280c10b0a390218dc5ab148105be1618a9f02de02bc52285bf10fa030414686290592161477a42c9865a29aa161c46b057d09e613c8188857f445c40d80ab081a1bea10bc23f042d04260d684d1097615a408486030a090a362b982798b7e291443a80c11b1e16fc0b7865084a7173c726423b8c3a28e20ebc5ff154905be00891a5015e13442df858502de1d0c10081d70b5619bc4d588f30476418c50e843901e232ea0ebca450b7e03042c28d7e82df075c52291a5024a) (ReplayFast.packedGroup 6 0x5460a8815680cb062403282ec8313291409780a882af1904027806500d504b61b5801482533d6404940bb888202ea08cd1cf01bd005653c8129023200444a1831f031204b43268353066628e4192908901da12ec00a8a7f20da133410e80d0825b2a2c0c48119025a29e465684b320ae01fc3bb87050e5629fa096c59714f1049669785cf1b0904665288119024a085c4ed4119825a04940c4833f0322239c0ca80d105b606a400a89db14f208f409289db065212cc08c8073142504660c484b302ae046438e41a9825a214a0c8c12d10a6049453c829b0d161b6420d865b12c5055e0928190825b04b40928a8b02ae06464ed8a83065243420abc18907f206247ee8014825b04944ed8237133d049653c8125025316b44734125824a062453c84b30e2a07c45094125831200544a1833d2226224c09288e70506446c541848d147104960c4801512860cf48898893148a214c1248ad3192503c605e869a81bf3bb4772862f1ddd005600a812d11ce2a140c8889301be284c07882d5024a250c0948156824b064444980df14260b5409688e701e2062409291a481bf418c06f4191802a062409688e701be2a7c171894303522a2c102885300aa276c0c88a7e840b0b8c0d48bfd151506a63be8188802b0054528412d81be00545288363031212ec64680ed0022250c542889300da01544cf89db05ba46fa00ac99f150a062416c833f002a250c06f8a9f025a12ec23d8a1306aa0bbc7a4412d81be239c25b82d9150a00544a18189025a0ca44ed8a45093a214a096c2d9150a00544a18189153e224c1a286db0d0646540c4833b07dd005619587130996473444986ed150604b451c81a911ce198c00a41a98352011a0f8c1eb065623448e68a8283d70b6c0a441e9914e1f6c40c41cd810a0204474418588e214a407c840082ff05fc16b82d1098505fe24482cd0951010602084b1098e03e42a2404180820c6c23e40ff86f648341bc40df82fe08ec54240b9848620aa054c0550ca634bc1c8824303d1003e00780d50ca5003e06f81cd067202a4447800f01fe096417080d71ee2233a054c0d50152178c170818501724114038890c830b1fd4170827481530f3405480d921fe11bc196400f879a035405480df039a0ce444780d704520c04007801d01fa03640c240df8672037c06a83cd060207c417080a901b205940c240a980420db426b84c303d602a20f8c1f113461bea0fdc4b3076d039e37d840d01cd07e65958500824b04940ab41f783f2027c1e381b704ed07d63038a2a83e70cd427041eb8aae135a0f4c4810b5a135a0f3c6a5028e2344239865307720f5a050c3eb0bae028414941dd8db21a2c16141a5849207da043c095010e31120cbc7d909b1064e220829b21be130a09ac617071d048615f80e780c2163a072c33506a60c0402a813500de03940b584f881cb015419a81f481bf035c11140718a16485a02ac0d500aa1df4072812100e2418c67080df02f2181c0734179879217e2073c9bb05a606dc6da40df876633843be8fdd0b4e181c4dd82d31b6a384c0f38db91ced0156090860705c6039406f80d100aa2a740bc890480ab048430382bb01aa03941d980df00e2186486d9077094612cc45980d505c6193402a80e681cb048430385bf00e2186407286450eea19a412a80df056105e6078879681bf048419a80d500e218641af90330576037c30380e50c8a1dd433482010c6d037e06a833520660aec1af812100e2186406f8a9c8243418c0908a2b0b4606943e6897c8243048406a906306be232a02ac2e300e20a9406a906307f2193402a8ce11fba1594802817c8243418c2d68a1881ab0354038861920c611c40f780df89661d8a06ad063017711c4169827e816302c416a82d3095502c625482dd098d01c605d81e905c6418c03880d1016216fc83880d50b0a037c6c284ef1ae10356038906303d20b8c06a80d1024202c483884b705763f742df858501be359469285d10c9228943ba812922f1037e2b9857512e502c6038906303d20b8c06a80d1148a0ecc7ee80b120e228ac326805509f2411c06f415b9c7e170c7204121a0c62914496807103d20b8c83880d080ab0cd41fc80548163013c058405580aa19342f883010be614cc11287dd0b05037e4968a1d144a284c0948381051a333205dc33901be064c05d835305fe026c0f4807102b60b8c8318121057208840ee8ab90b26035c2f8412182f60484171906302f1064e04d81e900e205ec0ad812105c6418c19c830f043e0ae40bcc12502f603441b2855107121a243ec8192817707a41a580df01760ce40bc829f0e7505e60f4834b01be02ec19c85d502f2089400082a082f307a403880d502b6037c1719063067208842ee85e1060a0ae4670825d0faa0dd40ee90b90a8d037e0f4807101aa056c0bc82f501620b8c831833901be0d4c180908b0b6233840ee8ab91e32164c300825f050207ac2f1867e81bf418c0f48ce100e203540ad817905ea0a74058817b05c60ce41a58197111e08a43e28315062e17b42f581dd1e32180412f80df03d714f42a341dd81a212dc0bd87790cda27641b241978bca19fa0bcc17b05c6418c19c82a30446089c1808ce1211a178468a81ea824302cc645812105460c040f8852f061642320add06305c6193c0bd83851a5e056c68782470cad)) (q (ReplayFast.packedGroup 6 0xb9404180bd01d63d7c2c282bf080a0ecc2d381f523ae076472140eb899e161484885a703ea26ec1108d80817b05ac0148043010629d40b091a505c603ac1008221017a26ca075c0830b0a05840b581b30b0a2ad44da82471a4902f60c28201044205644c4408380860b940b28029211205840b5864d212a086c04184f514ea123c0fd888d0c9a13e404785a70179020e021802902d619340b29089212a13e404782e50972169c04180bd817a17a482c8056817b193406f408382d6058402180290c9a086c53a40438052059402180ff008600c4041806900a605840b5857b041606a2041c043017a00a40b5816507f206fa021c0eb017a010c014816102d60594090808307f205bc156809f0d0a071a090c4b9111a123c15f840509ea0ab42f6809e810703ac021812102d6020a0e3c41112a902f6014816102d6059405e8585008605ac0c28d70810707a404a8c4c8087020c014816b02ca010c0dfc2bf03f5010e02183ff010644d406c80e78eda1eca041c08300861612041c08302d60ab404f40838052059407f816b02c200a40b780430b0a027c5b0838f0a0e020c0318409037e1eca041c16b0086161404f869f00a640dc0c78f3323ae31fc09a8082813f039c6b8409d9a8a08f46b1408383b6345404e88208087010c0c7802902d605940ff8083013e09c479980d701a6018c84a82bf042a179c0f681c7041e295a138c09f010605840b58271013e020c1568043005205ac2bd8a5f212a0fe452b85e104ba146a138c2ad188206a204fc083055a05840b5809f1ae206a40738031041701c41bd409f8106010c014857b1322297c1fc822114ae09746b2408383fe010c0c78121005205840b5816f040e0fe4047906d1e6617b463f809f131e294c42282210106313a04fc09f109903fe01880fe83ff010c0c78121005205840b588af11ae08840ff816f040e0fe48368f33101a17b431d41ff91ae0ab446d819581aa3552021c18f024200a40b0816b02ca010c79980d700c60afc0b78195055a00843ea82e104f218a44a681a9046e082c55240e79aaa08946a2404381ce0ab4021812102d607fc314807105c21b4c10e870d1ae107fe195812102c205ac15d81a9004615ec01082e104f20d5c1a08a9681cf010c014816102d6133c0b783f901ce118402988911046348a073c2bb20e642440ff4043831e0484014816102d6059415d80c501ce3ccc021421ba0da081e243870120e616da021c32b008631fc04f82070d5e2a42073c0c50af6063c0b0816b055a3ccc0d48c7f0c32027c4d5822101cd083e52a8739145a45dc1708a02840f473447741ff974e1b64841886083f700c40f6837883e33acc76582231d2507b625c827283ab08ec1128e8a83670ab40f8416f899e0afc0dc816e832b474450682e88087133c0219090830b08841008914824300a40ca810782ca12ec78082ff0eca05ac06c808b024103ae0b2816b02c200a405ec0eb07821a6c0b2816b02c200a407584d1033e0cf405e83c081d713440cf83070782018c06b8603057e03aa014c08105c6003c1e8816b00520dba073cd71015b3104011402984fe093c691400f84fe020417182e102d6059400780290ca602b411080e71b0a08fc10740e78b4e18e40c28cc4815b01840b58165015a0cb2007c08105c201840b5822101ce169c31c8ee120b216141168377020e3acc7498afb0446003c76540e781020b8403082e302ca04c408580ad886a402a040c50101020f4405682e519c2018413f816102d605940ea81b303da039c1e481fb1eea0ada0fdc3c91f9e081a0f6c5a70c720e1c0ecc96f0fc106ce11f820f19c2169c31c81079b9637ec0ec8e3881cf101421984850b7102b604083d104fe08840f682e906de02b40b583e71ae200fc6cc82270bc21e22056c16100ca018403182bb013602b43ea81b301ce041c0fd84dd0a461aac2a941fb83fe090c3e841ed84fe0aec7c381fb0b2a0b0433e822f044207b435886bd05f2086c04d85a90ca609ea0fdc27f0576186c33281fb04ee09c20fdc1fb215e16741db42778cca071430d83430dba1acc11081ec84e316941ad859a810309c413f824505ca338467c82e5018a020459781f78b4e024631c8d2a81030b941e8827f036e11f4040809103ee45b2048c1611656322c53a83b9012109c622082e881230244634426ba0e6266200ac5770029097e1ec801484bb0f3c00a425587da005211ec39b002908ee1cc8014844b0e5c00a4223872a0052110c579002907c60f88eac82df11ac0b7404b8ab6012a094cbeb0251069606281a483770c840dd421f82a61f4a084c0fd0211087619f8020827f446409f409181a6024210cc0c50ce1085e0628194840b031404941f3896e14c20e5c3390431012e025844d0395010e25c8043080a3c4c2b584311eea002c85141f199de10f477141a9884e334204ec09d0f0a241a04ec09d013e25920c8c4cf06b906261ed801482b71db48f29151084218343bf837a82af19d43a3815b0e8e171c2e68e46829f013c8b48773029d05463ea82268093012400a407b80f6036a097c0150e4a354206ac381002902ce302828a80cb2914320841f00ca03542a48a4500ca035419e834d060207ca032c41f148a02cc03291190a01019620f864102a22914068812f00ca055c1c882d7048634720abca4506dd) (ReplayFast.packedGroup 6 0xd405a806500ea038e33281b880eb023425d807501c502d602683d0806b0684026801101a205fc0d083d1016a00d20d0c0d1002201940d0817f0372199401a41a189a212ec82987650a0a0bf4055802d0a3d038e29280d903420f040718f00838f004410f404d809a013c0668f8d0ec9013626883c1033e013417e9172837f01943328299037e0f0c8de814599f2051413f41bf802203440f391bd05ce09fc90384708373004403281b90786079c14c813f100202ac24281bb011a153a0dcc489058208bc1018ce119f106ce5c49039035335246be82251ab106360c681a91d6e088c76741a9847a0894752418d9d323a0411d8e8882933a4476e82251d5d04c612a8130820f3b041118ea080e70694277809e80cf12ec03380731eb201fc08388d1152e2a9455683d30742476a083c07300ce28944da88e30f0501ce0398a6a80cf01cc55a806714d60fe40a984bb191a193427c847508560482033c0d1156a0fe40a48067021a18542d3810680cf42240338a6a82f70c0417e9163045240ac4634107821a059c156826903e101ce0bd810712b2019428189f5046206a455684af00e61be40f58a24820f12ec1958a9700ce041c51288d117ce0c8455680ed031a04b44da854b0ce6347a083c067152e0cac28e87a50db1019e25d814901a22894083835500ce26d20d4c8ff11a206a451283b1152d06a64688959152e289403282cf06b627d20d3c50710d2004c7ba40dd931a263c06e88ae80fb0b8412c807d0a860c2418088cf02ba45ea07ec0fd0ec905f6134828903f504660d48ab480bf05f402f806c818709a40a1405f8186017c25c811909d209a427581439aa235bc1118d6081870464228805f09d2446c0be805300d6003401580db071e102c061411b9aa2361411e8d6e8233017c25c826900be052c0be805f097204642428487040e1d340a1845b034e046c2bf915c82fb017c235813d040d052e6bd84ed015f02746b8405f8d4a017c09e82e10e92017c09e8119090a121c22e8469097d017e08c80a9015e017c0be8653029505f6350839306c1052e057805f0e9a36146978d1b03c209fa057c119015202bc0be81b30bda0d3c19b81190bd212fc20084a30d2a052c6c5836f034e07bc8f984250dc906ce08c84bf20c6194c0a581a7084a04ba0d3c485090e06ca0bec3bf034e02bc08c85f5004a052c0dc86230c420a940d1853f02fa0e420dcc485090e116c23c84250349069e0d38119029606e42c18539038e0a940df41c782960464242848708ca0a8c0dfc99d072106e60d380af0aba44242f841a78ca6069c311856306c1069e12c86530b060c7416f91e2834b06940d38d470446355a0d3c23d047635020a5c34f0d2a34fa057c64f007b0d3c1368585007a02bc7224119897612f40d387f508f212142438119054e06e208cc4bd0976418c3fa84790ca61214243845f08b6052c7c081191ee906f61908b970cbe471a0d3c4bb20c61fd434a84bb097a418c3fa8479034d06de296812d09ad06ce7e1845a80831994160822f0911001e2d38041000e330a0d2cd531a8608946b241939c66062670c82251c4505e617e90068273033c0628086823f11041024101a416481408f40ef849209144ca40b5816a457a06ac0231a6e18cc6b840cf848a09fa065c0c50d4a081405a80ef018a1a9410280ce818f035423480cb018a1a94063810106c618e48a084008203035423480cb02d6031435285a70c7204e469d40d58196031c06a82e30a01035608080c70196035428041018196031402386a500e21b4c0de82748197031c0b5846b0ae2032c011819301ab325419982ff02c60aca065c0c702d61df423580c5008e15c43148c9520c6482406a4047808e15ea063c16702c605ac0d2846d08d6031c06591cf018a208c08085f90cb9032e0628287050a474c8ea80cb05fa162a065d0b50201031e0d2821708da02d406285a702f2031c7998c84818f031406580c71ad6023c62941798302093c38d40ef849e126425480ef085d05961118c788263062455440f19fae059205ac179016a031409880f1167104c60d9813102f106ce05a80c501e2445a0bcc0b504660f7205ac0b502f2093413641a98c3a293a0bcc33d22262a7c08080c5067a444c2bd8f39043202d40cd80d5848a093451589a91172148406a89af08da355205ac33d018a02d454f911302f21df453a857b0046064e12287e682f302d419e911302632a7c080c0c50af618a401182c9049e1f9a067c4810326135a05ac5590a0202d409b8131019e020c0804131826e02d42ac80c50d4a0b8c0e5810102f218e46bb40cf818a02de35280ce816b06a40629119016a02dc3a18485091e04dc2ac86a508de0a240988517006210dc0d28179039506a62ac8500830b0fe42c241659ece0ad20accfdd02ab358c6b882ad04763552090cd6f1aa208f411180ff1b090476195832909be01941db40f381e6047207ac1b705a203d4305909b0595047608e88f081ff08b46b040eb8c1203ac24440f98b5a07ba075c609058d02f6235821c810705ac041858501d6055407581610052010c05e82e502ca422417182bb01fe080445d897d131612dc79890a70eea03e433489b1105a18da07fc6011e260602075c083137605ac0b0802900860b9404180bd01d6133c135822100860b8c0b581610052)))) (q (q (ReplayFast.packedGroup 6 0x5e003836f04ce0f2c0cb84c0800f005c00388d10115001e0038501003a005c00883d1118211e200ec01107a201741368075000e00cc014830d0a020d442cf814101560074018809d1ae2358c6a28f8104463552019c017000e00441e888c10a0100a6014800705d900a600883d100ca001c7c3801107a2005c783800700ca194c07586611bd1005e00883d100ca005c0208ce10289005e00381f900220f44670800700ca0c340e880b105d61d1413f4011819e0314043801707ba00f400880170142031405f8c77047209fa00bc03d063e00440628fbb0882005c7d491af00523efc0804029807a0b8c0404017807a11040148017007a0294220831f018a00cc02882270bc20f8413f403d818a01b40659154806b18b4003861a80532cbc03e4025806a00a401283fd00ea193a01ac0290002009409e84cf08d613b401a803d0e92270484885b7005a017c24b805b012604a451a8faf009b161404f4035815200a401284ed08d6133c000813d007a017c06b80630e9227042db8497081a016c00dc01b0df500a609e80a3004a00a403a83fa805300a483d83d1019e34ba014c13d0146470405b4025804a429401e8029006a23f408981ab1a7d00d60128029006a04f401e874923ca050a01ac03d03560982014d1c1004b04f4014846b009a194c199802500c2015401a8c94804b0094014846b08d2059c32986e907a201f606781f6809b0b8c32940438b061b4c1ac4029827a00a4230804300fa00f4026806100aa101c801404d866600f4819800707a23ccc04a80cf0176013203ec653008704f40b74029827a00f43a44025804a02a45cb85a7004a11ac0008103229d00960128029027a194c7d6805505c6400c1e481d280530f4406780430d5200a468e40438d4a169c171813d0e9211a409e810908c10096012803d85c6010a012c07d004a169c01e802500fa03242d391cf027a01d408286a303a60ad2082cf610afe14ec2fa40c9816e0ccc2aa85a6804b01f409e8469020a1a7c2308109027a11a4848848508c2188c310840523820324089860d007a10c40d18b8100ea0092064cfcf1c760322082c07d0c7e01f409e8771056a18843118105021201d408582591f9a0dcc2de410b9c7609bc2fa410988d218841e880cf029a3f3c71d8192820b04f43a4407d88d604f410d405f80be41b409e813308d6133c170874908ba125c02f90f31382043c03e856f02124804082407d85c2096409d801d159a000c03e410980be0b8409e874921e617b41348072820704f423582e10e92118402f90f3043615bc13e81cf020628d403a85ed1046064a081c2e10e921a9c08282ab03a60d3408141058d421942081c73d032503de433825f10b902d64268daf108102a623384cf027a19ac90140a388d6086a044c3c51a9608946bf407587f201d41b7808907f20f741fc82bd03dd02261fc81ef07f20f3407b83f90112167486587770e0a0e7425e84b3079a0e8485483b506d201fc805818b020a0bf418082290bbe06ca03ac07507f202a41e68267002203da03ac0a907f202d42598089079a063c0b8832f020648144688b2f0fb201fc03a80d1024e1674865876f0eee3c243828199076a028c1d0825710ee0e92081c0a907f20f3407bc4010966040c1ce40b581520fe41e680b50802042402a800701ee12d40818292821312d41ef8103874241a207bc0a907f2100483183dd0662096c23840b581120364902407580ea0bac07040a987f207ba044c3f903de0fe425983cd0b3a432c3bb87050a5204b4044408da19607ba044d0a9073901d605480f700aa0fe432980750bd20ddc084808d036e0b641218e1505c20222046c3770bd20fe470f8e9d0486167426b407581ee0fe41e680b500ea0f1c21d808d083243341d084af0b3a42aa05ac05507f2194c05480f701ae04d4134800f016a354416c81b6815303dc02a83f90206194c23c8ee5065a096405481bd1d2e0884046410381ee01541fc85ed06ee040a084c419011a19e2081c4791d2e38f40db8243011903de07b83f9015103de07b839f097a036487f8187022e01aa07bc0d9060246d2071c0d707c903260d580b59cf239741128e628123389c1128e1e811b10ec0968418800f0234003801102720f42003c007011a054c19d911b0af60e740cd84770329001e068808d06de0f440038091019e1aa40ee834881232344102408d800e0c4c045c0f9080100d617f81e2800f023401a808b2236001a046c08b20c6446c231408b8676444c046803501150236162918f016d022e09b833b011a325417180f7068e15b404883d108de022a048c06503a5023608580b68117033c79c863909f9001e31c8473000d01d6302843a809b317c70580c9193500d601a804d09a212ec13181090eca3c04046808b07060442026c0350022047c02680b507a1013601a8011023e0f440dc837107860134693859d023a43442c3404d8456024201ac0d1006a013435281b9016a01d468e82d704fd01d601a804d0d4a0c840dc81bf1002121405a806500ea3444071813f0cc1038e0558525037501d655d89d503a1013601a81230206045402681470c06053c0d6403580ea00d4062804c806b01d4062803501c614947c6804f033a134c28040e380ea031401a852522223e3203ac07501a2004417781c71a3902d603280e280eb) (q (ReplayFast.packedGroup 6 0x1404e804d00a202bc2f39135003e0344030801d011601fc0b3816b011606947b38fd723ae006415a8287104e09440c080c71c9d01fe2c983030a76183c2fd807f220101de04c8d4c80c3001400f80d100a200741568005003e034404580af00a244d42f3806502d6059c03b80b100c2035438d406180c2059c0b5808b00a200742f3804d2266035405e90d9030202a478080192212034c21a817b03a503568ef828680ef022c2c98303013a0134028853b0c1e01ec2fd401f803e02bc0028051009a179c89a80d500ed02c605880dd047a088c75c40dd9d0608ec74d40d5834a164c181800100f6112204ccd6b047a360203bc005015e01442f3913500b30ab40d2401fa26a02bc2ee85e700ca001404e804d00a2069402c82ad0002164c18181a5011a11240a9859300021a7c21480d503b6089c04c882910160b6c00f405980020014028804d013a02bc2f38593060644d403b81a500b203747bf844881bb02bc2f39135000a014424d81a480ef01dc0d240d58b1a44042148177001a1cfa060ce21044a385a058ced303aa3aa2057d135026215f40394021883a0034010407b885201ec880407782ea02c40cf805909360cf48128448800b01dc0028065026101de00280650b0a44d403b8126800b001406080af00d9030606080af226a0ffc093801d0559030605791350bd6179c093806d005a0ab2057d1350ca2179c051c075015d01de2c28051226a10241c7809e80b71614043805b005300a41bf809e80b7021c018837d0b760ddc012802906fe1e0428a82fa809f021c050840502160574335402d80ee021c050811f00b500a601480c1010e013c02980250146027a014c087010600a4016816d01ba11643a680d481bb021c6aa40298142021c0148068819f02840438029010210143a586ea81830284043802901821d2c66e40c1819e028404380290182020c69940cf86ee02840438029018200c475685bb0c6a3aca060c03119bd02ee2e985d11db9028e230855f0142082203fc00d002601a203bc74d0142021c07c845b00ee1e04050808701f21b4c22d4077810e04f407c811480c7003435c4057864e1d3a01ec405021500e67658ee1047a3a4a010d10109410076043805f000a02ec05280871f0a047a002c5e70af9000e0308029091e02847be8003000a008409380f7021a043a002c00300c200a40508f7d003a00142d4802100723df402b40398bde40d40934021842a000c030802901423df400dcd451aaa088c6b140058006017c0028da71ae900160018061005202847be803d01060074069800300be018400280c101461942002c0290142001403180611efa000c093837d00e2020c2dd82fa800b000c02f806501060074069807f0052028424a8493090a123c0318061003601dc088803901da044c002821d02560c8c25b818301ba1a4c00c877b036a0aa41578646803b000c01480630042007424782130222033c089823e803b0084001801c80af015c7628e331d5a0ef42e58aa880af0804832403d9dbe3b2411d8eb08043000c014802104d2017c03080a11efa16140394021800609a402f8061005202847be80730006017c03185e71a12015a00dc003005201840508f7d091e017c0918072800700a4248848500420364031800301fa006a010c03301be020c014803d00de01d403080a11efa1214538802102b6027a06fc0750b0a020c014803d00de018c001807500c202847be8135081244d47bc819301be038c9009045003204ca071c0750812038c19c844f0b41037e29d807101bd04d60418029007a01bc06c8063000601d403080a11efa1244242848f026a064c134837b02b6048c87f8f45043a150c0e48d28826b00a401e806300ea01840508f7d026a0dec7a28d72826b05242e78ee48267092c11a8960826310241c74127824e3a1c73f823b1d1d049e0938ea3044a3b12093c223047a3ab2051cfbb00aa06d40bc40078146001a07ec0fd000d048e0be800680cf019c003407380e6001a08fc14b000d02f605e8006823b086c0034117a406001a08ac5b7000d04460f68006821f07ec003410b911a001a084c16f000d04160c8800681cb03940034103a182001a080c47b000d03e615f800681ef158400340eb8e66001a073c4f1000d033e3e780068197114c00340c98632001a05fd089000d02ee8798006817341ec00340b79fa2001a058c3c1000d02ae3be800681531d9400340a59fba001a050c4cf000d027627280068127138c003408d88ce001a045c46d000d021e2358006810312e4003407d89a2001a032c64d000d017e27c800680bb13dc003405b89e6001a028c4ef000d01362758006808313a4003403d89ce001a01ac4bb000d00ce0c280068053001c0148d55006619646b1826904463512019c00707f20364026913501cd00a63a68007005219642798269029500a600383f901b20e3c204923b0f6500760ac8006802f35f462783ad1a8d00468508006801f04c407b40078052005c1e580f90802001c133839d0fb2003c1ee8f97003a1a5a007c01107a2001c13380e1011a1dbc7848f99001e0342014c02920c6004401483d100aa0f74019840108e2001c308825b03dd00ce008802907a201541ee831f237a11c43dd827e80530dbc13f803503de1ab405c401d9e1a023200bc0eb00220f4400b800f1a7d) (ReplayFast.packedGroup 6 0x186134857b071603c411691cf00ee0184011403b810e0ab402c807502c6021c2bd803b004501d6043808b00e23e7c09040598116005c134816b02c6004404380590b4e01d41168c41015a01e47348ce70b5e185203cc6311ad50166045801704d205ac0b3808700f2457402c4079802e022c04391cf0d0a01ea025c03500ca040a01dc6c319ad00de01b803b015100fe6668cd30476333a017c00d08e900ae813838d03490036045806d011a0ab40064021802e036c0298b72801b00342c2801700420692006c017003a0014045800d0027012c01787b2801b005c01081a50056022c0688017003a001401f8065001a23440458012801b005c0e082ef043e003468081fd1ccd00860458031009600040408045083a008201fc001008a0204049803f083a00c4010c37b0a12008403c84a0807f0234156803f002e007403280438b0a069201fc08b0132010c04b88d1007e298c12e8a5a812f022c0498099002701ac0098096808701ac0298042813300ac049c08b0096005c017801d000a1eca025c0170d21011600b804a807f085419f801105de16243a680279a62088c6994011810e022c013816b0022024c1bb822d013202ac0b1803f094e008c16480451b4e3542022c25105b238246728e551cb2378411b8295087a011204cc5850127022c134808700e901ee1c581a480eb005c02c4011802205ac0458087002e01ec7cf807480f7141c008808b010e0e2c1348043802e0692008c16b00f602ac013808b010e0ddc0b38163008614d48b38539012602f40088c41068d024e38d8cbf1b7a396c70e81e504ca25c203dc585011609a403d4091811609a203dc16b010e005c03ac16301e20692030c6050c3a291a013c087055a08f41118d5700c2088c04382ad02c633340b5816702a601d429a8caf1aba009c699407582d6058c2c186d30086158c51e807505220a3c6f740758e22378a030c08700c20ab411183a71ab10186002808700c20ab411e82231d7901860028223010e03fa01cc0750072005c030818d2072055a03ac01700e900e600b803900eb0ddc0ab803106fa16fc7a24039802e01840ab80390ba2173470d82232072389201cc01700c200e42e78d648073005c0ab9039007101862df8584801b005c17783f71c15002e1d780a10dfe020420284a1034e0dec006800b01f5017600b806c8097027400e4039802e0304715403380720ab46aa8033002e35c411d8d62806708540194045877a012a01cc03304d2005c05240338066005c0938039008a01747148ca51d8a034c81d805f1d9200142e4807a80bb005c01c804500ba01d4069806100bd01d6653823d1945018600280bb00f500e60198017024e024415680610386026c00b8033024e159c113807500ba083402280a50812473c6b980390c0a27ba048c01700660e3c093407b87522a7203ac03300c2005c0228127071e005c0e1809b1c523b140f0820d0ace089c76485c912d5018600b80610e42018403a823d00661a7c6fb407580c21a7c6f54061802e00cc093405d9c6608f470c4045814600ce00b874d0035005e022801700ea00cc3a6838f055a40e4204808d1ae500ce00b807500660854018913506f601747a2806080bb00cc10a9135002e01446b9805d006701ec019807280f701d42c2812e80c3024c0308098808b01d42c2801700f6024402280a700a240e404940a780f638cc022809100f6005c81c8d7f0b8a35f2022c0451f3e027c048807b002e01440498051008a3e7c0488017024a06ca048c07b000a361203dc0451f3e005c03a80a7000a1024057838f0122172403d40af80ea4062053c0a70366005c2e780af20720242057c05120720622053c017015e029c03040af802e0264053c0511ae5026677e85c91c91024e0308ef281132a440968aa0808b01140198d85002e01d47a280450066018428380890b9239247c2838f0121022600b80751e8a011401980610a0e3bf47c2838f00f73a7c1128ebe80c301842e0825280c33bdc2e28e44808b01d47a2801700a200142c28d72802f011400b805d80ea00c47a2837a808b005c03a8f3d002e011403a80d9153a017402890390131017600b805d013e01d479e405da072005a022c01700ea461a020cd4b1a820f1463c4017802e00c406c80170eda39b43d94017802e00cc1c7804100a204ba020c033013d005e03a8a9d01b2144403d80410126014403080af0002005c34f82ad00a611140bb81b100ba1a3c0a8871f04f623946a8401780f6010403a840901b2024c0308033153a036400b80c50352035c0588225011231e468f8c471a96084402280a7166502c662483ad1a810226112808918f102be06c807b011a0ab403a804101260184028840900662a7404cc0171ac208946a8407b80f61a7c28380332252027a03dc07b01ae325a03fc0a101021014347407b81ae089c03a89fa80bb024c020805c80c314442838f9f06f6107402ec00d001600041d191d8804305cc8fa8310803f333c66682231995007607382ad1ade04846b0823b042a361200cc07d00be01740408474800b0064002838d000a014400e91350afa069200ec019000a0134028859300020c0c00e844700f63c9c0069100803b179c00f800500a20694002801d08ea164c181809d009a00040108e6c803f00641c68004803b00640b180048033))) (q (q (ReplayFast.packedGroup 5 0x3e0018011002e35ba002c08300de00d40b1802d006a022c02880150f4e00142bd8f9f00e2003a00ac02d055a00d400580510085003e007854c800b020c01a8011002e00b40058585005600148018629006e046412880150f5500de7358ced1bea38c40ef9236800b00147c3916506cd001601a8005017e05a4070400f8016003a002c035011600b40058037002e004402a80e521c200142d38629007204640fa8eda806f002c01a800f0116168c04a80311ace312c42c8085039a2a7430282011ad63d346b24035806a00b40018047012900d6626802d0006011c074403180160ffa016c0cf0016016a00cc031003200dc01a8a1d069e29040168aa1004a090404489eb082e3e1c4d58605038a37b201ac02d1542002c0688019004a0b5401a8aa500961a044794035935600b4550800b01ea0342018c019004a00ec005802d08ea012c0688369007900b601280370039006601b8025001600640758a63005a039c0188048805b002c06882db006e009400c80eb00590066479800b01a242dc01b80251542039c00c80348093019c2bd403b806e00ea01ec8f31542181420a8af08077009402f4037807601940058035006e00ec00580d1007a009403e800d019100f65528aa103ae015c0798a41020223ca01dc037004a002c05280d115420b6c02b802d2236290201bc06514c500d6552803194c6225c29b8950805b2a8420989508053009400b83fe804f002c03640258016017200fc4750065006e00b801c8017007c01282151a46002c01380ee8017002c00d80250bd217b400b804710b6005c74b8ee7011e057a012c00b055a009404f4027810602aa012c00b00620dec2a080710ff9006e00d800b0559006e00f8049042a002c156801f0035002e01380870066002c0b98035025203dc01b8f9100fd002e012802700163e7c3c0802700162e5c1bb80870ff9002e05c8025010e01940058033102600cc202808103e61b6405a400b8002009c0128087014202043c3800b022e032c3c087b1035d009e01380870051009e0168027010e17b408e815d02c21d34082857f22ba0182013c087009e00f401980cd022d007e0138087003e0ab4045826900a2016401d805118ae35446c583ad1a5e031c42d40618166364a01dc5e9025d009e00f8059010e011c047401f810e01640b5808b003e009c01d838b045a473c8ee403b810e15ec0b1854c804f022c1348026803f022c134801f004f3f5c0d280871881007e0458269010e00ec02c816b02c6018400f91cf1fc201ca00fc087011605ac0b1806104d2009c083857b003e10f46ae4027810e022c0b5816300c209a40118631004d) (ReplayFast.packedGroup 3 0x740614003800e000c0a9806c8007000c0684007804a005c003802b0b0a046a015c053206e005c3a685f2804b005c0a18007800e005c01280e704d10096005801a800f001c0364005800a0342011cc7d02ca31ea004c00901a1006e00d801e802b0dfc01280730bc2006402082230a350046004802e801f01ac034800b806600260b180088007000c00583ff00120424005858502a90026003800b010e01441568043010e0ab4001800700a205ac04583771f3e3fa401f82ad06ee15ec00480710045002621e80088007002c00185850122021c00382ad00e5001e003800f0061001e003800b00be022c13482ad0085)) (q (ReplayFast.packedGroup 2 0x4013400380da00060008585001a005c00380030bc2002c06980190a36008c00a89e2801700042c280030bce002c00940078e9a00060198003009a0004008800d000e002c039802100a611141dd8063001d0036019800d04d1001e019800b0142011400f4003802e017c00180070016114400d4007802e) (ReplayFast.packedGroup 0 0xa4002800100060022002c0050007054c0014001816e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24403 : (runProg 6 (evenMask 217) (s24403,get4 s24403 0) p24403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h44 h60 h62 h63 h64 h68 h80 h84 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s24403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4708 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1114 22),(R (R Z5597 u63 63) u127 127),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2083,(R Z6576 u44 44),Z2083,Z2083⟩,⟨Z2946,Z7620,Z2946,Z2946⟩⟩,⟨⟨(R u22 Z261 22),Z4980,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1354,(R Z5768 u100 100),Z1354,Z1354⟩,⟨(R u45 Z2303 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,Z7736,Z3433,Z3433⟩⟩,⟨⟨Z489,Z5183,Z489,Z489⟩,⟨(R u93 Z1486 93),Z6164,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2497 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3671⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5355 u84 84) u103 103),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1770,Z6365,Z1770,Z1770⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7476 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,(R Z4015 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4785 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R (R Z5637 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2170,Z6656,Z2170,Z2170⟩,⟨Z3041,(R Z7652 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z310,(R (R Z5050 u63 63) u127 127),Z310,Z310⟩,⟨Z1391,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1391,Z1391⟩,⟨(R u109 Z2328 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,Z7766,Z3488,Z3488⟩⟩,⟨⟨Z510,(R (R Z5234 u63 63) u127 127),Z510,Z510⟩,⟨(R u93 Z1532 93),Z6238,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2522,Z2522⟩,Z3718⟩,⟨⟨(R Z774 u80 80),(R (R Z5385 u84 84) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1873 45),Z6418,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2783 u86 86) u102 102),Z7498,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4848 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1211,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1211,Z1211⟩,⟨(R Z2211 u44 44),Z6887,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7674 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z351 u103 103),(R Z5107 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 Z1417 60),Z6048,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2382,Z7269,Z2382,Z2382⟩,⟨Z3563,Z7794,Z3563,Z3563⟩⟩,⟨⟨Z551,(R (R Z5269 u100 100) u103 103),Z551,Z551⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z6296 u16 16) u80 80),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u113 Z2556 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩,⟨⟨(R Z933 u84 84),(R Z5524 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1986,(R (R Z6468 u44 44) u88 88),Z1986,Z1986⟩,⟨Z2841,Z7533,Z2841,Z2841⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4888 u63 63) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1307,(R Z5727 u103 103),Z1307,Z1307⟩,⟨Z2239,(R Z6974 u88 88),Z2239,Z2239⟩,⟨Z3323,Z7703,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5148 u100 100) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1442,Z6108,Z1442,Z1442⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z7314,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3619,(R Z7820 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u68 Z599 68),(R Z5329 u84 84),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3855⟩,⟨⟨Z996,(R (R (R Z5558 u63 63) u102 102) u127 127),Z996,Z996⟩,⟨Z2041,Z6524,Z2041,Z2041⟩,⟨Z2871,Z7578,Z2871,Z2871⟩,(R (R Z4592 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4752 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u22 Z1120 22) u30 30),Z5603,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R u109 Z2116 109),Z6608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),(R Z7633 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z269,(R (R Z5001 u63 63) u127 127),Z269,Z269⟩,⟨Z1358,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1358,Z1358⟩,⟨(R u109 Z2315 109),(R Z7083 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,Z7743,Z3451,Z3451⟩⟩,⟨⟨Z496,(R Z5196 u84 84),Z496,Z496⟩,⟨(R u93 Z1490 93),Z6180,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3679⟩,⟨⟨(R Z720 u80 80),(R Z5359 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1791,Z6378,Z1791,Z1791⟩,⟨(R u49 Z2682 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4815,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R (R Z5646 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,(R Z6672 u64 64),Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7660 u44 44) u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z325,Z5066,Z325,Z325⟩,⟨Z1401,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1401,Z1401⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7154 u44 44),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3500,Z7773,Z3500,Z3500⟩⟩,⟨⟨Z519,Z5240,Z519,Z519⟩,⟨(R u29 Z1555 29),Z6252,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5393 u84 84) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,⟨Z2787,(R Z7507 u88 88),Z2787,Z2787⟩,(R (R Z4274 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1215 22),Z5693,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2220,(R (R Z6937 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R Z7681 u64 64) u88 88),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z357,Z5122,Z357,Z357⟩,⟨(R u60 Z1423 60),(R Z6056 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2393 45),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3572,(R Z7799 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z557,(R Z5280 u102 102),Z557,Z557⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨Z2575,(R (R Z7448 u16 16) u80 80),Z2575,Z2575⟩,Z3794⟩,⟨⟨Z960,(R (R Z5531 u63 63) u127 127),Z960,Z960⟩,⟨Z1999,(R Z6476 u88 88),Z1999,Z1999⟩,⟨Z2847,(R Z7547 u44 44),Z2847,Z2847⟩,(R Z4521 u103 103)⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),(R Z4911 u100 100),(R (R (R u68 Z190 68) u84 84) u100 100),(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨Z1323,(R (R Z5737 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2272,(R Z6980 u88 88),Z2272,Z2272⟩,⟨Z3333,Z7709,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z446 65),(R Z5158 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6122 u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2472,Z7356,Z2472,Z2472⟩,⟨Z3635,(R Z7828 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z607,(R Z5335 u84 84),Z607,Z607⟩,⟨Z1712,(R (R Z6336 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3864⟩,⟨⟨Z1004,(R Z5562 u103 103),Z1004,Z1004⟩,⟨Z2046,Z6536,Z2046,Z2046⟩,⟨Z2878,(R Z7587 u64 64),Z2878,Z2878⟩,(R (R (R Z4619 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,(R Z5613 u100 100),Z1158,Z1158⟩,⟨Z2156,Z6620,Z2156,Z2156⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7638 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z5017 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1370,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z7089,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R Z7749 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z500,(R (R Z5200 u84 84) u103 103),Z500,Z500⟩,⟨(R u93 Z1494 93),Z6202,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3689⟩,⟨⟨(R Z745 u16 16),(R Z5367 u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1815 u100 100),Z6388,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2720 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4819,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1203 22),Z5658,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2184,Z6692,Z2184,Z2184⟩,⟨(R u60 Z3056 60),(R Z7665 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z332,(R (R Z5078 u84 84) u100 100),Z332,Z332⟩,⟨Z1408,(R (R Z5849 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2336 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3508,(R Z7778 u44 44),Z3508,Z3508⟩⟩,⟨⟨Z541,Z5253,Z541,Z541⟩,⟨(R u29 Z1567 29),Z6262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1946,Z6444,Z1946,Z1946⟩,⟨Z2817,Z7516,Z2817,Z2817⟩,(R (R (R Z4310 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4860 u100 100) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1219,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1219,Z1219⟩,⟨Z2224,(R (R Z6941 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7686 u64 64) u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z377 u16 16),Z5134,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1427,Z6066,Z1427,Z1427⟩,⟨(R u109 Z2412 109),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3591,Z7804,Z3591,Z3591⟩⟩,⟨⟨Z562,(R (R (R Z5291 u63 63) u103 103) u127 127),Z562,Z562⟩,⟨(R Z1655 u80 80),(R (R Z6312 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3824⟩,⟨⟨(R Z983 u84 84),Z5538,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2032,(R (R Z6492 u64 64) u88 88),Z2032,Z2032⟩,⟨Z2856,Z7554,Z2856,Z2856⟩,(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z4936 u63 63) u127 127),Z194,Z194⟩,⟨(R Z1333 u30 30),(R (R Z5749 u63 63) u127 127),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R Z2290 u100 100),(R (R Z7021 u44 44) u64 64),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3341,(R Z7716 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z471,(R Z5168 u103 103),Z471,Z471⟩,⟨(R u29 Z1473 29),Z6134,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2482,(R Z7380 u44 44),Z2482,Z2482⟩,⟨Z3642,Z7833,Z3642,Z3642⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5341 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1736,Z1736⟩,⟨Z2628,(R (R (R Z7468 u16 16) u44 44) u80 80),Z2628,Z2628⟩,Z3874⟩,⟨⟨(R u93 Z1082 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2052,Z6548,Z2052,Z2052⟩,⟨(R Z2890 u88 88),(R Z7605 u44 44),(R Z2890 u88 88),(R Z2890 u88 88)⟩,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4775 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1169,Z1169⟩,⟨Z2161,(R Z6636 u44 44),Z2161,Z2161⟩,⟨Z2999,(R (R Z7645 u44 44) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5037,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1384,(R Z5807 u102 102),Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R Z7106 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,Z7754,Z3463,Z3463⟩⟩,⟨⟨Z504,Z5222,Z504,Z504⟩,⟨(R u93 Z1498 93),Z6220,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3708⟩,⟨⟨Z750,(R (R (R Z5374 u84 84) u100 100) u103 103),Z750,Z750⟩,⟨Z1824,(R Z6404 u88 88),Z1824,Z1824⟩,⟨(R u62 (R u22 Z2749 22) 62),Z7490,(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1207,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1207,Z1207⟩,⟨Z2188,Z6704,Z2188,Z2188⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z7670 u44 44) u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z347,(R Z5084 u84 84),Z347,Z347⟩,⟨Z1412,Z6030,Z1412,Z1412⟩,⟨(R u109 Z2356 109),Z7206,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3533,Z7784,Z3533,Z3533⟩⟩,⟨⟨Z545,Z5261,Z545,Z545⟩,⟨(R u93 Z1590 93),Z6278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩,⟨⟨Z907,(R (R (R Z5411 u63 63) u84 84) u127 127),Z907,Z907⟩,⟨Z1950,(R Z6458 u88 88),Z1950,Z1950⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7524 u44 44),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z4435 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4872 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R Z5720 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R Z6947 u88 88),Z2235,Z2235⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z392 68),Z5141,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u60 Z1431 60),Z6082,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7307,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3615,(R Z7811 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),(R (R Z5302 u63 63) u127 127),(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6320 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3829⟩,⟨⟨Z990,(R Z5547 u100 100),Z990,Z990⟩,⟨Z2036,(R Z6508 u44 44),Z2036,Z2036⟩,⟨(R Z2866 u64 64),(R (R Z7571 u44 44) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4947 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1349,Z1349⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z7072 u16 16) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3392,(R Z7722 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z478,(R (R Z5177 u63 63) u127 127),Z478,Z478⟩,⟨(R u29 Z1480 29),Z6152,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2486 u80 80),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3651,(R Z7841 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5347 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6356 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u60 Z2648 60),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3878⟩,⟨⟨(R u22 Z1102 22),(R (R Z5580 u63 63) u127 127),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2076,Z6564,Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R Z7614 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4719 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u22 Z1116 22) u30 30),(R Z5599 u102 102),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨(R u45 Z2084 45),Z6580,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7622 u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z262,(R Z4981 u100 100),Z262,Z262⟩,⟨Z1355,(R (R (R Z5773 u63 63) u100 100) u127 127),Z1355,Z1355⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7078 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3434,Z7738,Z3434,Z3434⟩⟩,⟨⟨Z491,(R (R Z5186 u63 63) u127 127),Z491,Z491⟩,⟨(R u93 Z1487 93),(R Z6168 u64 64),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2502 49),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3674⟩,⟨⟨(R Z696 u30 30),(R Z5356 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1787,Z6366,Z1787,Z1787⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7477 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,(R Z4019 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4788 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),Z5638,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2172,Z6660,Z2172,Z2172⟩,⟨Z3045,(R (R Z7653 u44 44) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z320,(R (R Z5053 u63 63) u127 127),Z320,Z320⟩,⟨Z1394,(R Z5823 u103 103),Z1394,Z1394⟩,⟨Z2329,(R Z7130 u44 44),Z2329,Z2329⟩,⟨Z3489,(R Z7769 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z511,(R Z5237 u100 100),Z511,Z511⟩,⟨(R (R Z1552 u86 86) u126 126),Z6242,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3719⟩,⟨⟨Z776,(R (R Z5386 u84 84) u102 102),Z776,Z776⟩,⟨(R (R Z1920 u102 102) u103 103),Z6420,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z7501 u88 88),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4850 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1212 22),Z5687,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2212 u44 44),(R (R Z6932 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7675 u88 88),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5114 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1419,Z6050,Z1419,Z1419⟩,⟨(R u45 Z2383 45),(R Z7275 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3564,(R Z7796 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z554,(R (R (R Z5276 u63 63) u100 100) u127 127),Z554,Z554⟩,⟨(R (R Z1628 u30 30) u64 64),(R (R Z6298 u16 16) u80 80),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩,⟨⟨Z936,Z5525,Z936,Z936⟩,⟨Z1987,(R Z6470 u88 88),Z1987,Z1987⟩,⟨Z2843,Z7536,Z2843,Z2843⟩,Z4487⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4893 u63 63) u127 127),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1315,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1315,Z1315⟩,⟨Z2240,(R (R Z6975 u44 44) u88 88),Z2240,Z2240⟩,⟨Z3327,(R Z7704 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z434 65),(R Z5150 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1445,(R (R Z6110 u16 16) u80 80),Z1445,Z1445⟩,⟨Z2466,(R Z7337 u88 88),Z2466,Z2466⟩,⟨Z3620,(R Z7821 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z600 68),(R (R Z5330 u84 84) u100 100),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3860⟩,⟨⟨Z998,(R Z5559 u103 103),Z998,Z998⟩,⟨Z2042,Z6528,Z2042,Z2042⟩,⟨Z2872,Z7579,Z2872,Z2872⟩,(R Z4595 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4754,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z5607 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6609,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2965 62),(R Z7635 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z275,(R (R Z5011 u63 63) u127 127),Z275,Z275⟩,⟨Z1359,(R (R (R Z5785 u63 63) u100 100) u127 127),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z7084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,Z7745,Z3452,Z3452⟩⟩,⟨⟨Z497,(R Z5197 u84 84),Z497,Z497⟩,⟨(R u93 Z1491 93),Z6184,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3680⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5362 u63 63) u84 84) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6380,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4035⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4816 u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1199 u88 88),(R (R Z5649 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,Z6676,Z2177,Z2177⟩,⟨(R Z3049 u124 124),(R Z7661 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z328,(R (R Z5072 u63 63) u127 127),Z328,Z328⟩,⟨Z1404,Z5839,Z1404,Z1404⟩,⟨(R u45 Z2333 45),(R Z7169 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3501,(R Z7775 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z522,Z5242,Z522,Z522⟩,⟨(R u29 Z1556 29),Z6254,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1940,Z6432,Z1940,Z1940⟩,⟨Z2797,(R Z7508 u88 88),Z2797,Z2797⟩,(R (R Z4276 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4855,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1216 22),(R (R Z5697 u63 63) u127 127),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2221,(R (R Z6938 u16 16) u80 80),Z2221,Z2221⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R Z7683 u88 88),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z363,(R (R Z5126 u63 63) u127 127),Z363,Z363⟩,⟨Z1424,Z6060,Z1424,Z1424⟩,⟨(R u45 Z2395 45),(R (R Z7297 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3575,(R Z7800 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z558,(R (R (R Z5284 u63 63) u102 102) u127 127),Z558,Z558⟩,⟨Z1645,(R (R Z6306 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u49 Z2576 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3797⟩,⟨⟨Z962,(R Z5533 u102 102),Z962,Z962⟩,⟨Z2001,(R Z6480 u88 88),Z2001,Z2001⟩,⟨Z2850,(R Z7549 u44 44),Z2850,Z2850⟩,Z4535⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),Z4916,(R (R (R u68 Z191 68) u84 84) u100 100),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨Z1327,(R (R Z5742 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2275,(R Z6994 u44 44),Z2275,Z2275⟩,⟨Z3335,Z7710,Z3335,Z3335⟩⟩,⟨⟨Z455,(R Z5160 u102 102),Z455,Z455⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6124 u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2473,Z7359,Z2473,Z2473⟩,⟨Z3637,(R Z7830 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u68 Z611 68),(R Z5336 u84 84),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨Z1723,(R (R Z6340 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2615 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3866⟩,⟨⟨Z1007,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1007,Z1007⟩,⟨Z2048,Z6538,Z2048,Z2048⟩,⟨Z2880,(R Z7590 u44 44),Z2880,Z2880⟩,(R (R (R Z4620 u63 63) u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4767 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1160,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1160,Z1160⟩,⟨(R Z2157 u44 44),Z6624,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7640 u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z5020 u63 63) u100 100) u127 127),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1374,(R Z5797 u102 102),Z1374,Z1374⟩,⟨(R u109 Z2320 109),Z7092,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R Z7751 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z501,(R Z5203 u84 84),Z501,Z501⟩,⟨(R u93 Z1495 93),Z6204,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3690⟩,⟨⟨(R Z746 u16 16),(R Z5368 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1817 u103 103),Z6392,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2734,Z2734⟩,Z4175⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1204 22),(R (R Z5662 u63 63) u127 127),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2185,Z6696,Z2185,Z2185⟩,⟨(R u60 Z3061 60),(R (R Z7667 u44 44) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z334,(R (R Z5079 u84 84) u102 102),Z334,Z334⟩,⟨Z1409,(R (R Z5856 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3512,(R Z7779 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z542,(R (R Z5257 u63 63) u127 127),Z542,Z542⟩,⟨(R u93 Z1580 93),Z6270,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5404 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1947,(R Z6448 u64 64),Z1947,Z1947⟩,⟨Z2820,Z7517,Z2820,Z2820⟩,(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4867 u63 63) u100 100) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1221,(R (R Z5717 u102 102) u103 103),Z1221,Z1221⟩,⟨Z2225,(R (R Z6943 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7687 u64 64) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z5137 u63 63) u127 127),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u60 Z1428 60),Z6070,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2421 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3595,Z7805,Z3595,Z3595⟩⟩,⟨⟨Z565,Z5293,Z565,Z565⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6314 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3825⟩,⟨⟨(R Z985 u84 84),(R (R Z5541 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2033,Z6496,Z2033,Z2033⟩,⟨Z2859,Z7558,Z2859,Z2859⟩,(R (R Z4558 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4939 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,(R (R (R Z5753 u100 100) u102 102) u103 103),Z1342,Z1342⟩,⟨(R Z2291 u124 124),(R (R Z7068 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3375,(R (R Z7717 u44 44) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z472,(R (R (R Z5171 u63 63) u103 103) u127 127),Z472,Z472⟩,⟨(R u29 Z1474 29),Z6136,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2483 u80 80),(R Z7381 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3644,(R Z7836 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5342 u84 84) u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1737,Z6350,Z1737,Z1737⟩,⟨(R u60 Z2645 60),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3875⟩,⟨⟨(R u93 Z1083 93),Z5572,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2053,Z6552,Z2053,Z2053⟩,⟨(R Z2891 u88 88),Z7606,(R Z2891 u88 88),(R Z2891 u88 88)⟩,(R (R (R Z4648 u63 63) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4777,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1170,(R Z5627 u103 103),Z1170,Z1170⟩,⟨(R Z2162 u44 44),(R Z6640 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3002 60),(R Z7646 u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z300,Z5038,Z300,Z300⟩,⟨Z1385,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R Z7107 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,Z7756,Z3464,Z3464⟩⟩,⟨⟨Z507,Z5224,Z507,Z507⟩,⟨(R u93 Z1499 93),Z6224,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3710⟩,⟨⟨(R Z771 u80 80),(R (R Z5376 u84 84) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1830,Z6408,Z1830,Z1830⟩,⟨(R u22 Z2750 22),Z7492,(R u22 Z2750 22),(R u22 Z2750 22)⟩,(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1208,(R Z5675 u102 102),Z1208,Z1208⟩,⟨Z2189,(R Z6708 u64 64),Z2189,Z2189⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7671 u44 44) u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5087 u63 63) u84 84) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1413,(R (R Z6042 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z7232 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3534,Z7785,Z3534,Z3534⟩⟩,⟨⟨Z546,Z5263,Z546,Z546⟩,⟨(R u93 Z1591 93),Z6280,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3761⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R (R (R Z5414 u63 63) u84 84) u127 127),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1981,(R Z6460 u88 88),Z1981,Z1981⟩,⟨(R (R Z2838 u103 103) u127 127),Z7525,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,Z6950,Z2236,Z2236⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5142,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u60 Z1432 60),Z6084,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7308 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3616,Z7815,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R (R Z5306 u63 63) u127 127),(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3830⟩,⟨⟨Z991,(R (R (R Z5550 u63 63) u100 100) u127 127),Z991,Z991⟩,⟨Z2037,Z6512,Z2037,Z2037⟩,⟨Z2867,(R Z7572 u88 88),Z2867,Z2867⟩,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4948 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,(R (R Z5762 u100 100) u103 103),Z1351,Z1351⟩,⟨(R u45 Z2297 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3393,(R Z7731 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z483,Z5178,Z483,Z483⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),Z6154,(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R Z2487 u80 80),(R (R Z7400 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3652,(R Z7842 u64 64),Z3652,Z3652⟩⟩,⟨⟨Z671,(R Z5348 u84 84),Z671,Z671⟩,⟨(R (R Z1761 u100 100) u102 102),Z6360,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2651,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z2651,Z2651⟩,Z3879⟩,⟨⟨(R u22 Z1107 22),(R (R Z5583 u63 63) u127 127),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6568 u64 64),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2927 113),(R Z7615 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4750 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u22 Z1117 22) u30 30),(R Z5600 u103 103),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨(R u109 Z2110 109),Z6584,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7629 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u22 Z263 22),Z4986,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1356,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3437,Z7739,Z3437,Z3437⟩⟩,⟨⟨Z492,(R (R Z5189 u63 63) u127 127),Z492,Z492⟩,⟨(R u93 Z1488 93),Z6170,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩,⟨⟨(R Z718 u80 80),(R Z5357 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1788,Z6368,Z1788,Z1788⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,Z4023⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4792 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),(R (R Z5642 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2173,Z6664,Z2173,Z2173⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7654 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z321,Z5062,Z321,Z321⟩,⟨Z1395,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1395,Z1395⟩,⟨(R u45 Z2330 45),(R Z7145 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3496,Z7771,Z3496,Z3496⟩⟩,⟨⟨Z512,(R Z5238 u102 102),Z512,Z512⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5389 u63 63) u84 84) u102 102) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1925,(R Z6424 u44 44),Z1925,Z1925⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R Z7505 u44 44) u88 88),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4851 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1213 22),Z5689,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2217,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2217,Z2217⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z7677 u64 64) u88 88),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z353,Z5116,Z353,Z353⟩,⟨(R u60 Z1420 60),Z6052,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2384 45),(R Z7291 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3566,(R Z7797 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z555,(R Z5278 u102 102),Z555,Z555⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R Z6300 u16 16) u80 80),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3773⟩,⟨⟨Z941,Z5526,Z941,Z941⟩,⟨Z1996,(R Z6472 u88 88),Z1996,Z1996⟩,⟨Z2844,Z7537,Z2844,Z2844⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),(R (R Z4897 u63 63) u127 127),(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1321,Z5732,Z1321,Z1321⟩,⟨Z2241,(R Z6976 u88 88),Z2241,Z2241⟩,⟨Z3328,Z7706,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z440 65),(R Z5153 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1451,(R (R Z6112 u16 16) u80 80),Z1451,Z1451⟩,⟨Z2467,Z7343,Z2467,Z2467⟩,⟨Z3632,(R (R Z7822 u44 44) u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z5332 u84 84) u103 103),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3861⟩,⟨⟨Z1000,(R Z5560 u103 103),Z1000,Z1000⟩,⟨Z2043,(R Z6532 u64 64),Z2043,Z2043⟩,⟨Z2874,Z7582,Z2874,Z2874⟩,(R Z4603 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4757,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R (R Z5609 u100 100) u103 103),Z1154,Z1154⟩,⟨(R u109 Z2122 109),Z6612,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2992,(R (R Z7636 u44 44) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z284,(R (R Z5013 u100 100) u103 103),Z284,Z284⟩,⟨Z1360,(R (R Z5791 u102 102) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z7085,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,(R Z7747 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z498,(R (R Z5198 u84 84) u100 100),Z498,Z498⟩,⟨(R u93 Z1492 93),(R Z6188 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3682⟩,⟨⟨Z722,(R (R Z5364 u84 84) u102 102),Z722,Z722⟩,⟨(R (R Z1813 u100 100) u103 103),Z6382,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4817 u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1200,(R Z5654 u102 102),Z1200,Z1200⟩,⟨Z2178,Z6680,Z2178,Z2178⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7662 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z329,(R Z5075 u84 84),Z329,Z329⟩,⟨Z1406,(R (R Z5842 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,(R Z7776 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z531,(R (R Z5246 u63 63) u127 127),Z531,Z531⟩,⟨(R u29 Z1564 29),Z6256,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5398 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1943,Z6436,Z1943,Z1943⟩,⟨Z2803,(R Z7509 u88 88),Z2803,Z2803⟩,(R (R Z4280 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4858 u63 63) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u22 Z1217 22),(R (R Z5701 u63 63) u127 127),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2222,(R (R (R Z6939 u16 16) u44 44) u80 80),Z2222,Z2222⟩,⟨Z3310,(R (R Z7684 u64 64) u88 88),Z3310,Z3310⟩⟩,⟨⟨Z369,Z5131,Z369,Z369⟩,⟨Z1425,Z6062,Z1425,Z1425⟩,⟨(R u45 Z2397 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3579,(R Z7801 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z559,(R Z5285 u103 103),Z559,Z559⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6309 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3821⟩,⟨⟨Z979,Z5535,Z979,Z979⟩,⟨Z2030,(R Z6484 u88 88),Z2030,Z2030⟩,⟨Z2852,(R (R Z7551 u44 44) u64 64),Z2852,Z2852⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u84 84) u100 100),(R (R Z4920 u63 63) u127 127),(R (R (R u68 Z192 68) u84 84) u100 100),(R (R (R u68 Z192 68) u84 84) u100 100)⟩,⟨(R Z1329 u30 30),Z5743,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2281,(R Z7009 u44 44),Z2281,Z2281⟩,⟨Z3337,(R Z7712 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z459,(R (R (R Z5164 u63 63) u102 102) u127 127),Z459,Z459⟩,⟨(R (R Z1464 u84 84) u124 124),Z6128,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2475,Z7375,Z2475,Z2475⟩,⟨Z3639,(R (R Z7831 u44 44) u64 64),Z3639,Z3639⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5339 u63 63) u84 84) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1733,(R (R Z6344 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u113 Z2616 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3868⟩,⟨⟨(R Z1014 u4 4),Z5566,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2049,Z6540,Z2049,Z2049⟩,⟨Z2883,Z7594,Z2883,Z2883⟩,(R Z4631 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4768 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,(R Z5620 u102 102),Z1165,Z1165⟩,⟨(R Z2158 u44 44),(R Z6628 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2997 u126 126),(R (R Z7642 u64 64) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5028 u63 63) u102 102) u127 127),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1380,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z7093,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R Z7752 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z502,(R Z5204 u84 84),Z502,Z502⟩,⟨(R u93 Z1496 93),(R Z6208 u44 44),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5372 u63 63) u84 84) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1819,Z6396,Z1819,Z1819⟩,⟨(R u62 Z2742 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R (R Z4187 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4822,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1205 22),(R (R Z5663 u100 100) u102 102),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2186,(R Z6700 u64 64),Z2186,Z2186⟩,⟨(R u60 Z3067 60),(R (R Z7668 u44 44) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z340,(R Z5081 u84 84),Z340,Z340⟩,⟨Z1410,(R (R Z5859 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2338 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3528,(R Z7780 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z543,(R Z5259 u102 102),Z543,Z543⟩,⟨(R u93 Z1581 93),Z6272,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩,⟨⟨Z883,(R (R (R Z5407 u63 63) u84 84) u127 127),Z883,Z883⟩,⟨Z1948,(R Z6452 u88 88),Z1948,Z1948⟩,⟨(R (R Z2834 u103 103) u127 127),Z7519,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4869 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z5718 u102 102),Z1254,Z1254⟩,⟨Z2231,(R (R Z6944 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R Z3314 u126 126) u127 127),Z7688,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z383,(R Z5139 u102 102),Z383,Z383⟩,⟨(R u60 Z1429 60),Z6072,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2435,(R (R Z7305 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3613,(R Z7807 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z568,(R (R Z5297 u63 63) u127 127),Z568,Z568⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6316 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3826⟩,⟨⟨(R Z986 u84 84),(R (R Z5542 u100 100) u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2034,Z6500,Z2034,Z2034⟩,⟨(R Z2864 u64 64),(R Z7565 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4559 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4941 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R (R Z5754 u100 100) u102 102),Z1347,Z1347⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3382,Z7718,Z3382,Z3382⟩⟩,⟨⟨Z475,Z5173,Z475,Z475⟩,⟨(R u29 Z1475 29),Z6140,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2484 u80 80),Z7383,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3645,Z7838,Z3645,Z3645⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5343 u84 84) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1758,Z6352,Z1758,Z1758⟩,⟨(R u60 Z2646 60),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3876⟩,⟨⟨(R Z1091 u86 86),(R (R Z5576 u63 63) u127 127),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2055,Z6556,Z2055,Z2055⟩,⟨(R Z2892 u88 88),Z7610,(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4779,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1172,Z1172⟩,⟨Z2164,(R Z6644 u44 44),Z2164,Z2164⟩,⟨(R u60 Z3009 60),(R Z7649 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z308,(R (R Z5041 u63 63) u127 127),Z308,Z308⟩,⟨Z1388,(R (R (R Z5813 u63 63) u102 102) u127 127),Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R (R Z7111 u44 44) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,(R Z7762 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z508,(R Z5227 u103 103),Z508,Z508⟩,⟨(R u93 Z1527 93),(R Z6232 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩,⟨⟨(R Z772 u80 80),(R (R Z5377 u84 84) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1839 u44 44),Z6412,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7494 u44 44),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4837 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1209,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1209,Z1209⟩,⟨Z2209,(R Z6712 u64 64),Z2209,Z2209⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z349 u103 103),Z5103,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1414,(R (R Z6044 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u109 Z2362 109),(R Z7235 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,(R Z7786 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z548,Z5264,Z548,Z548⟩,⟨(R u93 Z1593 93),Z6282,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5516,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1983,(R Z6462 u88 88),Z1983,Z1983⟩,⟨(R (R Z2839 u103 103) u127 127),Z7528,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R Z5725 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2237,(R Z6952 u44 44),Z2237,Z2237⟩,⟨Z3319,(R Z7696 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z408 1),Z5143,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1433 60),(R Z6100 u64 64),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7310,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3617,(R Z7818 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z5309 u63 63) u127 127),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3832⟩,⟨⟨Z993,(R Z5553 u102 102),Z993,Z993⟩,⟨Z2039,Z6516,Z2039,Z2039⟩,⟨Z2868,(R Z7575 u88 88),Z2868,Z2868⟩,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z244,(R (R (R Z4951 u63 63) u84 84) u127 127),Z244,Z244⟩,⟨Z1352,(R (R Z5764 u100 100) u103 103),Z1352,Z1352⟩,⟨(R u45 Z2299 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3395,(R Z7732 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z486,Z5179,Z486,Z486⟩,⟨(R u93 Z1484 93),Z6156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3653,(R Z7845 u64 64),Z3653,Z3653⟩⟩,⟨⟨Z689,(R (R (R Z5351 u63 63) u84 84) u127 127),Z689,Z689⟩,⟨(R Z1762 u100 100),Z6362,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7474 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3881⟩,⟨⟨(R u22 Z1108 22),(R Z5590 u103 103),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6570,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u113 Z2933 113),(R Z7616 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4751,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u22 Z1119 22) u30 30),Z5601,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u109 Z2115 109),(R Z6604 u44 44),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7632 u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4990 u63 63) u127 127),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1357,(R Z5779 u100 100),Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3439,(R Z7741 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z495,(R Z5194 u84 84),Z495,Z495⟩,⟨(R u93 Z1489 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩,⟨⟨(R Z719 u80 80),(R Z5358 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1789,(R Z6376 u44 44),Z1789,Z1789⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7480 u16 16) u80 80),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,Z4031⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),Z5643,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,Z6668,Z2174,Z2174⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7659 u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z323,(R Z5064 u102 102),Z323,Z323⟩,⟨Z1396,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1396,Z1396⟩,⟨(R u45 Z2331 45),(R Z7152 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,Z7772,Z3498,Z3498⟩⟩,⟨⟨Z518,(R Z5239 u103 103),Z518,Z518⟩,⟨(R u29 Z1554 29),(R Z6246 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5392 u84 84) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1936,Z6426,Z1936,Z1936⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z7506 u88 88),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,(R (R Z4273 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4852,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1214 22),(R (R Z5692 u63 63) u127 127),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2219,(R (R Z6936 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z7678 u88 88),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z356,(R Z5117 u100 100),Z356,Z356⟩,⟨(R u60 Z1422 60),(R Z6054 u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2386 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3570,(R Z7798 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z556,(R Z5279 u102 102),Z556,Z556⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z6302 u16 16) u80 80) u88 88),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2574,(R (R Z7447 u16 16) u80 80),Z2574,Z2574⟩,Z3793⟩,⟨⟨Z959,Z5527,Z959,Z959⟩,⟨Z1998,(R Z6474 u88 88),Z1998,Z1998⟩,⟨Z2846,(R Z7546 u44 44),Z2846,Z2846⟩,(R Z4519 u102 102)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R (R Z4900 u63 63) u127 127),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1322,Z5733,Z1322,Z1322⟩,⟨Z2269,(R Z6978 u88 88),Z2269,Z2269⟩,⟨Z3331,Z7707,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1460 u84 84),Z6120,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2469,Z7345,Z2469,Z2469⟩,⟨Z3633,(R (R Z7826 u44 44) u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z606 68),(R Z5334 u84 84),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6332 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3863⟩,⟨⟨Z1002,(R Z5561 u103 103),Z1002,Z1002⟩,⟨Z2045,Z6534,Z2045,Z2045⟩,⟨Z2877,Z7586,Z2877,Z2877⟩,(R Z4608 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4760 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,(R Z5610 u100 100),Z1155,Z1155⟩,⟨Z2136,Z6616,Z2136,Z2136⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7637 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z294 u86 86),(R Z5014 u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1368,(R (R Z5792 u102 102) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z7086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3455,(R Z7748 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z499,(R (R Z5199 u84 84) u102 102),Z499,Z499⟩,⟨(R u93 Z1493 93),Z6192,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩,⟨⟨Z724,(R (R Z5365 u84 84) u103 103),Z724,Z724⟩,⟨(R (R Z1814 u100 100) u103 103),Z6384,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4818 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1202 22),Z5656,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2183,(R Z6688 u64 64),Z2183,Z2183⟩,⟨(R u60 Z3054 60),(R Z7663 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z331,(R Z5077 u84 84),Z331,Z331⟩,⟨Z1407,(R (R Z5846 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7193 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3506,(R Z7777 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z539,Z5247,Z539,Z539⟩,⟨(R u29 Z1565 29),Z6258,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5399 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1945,Z6440,Z1945,Z1945⟩,⟨Z2810,Z7513,Z2810,Z2810⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4859 u100 100) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1218,(R (R Z5704 u63 63) u127 127),Z1218,Z1218⟩,⟨Z2223,(R (R Z6940 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7685 u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z5133,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨(R u60 Z1426 60),Z6064,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2409 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7803,Z3589,Z3589⟩⟩,⟨⟨Z560,(R Z5287 u103 103),Z560,Z560⟩,⟨(R Z1654 u88 88),(R (R Z6310 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3823⟩,⟨⟨Z980,Z5537,Z980,Z980⟩,⟨Z2031,(R Z6488 u88 88),Z2031,Z2031⟩,⟨Z2853,Z7552,Z2853,Z2853⟩,(R (R Z4554 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u84 84) u100 100),Z4932,(R (R (R u68 Z193 68) u84 84) u100 100),(R (R (R u68 Z193 68) u84 84) u100 100)⟩,⟨(R Z1330 u30 30),(R (R Z5746 u63 63) u127 127),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7017 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3339,(R Z7715 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z465,(R Z5165 u103 103),Z465,Z465⟩,⟨(R (R Z1465 u84 84) u124 124),Z6132,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2478,(R Z7377 u44 44),Z2478,Z2478⟩,⟨Z3641,(R (R Z7832 u44 44) u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5340 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2617 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3873⟩,⟨⟨(R u29 (R u22 Z1044 22) 29),Z5568,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z2050,(R Z6544 u44 44),Z2050,Z2050⟩,⟨(R Z2889 u88 88),Z7603,(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R Z4636 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z5621 u102 102),Z1167,Z1167⟩,⟨(R Z2159 u44 44),(R Z6632 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7644 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5035 u63 63) u103 103) u127 127),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1383,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z7100 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R (R Z7753 u44 44) u64 64),Z3462,Z3462⟩⟩,⟨⟨Z503,(R (R (R Z5207 u63 63) u84 84) u127 127),Z503,Z503⟩,⟨(R u93 Z1497 93),Z6212,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3707⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5373 u84 84) u100 100) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1821,(R Z6402 u88 88),Z1821,Z1821⟩,⟨(R u62 Z2748 62),(R Z7489 u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(R (R Z4188 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4825 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1206,(R (R Z5664 u100 100) u103 103),Z1206,Z1206⟩,⟨Z2187,Z6701,Z2187,Z2187⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7669 u44 44) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z343,(R Z5083 u84 84),Z343,Z343⟩,⟨Z1411,(R (R Z5865 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3531,Z7782,Z3531,Z3531⟩⟩,⟨⟨Z544,(R Z5260 u103 103),Z544,Z544⟩,⟨(R u93 Z1582 93),Z6276,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩,⟨⟨(R u22 Z894 22),(R Z5408 u84 84),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1949,(R Z6456 u88 88),Z1949,Z1949⟩,⟨(R Z2835 u127 127),Z7522,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4871 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z5719 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2233,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2233,Z2233⟩,⟨(R (R Z3315 u124 124) u127 127),Z7689,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z386 68),(R Z5140 u103 103),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1430,Z6080,Z1430,Z1430⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3614,Z7808,Z3614,Z3614⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5298,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6318 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3827⟩,⟨⟨Z988,(R (R Z5543 u100 100) u103 103),Z988,Z988⟩,⟨Z2035,Z6504,Z2035,Z2035⟩,⟨(R Z2865 u64 64),(R Z7567 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R (R Z4560 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4942 u84 84) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R (R Z5757 u100 100) u102 102),Z1348,Z1348⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3390,Z7720,Z3390,Z3390⟩⟩,⟨⟨Z476,Z5174,Z476,Z476⟩,⟨(R u29 Z1477 29),Z6148,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2485 u80 80),(R (R Z7398 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3649,(R Z7839 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5345 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6354 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2647,(R (R (R Z7471 u16 16) u44 44) u80 80),Z2647,Z2647⟩,Z3877⟩,⟨⟨(R u22 Z1096 22),Z5577,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2056,Z6560,Z2056,Z2056⟩,⟨(R u49 Z2895 49),(R Z7612 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4659⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4783 u63 63) u127 127),Z35,Z35⟩,⟨Z1186,Z5633,Z1186,Z1186⟩,⟨Z2165,(R Z6648 u44 44),Z2165,Z2165⟩,⟨(R Z3025 u63 63),(R (R Z7651 u64 64) u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z309,(R (R Z5046 u63 63) u127 127),Z309,Z309⟩,⟨Z1389,(R Z5819 u103 103),Z1389,Z1389⟩,⟨(R u109 Z2326 109),(R Z7114 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R Z7765 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z509,Z5230,Z509,Z509⟩,⟨(R u93 Z1529 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1840 u4 4) u44 44),Z6416,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7495,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z4227⟩⟩,⟨⟨⟨Z88,Z4844,Z88,Z88⟩,⟨Z1210,(R Z5682 u103 103),Z1210,Z1210⟩,⟨(R Z2210 u44 44),(R (R Z6886 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7673 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z350 u103 103),Z5104,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1416,Z6046,Z1416,Z1416⟩,⟨(R (R Z2381 u102 102) u126 126),Z7254,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3542,(R Z7793 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z550,(R (R Z5267 u63 63) u127 127),Z550,Z550⟩,⟨Z1606,(R (R Z6294 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R Z5520 u63 63) u127 127),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1984,(R Z6464 u88 88),Z1984,Z1984⟩,⟨Z2840,(R Z7532 u44 44),Z2840,Z2840⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R Z5726 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,(R Z6971 u88 88),Z2238,Z2238⟩,⟨Z3320,Z7697,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5147 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1440,Z6106,Z1440,Z1440⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7311,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3618,(R Z7819 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z594,(R Z5328 u84 84),Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3854⟩,⟨⟨Z994,(R Z5554 u102 102),Z994,Z994⟩,⟨Z2040,Z6520,Z2040,Z2040⟩,⟨Z2869,(R (R Z7577 u64 64) u88 88),Z2869,Z2869⟩,(R (R Z4591 u102 102) u103 103)⟩⟩,⟨⟨⟨Z247,(R (R Z4978 u63 63) u127 127),Z247,Z247⟩,⟨Z1353,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,(R Z7734 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z488,(R (R Z5182 u63 63) u127 127),Z488,Z488⟩,⟨(R u93 Z1485 93),Z6160,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3660,(R Z7852 u64 64),Z3660,Z3660⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5353 u84 84) u100 100),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1765,Z6364,Z1765,Z1765⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7475 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R Z4011 u100 100)⟩,⟨⟨(R u22 Z1111 22),Z5593,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),Z6572,(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2942,(R (R Z7617 u44 44) u64 64),Z2942,Z2942⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24403 ok24403)
